import Link.LawvereQuasimetric
import Link.RankedBelief

set_option autoImplicit false

namespace Link

/-!
## 1. Contingent Policy Trees (`c_r(π, β)` Over Reachable Unnormalized `B_r(β̃'_o) ≠ ∅`) and Active Sensing Separation
-/

/-- Computable test checking whether extended cost `c` lies within finite plausibility threshold `r`. -/
def costLeNat (c : Cost) (r : Nat) : Bool :=
  match c with
  | .finite v => decide (v ≤ r)
  | .inf => false

theorem costLeNat_iff (c : Cost) (r : Nat) :
    costLeNat c r = true ↔ Cost.le c (Cost.finite r) := by
  cases c with
  | finite v => exact decide_eq_true_iff
  | inf => exact ⟨fun h => (by cases h), fun h => False.elim h⟩

/-- Contingent AND-OR policy tree over action type `A` and observation type `O`. -/
inductive PolicyTree (A O : Type) where
  | stop : PolicyTree A O
  | branch (a : A) (cont : O → PolicyTree A O) : PolicyTree A O

/-- Maximum of a finite list of extended costs (`Cost.finite 0` on empty list). -/
def maxCostList : List Cost → Cost
  | [] => Cost.finite 0
  | c :: cs => Cost.max c (maxCostList cs)

/-- An observation `o` is `r`-plausibly reachable from belief `β` under action `a` iff
    its UNNORMALIZED action-conditioned Viterbi posterior `β̃'_o = viterbiRaw β τ lam a o` satisfies
    `min_u β̃'_o(u) ≤ r` (equivalently `B_r(β̃'_o) ≠ ∅`, never gated on normalized `β'_o`). -/
def isReachableObs {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (r : Nat) (β : Fin n → Cost) (a : A) (o : O) : Bool :=
  costLeNat (minAnomaly (viterbiRaw β τ lam a o)) r

/-- Remaining cumulative discrepancy budget `r ∸ min_u β̃'_o(u)` after observing `o`. -/
def remainingBudget (r : Nat) (minRaw : Cost) : Nat :=
  match minRaw with
  | .finite m => r - m
  | .inf => 0

/-- Check whether `B_r(β)` is NON-EMPTY (`∃ s, β(s) ≤ r`). -/
def allPlausibleNonEmpty {n : Nat} (r : Nat) (β : Fin n → Cost) : Bool :=
  (List.finRange n).any (fun s => costLeNat (β s) r)

/-- Check whether `B_r(β)` is NON-EMPTY and every `r`-plausible state in belief `β` satisfies goal predicate `G`. -/
def allPlausibleGoal {n : Nat} (G : Fin n → Bool) (r : Nat) (β : Fin n → Cost) : Bool :=
  allPlausibleNonEmpty r β &&
  (List.finRange n).all (fun s => !costLeNat (β s) r || G s)

/-- Check whether `B_r(β)` is NON-EMPTY and every `r`-plausible state `s ∈ B_r(β)` has at least one
    `≤ r`-plausible continuation `(s', o)` under action `a` (`β(s) + τ(s, a, s') + λ(s', a, o) ≤ r`). -/
def allPlausibleHaveContinuation {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost) (allObs : List O)
    (r : Nat) (β : Fin n → Cost) (a : A) : Bool :=
  allPlausibleNonEmpty r β &&
  (List.finRange n).all fun s =>
    !costLeNat (β s) r ||
      (List.finRange n).any fun s' =>
        allObs.any fun o =>
          costLeNat (Cost.add (Cost.add (β s) (τ s a s')) (lam s' a o)) r

/-- Contingent policy tree `r`-plausible minimax evaluation `c_r(π, β) ∈ Cost`:
    - At `.stop`, returns `Cost.finite 0` iff `B_r(β) ≠ ∅` and every `r`-plausible state is a goal (`allPlausibleGoal`), else `Cost.inf`.
    - At `.branch a cont`, returns `Cost.inf` if `B_r(β) = ∅`, if some `s ∈ B_r(β)` lacks a `≤ r`-plausible `(s', o)` continuation under `a`
      (`β(s) + τ(s, a, s') + λ(s', a, o) ≤ r`), or if `reachable` is empty; otherwise adds `stepCost a` to the maximum of `c_{r_rem}(cont o, β'_o)`
      quantified ONLY over observations `o ∈ allObs` with `min_u β̃'_o(u) ≤ r`, passing the cumulative decremented fault budget `r_rem = r - min_u β̃'_o(u)`. -/
def policyEval {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (G : Fin n → Bool) (stepCost : A → Nat) (allObs : List O) :
    Nat → PolicyTree A O → (Fin n → Cost) → Cost
  | r, .stop, β =>
    if allPlausibleGoal G r β then Cost.finite 0 else Cost.inf
  | r, .branch a cont, β =>
    if !allPlausibleHaveContinuation τ lam allObs r β a then
      Cost.inf
    else
      let reachable := allObs.filter (fun o => isReachableObs τ lam r β a o)
      if reachable.isEmpty then
        Cost.inf
      else
        Cost.add (Cost.finite (stepCost a))
          (maxCostList (reachable.map (fun o =>
            let raw := viterbiRaw β τ lam a o
            let rRem := remainingBudget r (minAnomaly raw)
            policyEval τ lam G stepCost allObs rRem (cont o) (viterbiUpdate β τ lam a o))))

/-- Deterministic closed-loop execution of a contingent policy tree under `(T, obs)` with post-transition observation `obs (T s a) a`. -/
def execPolicy {S A O : Type} (T : S → A → S) (obs : S → A → O) : PolicyTree A O → S → S
  | .stop, s => s
  | .branch a cont, s =>
    let s' := T s a
    execPolicy T obs (cont (obs s' a)) s'

/-- Exact additive step cost incurred along deterministic closed-loop execution of `π` from state `s` under post-transition `obs (T s a) a`. -/
def execPolicyCost {S A O : Type} (T : S → A → S) (obs : S → A → O) (stepCost : A → Nat) :
    PolicyTree A O → S → Nat
  | .stop, _ => 0
  | .branch a cont, s =>
    let s' := T s a
    stepCost a + execPolicyCost T obs stepCost (cont (obs s' a)) s'

/-- Accumulated transition and action-conditioned post-transition observation discrepancy along closed-loop execution of `π` from state `s`. -/
def execPolicyDiscrepancy {n : Nat} {A O : Type}
    (T : Fin n → A → Fin n) (obs : Fin n → A → O)
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost) :
    PolicyTree A O → Fin n → Cost
  | .stop, _ => Cost.finite 0
  | .branch a cont, s =>
    let s' := T s a
    let o := obs s' a
    Cost.add (Cost.add (τ s a s') (lam s' a o))
      (execPolicyDiscrepancy T obs τ lam (cont o) s')

/-- Deterministic open-loop execution of an action word `γ : List A`. -/
def execOpenLoop {S A : Type} (T : S → A → S) : List A → S → S
  | [], s => s
  | a :: rest, s => execOpenLoop T rest (T s a)

private theorem mem_le_maxCostList {c : Cost} {l : List Cost} (hc : c ∈ l) :
    Cost.le c (maxCostList l) := by
  induction l with
  | nil => cases hc
  | cons y ys ih =>
    cases hc with
    | head => exact Cost.le_max_left c (maxCostList ys)
    | tail _ hIn => exact Cost.le_trans (ih hIn) (Cost.le_max_right y (maxCostList ys))

private theorem minAnomaly_le_state {n : Nat} (raw : Fin n → Cost) (s : Fin n) :
    Cost.le (minAnomaly raw) (raw s) := by
  unfold minAnomaly
  have hMem : raw s ∈ (List.finRange n).map raw := List.mem_map_of_mem (List.mem_finRange s)
  have hLe : ∀ (l : List Cost), raw s ∈ l → Cost.le (minCostList l) (raw s) := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons y ys ih =>
      intro h
      cases h with
      | head => exact Cost.min_le_left _ _
      | tail _ hIn => exact Cost.le_trans (Cost.min_le_right y _) (ih hIn)
  exact hLe _ hMem

private theorem policyEval_sound {n : Nat} {A O : Type}
    (T : Fin n → A → Fin n) (obs : Fin n → A → O)
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (G : Fin n → Bool) (stepCost : A → Nat) (allObs : List O)
    (hObsComplete : ∀ o : O, o ∈ allObs) :
    ∀ (π : PolicyTree A O) (r : Nat) (β : Fin n → Cost) (s : Fin n),
      Cost.le (Cost.add (β s) (execPolicyDiscrepancy T obs τ lam π s)) (Cost.finite r) →
      Cost.le (Cost.finite (execPolicyCost T obs stepCost π s))
        (policyEval τ lam G stepCost allObs r π β) ∧
      (policyEval τ lam G stepCost allObs r π β ≠ Cost.inf →
        G (execPolicy T obs π s) = true) := by
  intro π
  induction π with
  | stop =>
    intro r β s hDisc
    simp only [execPolicyDiscrepancy, Cost.add_zero_right] at hDisc
    simp only [execPolicyCost, execPolicy, policyEval]
    cases hAll : allPlausibleGoal G r β with
    | true =>
      refine ⟨Cost.le_refl _, fun _ => ?_⟩
      unfold allPlausibleGoal at hAll
      rcases Bool.and_eq_true_iff.mp hAll with ⟨_, hAllG⟩
      have hS := List.all_eq_true.mp hAllG s (List.mem_finRange s)
      have hPlaus : costLeNat (β s) r = true := (costLeNat_iff (β s) r).mpr hDisc
      rw [hPlaus] at hS
      exact hS
    | false =>
      exact ⟨Cost.le_inf _, fun hNe => False.elim (hNe rfl)⟩
  | branch a cont ih =>
    intro r β s hDisc
    dsimp only [execPolicyDiscrepancy] at hDisc
    let s' := T s a
    let o := obs s' a
    let stepDisc := Cost.add (τ s a s') (lam s' a o)
    let restDisc := execPolicyDiscrepancy T obs τ lam (cont o) s'
    have hAssoc : Cost.add (β s) (Cost.add stepDisc restDisc) =
        Cost.add (Cost.add (Cost.add (β s) (τ s a s')) (lam s' a o)) restDisc := by
      rw [← Cost.add_assoc, ← Cost.add_assoc]
    have hDisc' : Cost.le (Cost.add (Cost.add (Cost.add (β s) (τ s a s')) (lam s' a o)) restDisc) (Cost.finite r) :=
      hAssoc ▸ hDisc
    have hStepBound := ranked_belief_true_state_bound β τ lam s s' a o
    have hRawRest : Cost.le (Cost.add (viterbiRaw β τ lam a o s') restDisc) (Cost.finite r) :=
      Cost.le_trans (Cost.add_le_add hStepBound.1 (Cost.le_refl restDisc)) hDisc'
    have hRawLe : Cost.le (viterbiRaw β τ lam a o s') (Cost.finite r) :=
      Cost.le_trans (Cost.le_add_right _ restDisc) hRawRest
    have hAnomLe : Cost.le (minAnomaly (viterbiRaw β τ lam a o)) (Cost.finite r) :=
      Cost.le_trans (minAnomaly_le_state (viterbiRaw β τ lam a o) s') hRawLe
    have hReach : isReachableObs τ lam r β a o = true :=
      (costLeNat_iff _ r).mpr hAnomLe
    let reachable := allObs.filter (fun o' => isReachableObs τ lam r β a o')
    have hObsIn : o ∈ reachable :=
      List.mem_filter.mpr ⟨hObsComplete o, hReach⟩
    have hReachNotEmpty : reachable.isEmpty = false := by
      cases hR : reachable with
      | nil =>
        rw [hR] at hObsIn
        cases hObsIn
      | cons _ _ => rfl
    let raw := viterbiRaw β τ lam a o
    let mCost := minAnomaly raw
    let rRem := remainingBudget r mCost
    have hDecomp : Cost.add mCost (viterbiUpdate β τ lam a o s') = raw s' :=
      hStepBound.2.2.2
    have hNextDisc : Cost.le (Cost.add (viterbiUpdate β τ lam a o s') restDisc) (Cost.finite rRem) := by
      have hComb : Cost.le (Cost.add mCost (Cost.add (viterbiUpdate β τ lam a o s') restDisc)) (Cost.finite r) := by
        rw [← Cost.add_assoc, hDecomp]
        exact hRawRest
      dsimp only [rRem, remainingBudget]
      cases hM : mCost with
      | inf =>
        rw [hM] at hComb
        exact False.elim hComb
      | finite m =>
        rw [hM] at hComb
        cases hSum : Cost.add (viterbiUpdate β τ lam a o s') restDisc with
        | inf =>
          rw [hSum] at hComb
          exact False.elim hComb
        | finite k =>
          rw [hSum] at hComb
          change m + k ≤ r at hComb
          change k ≤ r - m
          omega
    have hSub := ih o rRem (viterbiUpdate β τ lam a o) s' hNextDisc
    dsimp only [policyEval]
    cases hApp : allPlausibleHaveContinuation τ lam allObs r β a with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨Cost.le_inf _, fun hNe => False.elim (hNe rfl)⟩
    | true =>
      have hEvalEq :
          (if !true then Cost.inf
           else if reachable.isEmpty then Cost.inf
           else Cost.add (Cost.finite (stepCost a))
             (maxCostList (reachable.map (fun o' =>
               let raw' := viterbiRaw β τ lam a o'
               let rRem' := remainingBudget r (minAnomaly raw')
               policyEval τ lam G stepCost allObs rRem' (cont o') (viterbiUpdate β τ lam a o'))))) =
          Cost.add (Cost.finite (stepCost a))
            (maxCostList (reachable.map (fun o' =>
              let raw' := viterbiRaw β τ lam a o'
              let rRem' := remainingBudget r (minAnomaly raw')
              policyEval τ lam G stepCost allObs rRem' (cont o') (viterbiUpdate β τ lam a o')))) := by
        simp only [Bool.not_true, hReachNotEmpty, Bool.false_eq_true, ↓reduceIte]
      change Cost.le (Cost.finite (execPolicyCost T obs stepCost (.branch a cont) s)) _ ∧
        (_ ≠ Cost.inf → G (execPolicy T obs (.branch a cont) s) = true)
      rw [hEvalEq]
      let subEval := policyEval τ lam G stepCost allObs rRem (cont o) (viterbiUpdate β τ lam a o)
      let reachList := reachable.map (fun o' =>
        let raw' := viterbiRaw β τ lam a o'
        let rRem' := remainingBudget r (minAnomaly raw')
        policyEval τ lam G stepCost allObs rRem' (cont o') (viterbiUpdate β τ lam a o'))
      have hSubLeMax : Cost.le subEval (maxCostList reachList) :=
        mem_le_maxCostList (List.mem_map_of_mem hObsIn)
      have hCostLe :
          Cost.le (Cost.finite (stepCost a + execPolicyCost T obs stepCost (cont o) s'))
            (Cost.add (Cost.finite (stepCost a)) (maxCostList reachList)) := by
        show Cost.le (Cost.add (Cost.finite (stepCost a)) (Cost.finite (execPolicyCost T obs stepCost (cont o) s')))
          (Cost.add (Cost.finite (stepCost a)) (maxCostList reachList))
        exact Cost.add_le_add (Cost.le_refl _) (Cost.le_trans hSub.1 hSubLeMax)
      refine ⟨hCostLe, ?_⟩
      intro hNotInf
      apply hSub.2
      intro hSubInf
      have hMaxInf : maxCostList reachList = Cost.inf := by
        dsimp only [subEval] at hSubLeMax
        rw [hSubInf] at hSubLeMax
        cases hM : maxCostList reachList with
        | inf => rfl
        | finite _ =>
          rw [hM] at hSubLeMax
          exact False.elim hSubLeMax
      apply hNotInf
      show Cost.add (Cost.finite (stepCost a)) (maxCostList reachList) = Cost.inf
      rw [hMaxInf]
      rfl

/-- Four-state Two-Curtain active-sensing POMDP. -/
inductive TwoCurtainState where
  | hiddenLeft : TwoCurtainState
  | hiddenRight : TwoCurtainState
  | won : TwoCurtainState
  | lost : TwoCurtainState
  deriving DecidableEq, Repr

/-- Bijection between `TwoCurtainState` and `Fin 4`. -/
def twoCurtainToFin : TwoCurtainState → Fin 4
  | .hiddenLeft => ⟨0, by decide⟩
  | .hiddenRight => ⟨1, by decide⟩
  | .won => ⟨2, by decide⟩
  | .lost => ⟨3, by decide⟩

def finToTwoCurtain (s : Fin 4) : TwoCurtainState :=
  match s.val with
  | 0 => .hiddenLeft
  | 1 => .hiddenRight
  | 2 => .won
  | _ => .lost

/-- Actions in the Two-Curtain POMDP (including non-peeking `wait` distinguished via action-conditioned `λ(s', a, o)`). -/
inductive TwoCurtainAction where
  | peek : TwoCurtainAction
  | wait : TwoCurtainAction
  | grabLeft : TwoCurtainAction
  | grabRight : TwoCurtainAction
  deriving DecidableEq, Repr

/-- Observations in the Two-Curtain POMDP. -/
inductive TwoCurtainObs where
  | seeLeft : TwoCurtainObs
  | seeRight : TwoCurtainObs
  | none : TwoCurtainObs
  deriving DecidableEq, Repr

/-- Transition dynamics of the Two-Curtain POMDP. -/
def twoCurtainStep : TwoCurtainState → TwoCurtainAction → TwoCurtainState
  | .hiddenLeft, .peek => .hiddenLeft
  | .hiddenRight, .peek => .hiddenRight
  | .hiddenLeft, .wait => .hiddenLeft
  | .hiddenRight, .wait => .hiddenRight
  | .hiddenLeft, .grabLeft => .won
  | .hiddenRight, .grabLeft => .lost
  | .hiddenLeft, .grabRight => .lost
  | .hiddenRight, .grabRight => .won
  | .won, _ => .won
  | .lost, _ => .lost

/-- Action-conditioned post-transition observation emission of the Two-Curtain POMDP:
    `.peek` reveals the hidden curtain while `.wait` emits `.none` on `{hiddenLeft, hiddenRight}`. -/
def twoCurtainObs : TwoCurtainState → TwoCurtainAction → TwoCurtainObs
  | .hiddenLeft, .peek => .seeLeft
  | .hiddenRight, .peek => .seeRight
  | _, _ => .none

/-- Complete list of observations in the Two-Curtain POMDP. -/
def allTwoCurtainObs : List TwoCurtainObs :=
  [.seeLeft, .seeRight, .none]

/-- Spohn transition cost `τ` for the Two-Curtain POMDP on `Fin 4`. -/
def twoCurtainTau (s : Fin 4) (a : TwoCurtainAction) (s' : Fin 4) : Cost :=
  if (twoCurtainToFin (twoCurtainStep (finToTwoCurtain s) a)).val == s'.val then Cost.finite 0 else Cost.inf

/-- Action-conditioned Spohn observation cost `λ(s', a, o)` for the Two-Curtain POMDP on `Fin 4`:
    `.peek` emits `seeLeft`/`seeRight` while `.wait` emits `.none` on `{hiddenLeft, hiddenRight}`. -/
def twoCurtainLam (s' : Fin 4) (a : TwoCurtainAction) (o : TwoCurtainObs) : Cost :=
  if twoCurtainObs (finToTwoCurtain s') a == o then Cost.finite 0 else Cost.inf

/-- Goal predicate for Two-Curtain on `Fin 4` (`won = 2`). -/
def twoCurtainGoal (s : Fin 4) : Bool :=
  s.val == 2

/-- Initial uniform `{0, ∞}` belief over `{hiddenLeft, hiddenRight}`. -/
def twoCurtainInitBelief (s : Fin 4) : Cost :=
  if s.val < 2 then Cost.finite 0 else Cost.inf

/-- Optimal 2-step contingent active-sensing policy: peek first, then branch on the observed curtain. -/
def twoCurtainOptimalPolicy : PolicyTree TwoCurtainAction TwoCurtainObs :=
  .branch .peek fun
    | .seeLeft => .branch .grabLeft (fun _ => .stop)
    | .seeRight => .branch .grabRight (fun _ => .stop)
    | .none => .stop

private theorem twoCurtain_lost_absorbing (γ : List TwoCurtainAction) :
    execOpenLoop twoCurtainStep γ .lost = .lost := by
  induction γ with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> exact ih

/-- Active Sensing Strict Separation, Non-Vacuous Continuation Guard, and Cumulative Budget Policy-Tree Soundness Theorem:
1. General `r`-plausible soundness with action-conditioned `λ(s', a, o)`, post-transition `obs (T s a) a`, and cumulative decremented budget `r_rem = r - min_u β̃'_o(u)`: for ANY `(T, obs, τ, lam, G, r)` and ANY contingent policy tree `π`, whenever `β(s) + execPolicyDiscrepancy ≤ r`, actual execution cost is `≤ policyEval ... r π β` and finite `policyEval` guarantees `G (execPolicy ... π s) = true`.
2. Unnormalized vs normalized pruning AND cumulative budget decrement witness:
   - On a `λ = 2 > r = 1` glitch, normalized `minAnomaly (viterbiUpdate ...) = 0 ≤ 1`, yet `isReachableObs` checks unnormalized `minAnomaly (viterbiRaw ...) = 2 > 1` and prunes (`false`).
   - With `1`-cost glitch (`λ = 1`) and budget `r = 1`, taking a first glitch decrements `r_rem = 1 - 1 = 0`, pruning a second glitch branch so `policyEval` evaluates to `Cost.finite 2` (whereas `r = 2` retains the second glitch branch at `Cost.finite 3`).
3. Non-vacuity guards against empty beliefs, blocked actions on unsolvable `G = ∅`, partial-domain crash actions, and 3-state silent-drop actions:
   - `.stop` on empty belief `β ≡ Cost.inf` evaluates to `Cost.inf`.
   - Blocked transition (`τ ≡ Cost.inf`) and blocked observation (`lam ≡ Cost.inf`, `reachable = []`) on unsolvable `G = ∅` BOTH evaluate to `Cost.inf`.
   - Partial-domain crash action on `{L, R}` (defined `L → won`, undefined on `R`) evaluates to `Cost.inf`.
   - 3-state silent-drop action on `{0 = L, 1 = R, 2 = won}` (`τ(0, (), 2) = 0`, `τ(1, (), 1) = 0`, `λ(2, (), true) = 0`, `λ(1, (), _) = ∞`, `r = 0`) has reachable observation `true`, yet fails `allPlausibleHaveContinuation` and evaluates to `Cost.inf`.
4. Two-Curtain strict separation and action-conditioned `.wait` witness:
   - `twoCurtainOptimalPolicy` solves both `{hiddenLeft, hiddenRight}`, prunes unreachable `.none` after `.peek`, and evaluates to exact cost `Cost.finite 2`.
   - Non-peeking `.wait` reaches `.none`, prunes `.seeLeft`/`.seeRight`, leaves `{hiddenLeft, hiddenRight}` at rank `0`, and `wait` followed by `twoCurtainOptimalPolicy` evaluates to `Cost.finite 3`.
   - EVERY open-loop word `γ` (over `{peek, wait, grabLeft, grabRight}`) fails on at least one initial belief state. -/
theorem active_sensing_two_curtain_separation :
    (∀ {n : Nat} {A O : Type}
      (T : Fin n → A → Fin n) (obs : Fin n → A → O)
      (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
      (G : Fin n → Bool) (stepCost : A → Nat) (allObs : List O) (r : Nat),
      (∀ o : O, o ∈ allObs) →
      ∀ (π : PolicyTree A O) (β : Fin n → Cost) (s : Fin n),
        Cost.le (Cost.add (β s) (execPolicyDiscrepancy T obs τ lam π s)) (Cost.finite r) →
        Cost.le (Cost.finite (execPolicyCost T obs stepCost π s))
          (policyEval τ lam G stepCost allObs r π β) ∧
        (policyEval τ lam G stepCost allObs r π β ≠ Cost.inf →
          G (execPolicy T obs π s) = true)) ∧
    (let β1 : Fin 1 → Cost := fun _ => Cost.finite 0
     let τ1 : Fin 1 → Unit → Fin 1 → Cost := fun _ _ _ => Cost.finite 0
     let lamGlitch2 : Fin 1 → Unit → Bool → Cost := fun _ _ o => if o then Cost.finite 0 else Cost.finite 2
     let lamGlitch1 : Fin 1 → Unit → Bool → Cost := fun _ _ o => if o then Cost.finite 0 else Cost.finite 1
     let πCum : PolicyTree Unit Bool :=
       .branch () (fun o1 =>
         if o1 then .stop
         else .branch () (fun o2 => if o2 then .stop else .branch () (fun _ => .stop)))
     minAnomaly (viterbiUpdate β1 τ1 lamGlitch2 () false) = Cost.finite 0 ∧
     minAnomaly (viterbiRaw β1 τ1 lamGlitch2 () false) = Cost.finite 2 ∧
     isReachableObs τ1 lamGlitch2 1 β1 () false = false ∧
     policyEval τ1 lamGlitch1 (fun _ => true) (fun _ => 1) [true, false] 1 πCum β1 = Cost.finite 2 ∧
     policyEval τ1 lamGlitch1 (fun _ => true) (fun _ => 1) [true, false] 2 πCum β1 = Cost.finite 3) ∧
    (let βEmpty : Fin 1 → Cost := fun _ => Cost.inf
     let βSingle : Fin 1 → Cost := fun _ => Cost.finite 0
     let τId1 : Fin 1 → Unit → Fin 1 → Cost := fun _ _ _ => Cost.finite 0
     let τBlocked : Fin 1 → Unit → Fin 1 → Cost := fun _ _ _ => Cost.inf
     let lamOk1 : Fin 1 → Unit → Unit → Cost := fun _ _ _ => Cost.finite 0
     let lamBlocked : Fin 1 → Unit → Unit → Cost := fun _ _ _ => Cost.inf
     let βLR : Fin 3 → Cost := fun s => if s.val < 2 then Cost.finite 0 else Cost.inf
     let τCrashR : Fin 3 → Unit → Fin 3 → Cost :=
       fun s _ s' => if s.val = 0 && s'.val = 2 then Cost.finite 0 else Cost.inf
     let lamAll0 : Fin 3 → Unit → Unit → Cost := fun _ _ _ => Cost.finite 0
     let gWon : Fin 3 → Bool := fun s => s.val == 2
     let τSilentDrop : Fin 3 → Unit → Fin 3 → Cost :=
       fun s _ s' =>
         if (s.val == 0 && s'.val == 2) || (s.val == 1 && s'.val == 1) then Cost.finite 0 else Cost.inf
     let lamSilentDrop : Fin 3 → Unit → Bool → Cost :=
       fun s' _ o => if s'.val == 2 && o then Cost.finite 0 else Cost.inf
     policyEval τId1 lamOk1 (fun _ => true) (fun _ => 1) [()] 0 .stop βEmpty = Cost.inf ∧
     policyEval τBlocked lamOk1 (fun _ => false) (fun _ => 1) [()] 0 (.branch () (fun _ => .stop)) βSingle = Cost.inf ∧
     policyEval τId1 lamBlocked (fun _ => false) (fun _ => 1) [()] 0 (.branch () (fun _ => .stop)) βSingle = Cost.inf ∧
     policyEval τCrashR lamAll0 gWon (fun _ => 1) [()] 0 (.branch () (fun _ => .stop)) βLR = Cost.inf ∧
     isReachableObs τSilentDrop lamSilentDrop 0 βLR () true = true ∧
     allPlausibleHaveContinuation τSilentDrop lamSilentDrop [false, true] 0 βLR () = false ∧
     policyEval τSilentDrop lamSilentDrop gWon (fun _ => 1) [false, true] 0 (.branch () (fun _ => .stop)) βLR = Cost.inf) ∧
    (execPolicy twoCurtainStep twoCurtainObs twoCurtainOptimalPolicy .hiddenLeft = .won ∧
     execPolicy twoCurtainStep twoCurtainObs twoCurtainOptimalPolicy .hiddenRight = .won ∧
     isReachableObs twoCurtainTau twoCurtainLam 0 twoCurtainInitBelief .peek .none = false ∧
     policyEval twoCurtainTau twoCurtainLam twoCurtainGoal (fun _ => 1) allTwoCurtainObs 0
       twoCurtainOptimalPolicy twoCurtainInitBelief = Cost.finite 2 ∧
     isReachableObs twoCurtainTau twoCurtainLam 0 twoCurtainInitBelief .wait .none = true ∧
     isReachableObs twoCurtainTau twoCurtainLam 0 twoCurtainInitBelief .wait .seeLeft = false ∧
     isReachableObs twoCurtainTau twoCurtainLam 0 twoCurtainInitBelief .wait .seeRight = false ∧
     viterbiUpdate twoCurtainInitBelief twoCurtainTau twoCurtainLam .wait .none ⟨0, by decide⟩ = Cost.finite 0 ∧
     viterbiUpdate twoCurtainInitBelief twoCurtainTau twoCurtainLam .wait .none ⟨1, by decide⟩ = Cost.finite 0 ∧
     policyEval twoCurtainTau twoCurtainLam twoCurtainGoal (fun _ => 1) allTwoCurtainObs 0
       (.branch .wait (fun _ => twoCurtainOptimalPolicy)) twoCurtainInitBelief = Cost.finite 3 ∧
     (∀ γ : List TwoCurtainAction,
       execOpenLoop twoCurtainStep γ .hiddenLeft ≠ .won ∨
       execOpenLoop twoCurtainStep γ .hiddenRight ≠ .won)) := by
  refine ⟨fun T obs τ lam G stepCost allObs r hComp π β s hDisc =>
      policyEval_sound T obs τ lam G stepCost allObs hComp π r β s hDisc,
    ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro γ
  induction γ with
  | nil =>
    exact Or.inl (by decide)
  | cons a rest ih =>
    cases a with
    | peek =>
      exact ih
    | wait =>
      exact ih
    | grabLeft =>
      right
      change execOpenLoop twoCurtainStep rest .lost ≠ .won
      rw [twoCurtain_lost_absorbing rest]
      decide
    | grabRight =>
      left
      change execOpenLoop twoCurtainStep rest .lost ≠ .won
      rw [twoCurtain_lost_absorbing rest]
      decide

/-!
## 2. Adaptive History-Dependent Adversarial Determinism Obstruction (Matching Pennies + General Finite `Fin m × Fin n` Matrix Games)
-/

/-- Adaptive history-dependent deterministic strategy choosing an action in `A1` from the full interaction history `List (A1 × A2)`. -/
abbrev AdaptiveStrategy (A1 A2 : Type) := List (A1 × A2) → A1

/-- Adaptive history-dependent adversary choosing a counter-action in `A2` from the full interaction history `List (A1 × A2)`. -/
abbrev AdaptiveAdversary (A1 A2 : Type) := List (A1 × A2) → A2

/-- Deterministic repeated-play transcript of `(a1, a2)` pairs over `T` rounds. -/
def playHistory {A1 A2 : Type}
    (π : AdaptiveStrategy A1 A2) (adv : AdaptiveAdversary A1 A2) :
    Nat → List (A1 × A2)
  | 0 => []
  | t + 1 =>
    let hist := playHistory π adv t
    (π hist, adv hist) :: hist

/-- Cumulative integer payoff of adaptive strategy `π` against adaptive adversary `adv` over `T` rounds. -/
def adaptiveCumulativePayoff {A1 A2 : Type} (U : A1 → A2 → Int)
    (π : AdaptiveStrategy A1 A2) (adv : AdaptiveAdversary A1 A2) :
    Nat → Int
  | 0 => 0
  | t + 1 =>
    let hist := playHistory π adv t
    adaptiveCumulativePayoff U π adv t + U (π hist) (adv hist)

/-- Zero-sum `2 × 2` Matching Pennies payoff to Player 1 (`+1` on match, `-1` on mismatch). -/
def matchingPenniesPayoff (a1 a2 : Bool) : Int :=
  if a1 = a2 then 1 else -1

/-- Count of Matching Pennies rounds won (`a1 = a2`, `{0, 1}` win payoff) by adaptive strategy `π` against `adv` over `T` rounds. -/
def adaptiveMatchingPenniesWins
    (π : AdaptiveStrategy Bool Bool) (adv : AdaptiveAdversary Bool Bool) :
    Nat → Nat
  | 0 => 0
  | t + 1 =>
    let hist := playHistory π adv t
    adaptiveMatchingPenniesWins π adv t + (if π hist = adv hist then 1 else 0)

/-- Adversarial Determinism Minimax Obstruction (Adaptive History-Dependent Matching Pennies):
1. For EVERY single-shot deterministic action `a1 : Bool`, there exists a counter-action achieving `-1`.
2. Over ANY horizon `T : Nat`, for EVERY fully adaptive history-dependent deterministic strategy `π : List (Bool × Bool) → Bool`, the explicit simulating counter-adversary `adv hist = !(π hist)` beats `π` on EVERY round `t`, forcing `0` wins out of `T` (exact `{0, 1}` regret `T/2`, i.e., `2 * wins + T = T`) and exact `{-1, +1}` cumulative payoff `-T` (regret `T`).
3. By contrast, symmetric balance over `{true, false}` achieves exact equilibrium sum `0` against EVERY adversary action `a2 : Bool`. -/
theorem adversarial_determinism_matching_pennies_obstruction :
    (∀ a1 : Bool, ∃ a2 : Bool, matchingPenniesPayoff a1 a2 = -1) ∧
    (∀ (π : AdaptiveStrategy Bool Bool) (T : Nat),
      let adv : AdaptiveAdversary Bool Bool := fun hist => !(π hist)
      (∀ t : Nat,
        let hist := playHistory π adv t
        π hist ≠ adv hist ∧ matchingPenniesPayoff (π hist) (adv hist) = -1) ∧
      adaptiveMatchingPenniesWins π adv T = 0 ∧
      2 * adaptiveMatchingPenniesWins π adv T + T = T ∧
      adaptiveCumulativePayoff matchingPenniesPayoff π adv T = -(T : Int)) ∧
    (∀ a2 : Bool, matchingPenniesPayoff true a2 + matchingPenniesPayoff false a2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a1
    cases a1
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · intro π T
    dsimp only
    have hPerRound : ∀ t : Nat,
        π (playHistory π (fun hist => !(π hist)) t) ≠ !(π (playHistory π (fun hist => !(π hist)) t)) ∧
        matchingPenniesPayoff (π (playHistory π (fun hist => !(π hist)) t))
          (!(π (playHistory π (fun hist => !(π hist)) t))) = -1 := by
      intro t
      cases π (playHistory π (fun hist => !(π hist)) t) <;> exact ⟨by decide, rfl⟩
    have hWins : ∀ k : Nat, adaptiveMatchingPenniesWins π (fun hist => !(π hist)) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ t ih =>
        dsimp only [adaptiveMatchingPenniesWins]
        rw [ih]
        have hNe := (hPerRound t).1
        simp only [hNe, ↓reduceIte]
    have hPayoff : ∀ k : Nat, adaptiveCumulativePayoff matchingPenniesPayoff π (fun hist => !(π hist)) k = -(k : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ t ih =>
        dsimp only [adaptiveCumulativePayoff]
        rw [ih, (hPerRound t).2]
        omega
    refine ⟨hPerRound, hWins T, ?_, hPayoff T⟩
    rw [hWins T]
    omega
  · intro a2
    cases a2 <;> rfl

/-- Computable minimum over a finite `Int` list seeded by an accumulator. -/
def foldMinInt : Int → List Int → Int
  | acc, [] => acc
  | acc, x :: xs => foldMinInt (if x ≤ acc then x else acc) xs

/-- Computable maximum over a finite `Int` list seeded by an accumulator. -/
def foldMaxInt : Int → List Int → Int
  | acc, [] => acc
  | acc, x :: xs => foldMaxInt (if acc ≤ x then x else acc) xs

/-- Exact minimum `min_{j : Fin n} f j` for `0 < n`. -/
def finMinInt {n : Nat} (hn : 0 < n) (f : Fin n → Int) : Int :=
  foldMinInt (f ⟨0, hn⟩) ((List.finRange n).map f)

/-- Exact maximum `max_{i : Fin m} f i` for `0 < m`. -/
def finMaxInt {m : Nat} (hm : 0 < m) (f : Fin m → Int) : Int :=
  foldMaxInt (f ⟨0, hm⟩) ((List.finRange m).map f)

/-- Pure maximin value `max_{i : Fin m} min_{j : Fin n} U(i, j)`. -/
def pureMaximin {m n : Nat} (hm : 0 < m) (hn : 0 < n) (U : Fin m → Fin n → Int) : Int :=
  finMaxInt hm (fun i => finMinInt hn (fun j => U i j))

/-- Pure minimax value `min_{j : Fin n} max_{i : Fin m} U(i, j)`. -/
def pureMinimax {m n : Nat} (hm : 0 < m) (hn : 0 < n) (U : Fin m → Fin n → Int) : Int :=
  finMinInt hn (fun j => finMaxInt hm (fun i => U i j))

/-- Constructive best-response counter-action `argmin_{j : Fin n} f j`. -/
def argMinFin {n : Nat} (hn : 0 < n) (f : Fin n → Int) : Fin n :=
  (List.finRange n).foldl (fun best j => if f j ≤ f best then j else best) ⟨0, hn⟩

private theorem foldMinInt_le_acc (acc : Int) (l : List Int) :
    foldMinInt acc l ≤ acc := by
  induction l generalizing acc with
  | nil => exact Int.le_refl acc
  | cons x xs ih =>
    dsimp only [foldMinInt]
    split
    · rename_i hle
      exact Int.le_trans (ih x) hle
    · exact ih acc

private theorem foldMinInt_le_mem (acc : Int) (l : List Int) {y : Int} (hy : y ∈ l) :
    foldMinInt acc l ≤ y := by
  induction l generalizing acc with
  | nil => cases hy
  | cons x xs ih =>
    dsimp only [foldMinInt]
    cases hy with
    | head =>
      split
      · exact foldMinInt_le_acc y xs
      · rename_i hNotLe
        exact Int.le_trans (foldMinInt_le_acc acc xs) (by omega)
    | tail _ hIn =>
      exact ih _ hIn

private theorem le_foldMinInt (acc b : Int) (l : List Int)
    (hAcc : b ≤ acc) (hAll : ∀ y, y ∈ l → b ≤ y) :
    b ≤ foldMinInt acc l := by
  induction l generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
    dsimp only [foldMinInt]
    apply ih
    · split
      · exact hAll x (List.Mem.head xs)
      · exact hAcc
    · intro y hy
      exact hAll y (List.Mem.tail x hy)

private theorem acc_le_foldMaxInt (acc : Int) (l : List Int) :
    acc ≤ foldMaxInt acc l := by
  induction l generalizing acc with
  | nil => exact Int.le_refl acc
  | cons x xs ih =>
    dsimp only [foldMaxInt]
    split
    · rename_i hle
      exact Int.le_trans hle (ih x)
    · exact ih acc

private theorem mem_le_foldMaxInt (acc : Int) (l : List Int) {y : Int} (hy : y ∈ l) :
    y ≤ foldMaxInt acc l := by
  induction l generalizing acc with
  | nil => cases hy
  | cons x xs ih =>
    dsimp only [foldMaxInt]
    cases hy with
    | head =>
      split
      · exact acc_le_foldMaxInt y xs
      · rename_i hNotLe
        exact Int.le_trans (by omega) (acc_le_foldMaxInt acc xs)
    | tail _ hIn =>
      exact ih _ hIn

private theorem foldMaxInt_le (acc b : Int) (l : List Int)
    (hAcc : acc ≤ b) (hAll : ∀ y, y ∈ l → y ≤ b) :
    foldMaxInt acc l ≤ b := by
  induction l generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
    dsimp only [foldMaxInt]
    apply ih
    · split
      · exact hAll x (List.Mem.head xs)
      · exact hAcc
    · intro y hy
      exact hAll y (List.Mem.tail x hy)

private theorem finMinInt_le {n : Nat} (hn : 0 < n) (f : Fin n → Int) (j : Fin n) :
    finMinInt hn f ≤ f j :=
  foldMinInt_le_mem (f ⟨0, hn⟩) ((List.finRange n).map f) (List.mem_map_of_mem (List.mem_finRange j))

private theorem le_finMinInt {n : Nat} (hn : 0 < n) (f : Fin n → Int) (b : Int)
    (hAll : ∀ j : Fin n, b ≤ f j) : b ≤ finMinInt hn f :=
  le_foldMinInt _ b _ (hAll ⟨0, hn⟩) (fun _ hy => by rcases List.mem_map.mp hy with ⟨j, _, rfl⟩; exact hAll j)

private theorem le_finMaxInt {m : Nat} (hm : 0 < m) (f : Fin m → Int) (i : Fin m) :
    f i ≤ finMaxInt hm f :=
  mem_le_foldMaxInt (f ⟨0, hm⟩) ((List.finRange m).map f) (List.mem_map_of_mem (List.mem_finRange i))

private theorem finMaxInt_le {m : Nat} (hm : 0 < m) (f : Fin m → Int) (b : Int)
    (hAll : ∀ i : Fin m, f i ≤ b) : finMaxInt hm f ≤ b :=
  foldMaxInt_le _ b _ (hAll ⟨0, hm⟩) (fun _ hy => by rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; exact hAll i)

private theorem argMinFin_spec {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    ∀ j : Fin n, f (argMinFin hn f) ≤ f j := by
  have hStep : ∀ (l : List (Fin n)) (init : Fin n),
      f (l.foldl (fun best j => if f j ≤ f best then j else best) init) ≤ f init ∧
      (∀ j, j ∈ l → f (l.foldl (fun best k => if f k ≤ f best then k else best) init) ≤ f j) := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨Int.le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init
      dsimp only [List.foldl]
      by_cases hle : f x ≤ f init
      · simp only [hle, ↓reduceIte]
        rcases ih x with ⟨hInit, hMem⟩
        refine ⟨Int.le_trans hInit hle, ?_⟩
        intro j hj
        cases hj with
        | head => exact hInit
        | tail _ hIn => exact hMem j hIn
      · simp only [hle, ↓reduceIte]
        rcases ih init with ⟨hInit, hMem⟩
        refine ⟨hInit, ?_⟩
        intro j hj
        cases hj with
        | head => exact Int.le_trans hInit (by omega)
        | tail _ hIn => exact hMem j hIn
  intro j
  exact (hStep (List.finRange n) ⟨0, hn⟩).2 j (List.mem_finRange j)

private theorem argMinFin_eq_finMinInt {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    f (argMinFin hn f) = finMinInt hn f := by
  have h1 := le_finMinInt hn f (f (argMinFin hn f)) (argMinFin_spec hn f)
  have h2 := finMinInt_le hn f (argMinFin hn f)
  omega

/-- Total integer weight `W = ∑_i w i` of a finite mixed strategy `w : Fin m → Nat`. -/
def mixedWeightSum {m : Nat} (w : Fin m → Nat) : Nat :=
  (List.finRange m).foldl (fun acc i => acc + w i) 0

/-- Scaled integer mixed payoff `∑_i (w i : Int) * U i j` against pure counter-action `j`. -/
def mixedPayoff {m n : Nat} (w : Fin m → Nat) (U : Fin m → Fin n → Int) (j : Fin n) : Int :=
  (List.finRange m).foldl (fun acc i => acc + (w i : Int) * U i j) 0

/-- Pure-strategy weight vector concentrating total weight `W` on row `i0 : Fin m`. -/
def pureWeight {m : Nat} (W : Nat) (i0 : Fin m) : Fin m → Nat :=
  fun i => match i.val == i0.val with
    | true => W
    | false => 0

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hInj : ∀ x y : α, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro hNd
    rcases List.nodup_cons.mp hNd with ⟨hxNot, hNdXs⟩
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hNdXs⟩
    intro hIn
    rcases List.mem_map.mp hIn with ⟨y, hyIn, hyEq⟩
    have hEq : y = x := hInj y x hyEq
    exact hxNot (hEq ▸ hyIn)

private theorem finRange_nodup_constructive (m : Nat) : (List.finRange m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj Fin.succ (fun _ _ h => Fin.succ_inj.mp h) _ ih⟩
    intro hIn
    rcases List.mem_map.mp hIn with ⟨x, _, hxEq⟩
    have hVal := congrArg Fin.val hxEq
    exact Nat.succ_ne_zero x.val hVal

private theorem foldl_mixedPayoff_le_bound {m : Nat}
    (w : Fin m → Nat) (f : Fin m → Int) (B : Int) :
    ∀ (l : List (Fin m)) (accW : Nat) (accP : Int),
      accP ≤ (accW : Int) * B →
      (∀ i, i ∈ l → f i ≤ B) →
      l.foldl (fun acc i => acc + (w i : Int) * f i) accP ≤
        ((l.foldl (fun acc i => acc + w i) accW : Nat) : Int) * B := by
  intro l
  induction l with
  | nil => intro _ _ h _; exact h
  | cons x xs ih =>
    intro accW accP hAcc hAll
    dsimp only [List.foldl]
    apply ih
    · have hFx : f x ≤ B := hAll x (List.Mem.head xs)
      have hWxNonNeg : (0 : Int) ≤ (w x : Int) := by omega
      have hMul : (w x : Int) * f x ≤ (w x : Int) * B :=
        Int.mul_le_mul_of_nonneg_left hFx hWxNonNeg
      have hCast : ((accW + w x : Nat) : Int) * B =
          (accW : Int) * B + (w x : Int) * B := by
        have hAdd : ((accW + w x : Nat) : Int) = (accW : Int) + (w x : Int) := by omega
        rw [hAdd, Int.add_mul]
      rw [hCast]
      omega
    · intro i hi
      exact hAll i (List.Mem.tail x hi)

private theorem foldl_pureWeight_sum_not_mem {m : Nat} (W : Nat) (i0 : Fin m) :
    ∀ (l : List (Fin m)) (acc : Nat),
      i0 ∉ l →
      l.foldl (fun a i => a + pureWeight W i0 i) acc = acc := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro acc hNotIn
    change xs.foldl (fun a i => a + pureWeight W i0 i)
      (acc + match x.val == i0.val with | true => W | false => 0) = acc
    cases hBeq : (x.val == i0.val) with
    | true =>
      have hEq : x = i0 := Fin.ext (Nat.eq_of_beq_eq_true hBeq)
      exact False.elim (hNotIn (hEq ▸ List.Mem.head xs))
    | false =>
      change xs.foldl (fun a i => a + pureWeight W i0 i) (acc + 0) = acc
      rw [Nat.add_zero]
      exact ih acc (fun hIn => hNotIn (List.Mem.tail x hIn))

private theorem foldl_pureWeight_sum_mem {m : Nat} (W : Nat) (i0 : Fin m) :
    ∀ (l : List (Fin m)) (acc : Nat),
      l.Nodup → i0 ∈ l →
      l.foldl (fun a i => a + pureWeight W i0 i) acc = acc + W := by
  intro l
  induction l with
  | nil => intro _ _ hIn; cases hIn
  | cons x xs ih =>
    intro acc hNd hIn
    rcases List.nodup_cons.mp hNd with ⟨hxNotIn, hNdXs⟩
    change xs.foldl (fun a i => a + pureWeight W i0 i)
      (acc + match x.val == i0.val with | true => W | false => 0) = acc + W
    cases hBeq : (x.val == i0.val) with
    | true =>
      have hEq : x = i0 := Fin.ext (Nat.eq_of_beq_eq_true hBeq)
      subst hEq
      exact foldl_pureWeight_sum_not_mem W x xs (acc + W) hxNotIn
    | false =>
      change xs.foldl (fun a i => a + pureWeight W i0 i) (acc + 0) = acc + W
      rw [Nat.add_zero]
      cases hIn with
      | head =>
        have hRefl : (i0.val == i0.val) = true := Nat.beq_refl i0.val
        rw [hRefl] at hBeq
        cases hBeq
      | tail _ hInXs => exact ih acc hNdXs hInXs

private theorem foldl_pureWeight_payoff_not_mem {m n : Nat} (W : Nat) (i0 : Fin m)
    (U : Fin m → Fin n → Int) (j : Fin n) :
    ∀ (l : List (Fin m)) (acc : Int),
      i0 ∉ l →
      l.foldl (fun a i => a + (pureWeight W i0 i : Int) * U i j) acc = acc := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro acc hNotIn
    change xs.foldl (fun a i => a + (pureWeight W i0 i : Int) * U i j)
      (acc + ((match x.val == i0.val with | true => W | false => 0 : Nat) : Int) * U x j) = acc
    cases hBeq : (x.val == i0.val) with
    | true =>
      have hEq : x = i0 := Fin.ext (Nat.eq_of_beq_eq_true hBeq)
      exact False.elim (hNotIn (hEq ▸ List.Mem.head xs))
    | false =>
      change xs.foldl (fun a i => a + (pureWeight W i0 i : Int) * U i j) (acc + (0 : Int) * U x j) = acc
      rw [Int.zero_mul, Int.add_zero]
      exact ih acc (fun hIn => hNotIn (List.Mem.tail x hIn))

private theorem foldl_pureWeight_payoff_mem {m n : Nat} (W : Nat) (i0 : Fin m)
    (U : Fin m → Fin n → Int) (j : Fin n) :
    ∀ (l : List (Fin m)) (acc : Int),
      l.Nodup → i0 ∈ l →
      l.foldl (fun a i => a + (pureWeight W i0 i : Int) * U i j) acc = acc + (W : Int) * U i0 j := by
  intro l
  induction l with
  | nil => intro _ _ hIn; cases hIn
  | cons x xs ih =>
    intro acc hNd hIn
    rcases List.nodup_cons.mp hNd with ⟨hxNotIn, hNdXs⟩
    change xs.foldl (fun a i => a + (pureWeight W i0 i : Int) * U i j)
      (acc + ((match x.val == i0.val with | true => W | false => 0 : Nat) : Int) * U x j) = acc + (W : Int) * U i0 j
    cases hBeq : (x.val == i0.val) with
    | true =>
      have hEq : x = i0 := Fin.ext (Nat.eq_of_beq_eq_true hBeq)
      subst hEq
      exact foldl_pureWeight_payoff_not_mem W x U j xs (acc + (W : Int) * U x j) hxNotIn
    | false =>
      change xs.foldl (fun a i => a + (pureWeight W i0 i : Int) * U i j) (acc + (0 : Int) * U x j) = acc + (W : Int) * U i0 j
      rw [Int.zero_mul, Int.add_zero]
      cases hIn with
      | head =>
        have hRefl : (i0.val == i0.val) = true := Nat.beq_refl i0.val
        rw [hRefl] at hBeq
        cases hBeq
      | tail _ hInXs => exact ih acc hNdXs hInXs

private theorem foldMaxInt_attained (acc : Int) (l : List Int) :
    foldMaxInt acc l = acc ∨ foldMaxInt acc l ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    dsimp only [foldMaxInt]
    split
    · rcases ih x with hEq | hIn
      · right
        rw [hEq]
        exact List.Mem.head xs
      · exact Or.inr (List.Mem.tail x hIn)
    · rcases ih acc with hEq | hIn
      · exact Or.inl hEq
      · exact Or.inr (List.Mem.tail x hIn)

private theorem finMaxInt_attained {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    ∃ iStar : Fin m, finMaxInt hm f = f iStar := by
  unfold finMaxInt
  rcases foldMaxInt_attained (f ⟨0, hm⟩) ((List.finRange m).map f) with hEq | hIn
  · exact ⟨⟨0, hm⟩, hEq⟩
  · rcases List.mem_map.mp hIn with ⟨iStar, _, hFi⟩
    exact ⟨iStar, hFi.symm⟩

private theorem pureWeight_mixedWeightSum {m : Nat} (W : Nat) (i0 : Fin m) :
    mixedWeightSum (pureWeight W i0) = W := by
  unfold mixedWeightSum
  rw [foldl_pureWeight_sum_mem W i0 (List.finRange m) 0 (finRange_nodup_constructive m) (List.mem_finRange i0)]
  exact Nat.zero_add W

private theorem pureWeight_mixedPayoff {m n : Nat} (W : Nat) (i0 : Fin m)
    (U : Fin m → Fin n → Int) (j : Fin n) :
    mixedPayoff (pureWeight W i0) U j = (W : Int) * U i0 j := by
  unfold mixedPayoff
  rw [foldl_pureWeight_payoff_mem W i0 U j (List.finRange m) 0 (finRange_nodup_constructive m) (List.mem_finRange i0)]
  exact Int.zero_add _

private theorem finMinInt_pureWeight {m n : Nat} (hn : 0 < n) (W : Nat) (i0 : Fin m)
    (U : Fin m → Fin n → Int) :
    finMinInt hn (mixedPayoff (pureWeight W i0) U) =
      (W : Int) * finMinInt hn (fun j => U i0 j) := by
  have hLe1 : finMinInt hn (mixedPayoff (pureWeight W i0) U) ≤ (W : Int) * finMinInt hn (fun j => U i0 j) := by
    let jMin := argMinFin hn (fun j => U i0 j)
    have h1 := finMinInt_le hn (mixedPayoff (pureWeight W i0) U) jMin
    rw [pureWeight_mixedPayoff W i0 U jMin, argMinFin_eq_finMinInt hn (fun j => U i0 j)] at h1
    exact h1
  have hLe2 : (W : Int) * finMinInt hn (fun j => U i0 j) ≤ finMinInt hn (mixedPayoff (pureWeight W i0) U) := by
    apply le_finMinInt hn
    intro j
    rw [pureWeight_mixedPayoff W i0 U j]
    have hNonNeg : (0 : Int) ≤ (W : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_left (finMinInt_le hn (fun j' => U i0 j') j) hNonNeg
  omega

/-- General Finite `Fin m × Fin n` Zero-Sum Saddle-Free Minimax Obstruction:
1. Weak minimax duality: `pureMaximin ≤ pureMinimax` for every finite payoff matrix `U : Fin m → Fin n → Int`.
2. Pure-to-mixed embedding: there exists a unit-weight mixed strategy `w0 : Fin m → Nat` (`mixedWeightSum w0 = 1`) attaining `pureMaximin` against every pure counter-action `j`.
3. For EVERY adaptive history-dependent deterministic strategy `π : AdaptiveStrategy (Fin m) (Fin n)` and EVERY horizon `T`, the constructive best-response adversary `adv hist = argMinFin hn (U (π hist))` holds Player 1 to at most `pureMaximin` on EVERY round and at most `T * pureMaximin` cumulatively.
4. Whenever the game has no pure saddle point (`pureMaximin < pureMinimax`), every adaptive deterministic strategy suffers cumulative shortfall at least `T * (pureMinimax - pureMaximin)` with strict per-round gap `pureMinimax - pureMaximin > 0`.
5. For EVERY explicit integer mixed-strategy weight vector `w : Fin m → Nat` (`W = mixedWeightSum w > 0`) and guaranteed scaled mixed payoff `V : Int` (`∀ j, V ≤ mixedPayoff w U j`):
   - `V ≤ (W : Int) * pureMinimax hm hn U` (mixed payoff is bounded above by pure minimax),
   - `(W : Int) * adaptiveCumulativePayoff U π adv T + (T : Int) * (V - (W : Int) * pureMaximin hm hn U) ≤ (T : Int) * V` (exact scaled cumulative shortfall), and
   - whenever `V` is security-optimal across weight-`W` strategies (`∀ w', mixedWeightSum w' = W → finMinInt hn (mixedPayoff w' U) ≤ V`), constructively `(W : Int) * pureMaximin hm hn U ≤ V`. -/
theorem finite_game_saddle_free_minimax_obstruction {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (U : Fin m → Fin n → Int) :
    pureMaximin hm hn U ≤ pureMinimax hm hn U ∧
    (∃ w0 : Fin m → Nat, mixedWeightSum w0 = 1 ∧
      ∀ j : Fin n, pureMaximin hm hn U ≤ mixedPayoff w0 U j) ∧
    (∀ (π : AdaptiveStrategy (Fin m) (Fin n)) (T : Nat),
      let adv : AdaptiveAdversary (Fin m) (Fin n) :=
        fun hist => argMinFin hn (fun j => U (π hist) j)
      (∀ t : Nat,
        let hist := playHistory π adv t
        U (π hist) (adv hist) ≤ pureMaximin hm hn U) ∧
      adaptiveCumulativePayoff U π adv T ≤ (T : Int) * pureMaximin hm hn U ∧
      (pureMaximin hm hn U < pureMinimax hm hn U →
        let gap := pureMinimax hm hn U - pureMaximin hm hn U
        0 < gap ∧
        (T : Int) * gap ≤
          (T : Int) * pureMinimax hm hn U - adaptiveCumulativePayoff U π adv T) ∧
      (∀ (w : Fin m → Nat) (V : Int),
        let W := mixedWeightSum w
        0 < W →
        (∀ j : Fin n, V ≤ mixedPayoff w U j) →
        V ≤ (W : Int) * pureMinimax hm hn U ∧
        (W : Int) * adaptiveCumulativePayoff U π adv T +
          (T : Int) * (V - (W : Int) * pureMaximin hm hn U) ≤ (T : Int) * V ∧
        ((∀ w' : Fin m → Nat, mixedWeightSum w' = W →
            finMinInt hn (mixedPayoff w' U) ≤ V) →
          (W : Int) * pureMaximin hm hn U ≤ V))) := by
  have hWeak : pureMaximin hm hn U ≤ pureMinimax hm hn U := by
    apply le_finMinInt hn
    intro j
    apply finMaxInt_le hm
    intro i
    exact Int.le_trans (finMinInt_le hn (fun j' => U i j') j) (le_finMaxInt hm (fun i' => U i' j) i)
  have hPureEmbed : ∃ w0 : Fin m → Nat, mixedWeightSum w0 = 1 ∧
      ∀ j : Fin n, pureMaximin hm hn U ≤ mixedPayoff w0 U j := by
    rcases finMaxInt_attained hm (fun i => finMinInt hn (fun j => U i j)) with ⟨iStar, hEq⟩
    refine ⟨pureWeight 1 iStar, pureWeight_mixedWeightSum 1 iStar, ?_⟩
    intro j
    rw [pureWeight_mixedPayoff 1 iStar U j]
    have hOne : ((1 : Nat) : Int) * U iStar j = U iStar j := Int.one_mul _
    rw [hOne]
    change finMaxInt hm (fun i => finMinInt hn (fun j => U i j)) ≤ U iStar j
    rw [hEq]
    exact finMinInt_le hn (fun j' => U iStar j') j
  refine ⟨hWeak, hPureEmbed, ?_⟩
  intro π T
  dsimp only
  let adv : AdaptiveAdversary (Fin m) (Fin n) := fun hist => argMinFin hn (fun j => U (π hist) j)
  have hRound : ∀ t : Nat, U (π (playHistory π adv t)) (adv (playHistory π adv t)) ≤ pureMaximin hm hn U := by
    intro t
    have hEq := argMinFin_eq_finMinInt hn (fun j => U (π (playHistory π adv t)) j)
    show U (π (playHistory π adv t)) (argMinFin hn (fun j => U (π (playHistory π adv t)) j)) ≤ pureMaximin hm hn U
    rw [hEq]
    exact le_finMaxInt hm (fun i => finMinInt hn (fun j => U i j)) (π (playHistory π adv t))
  have hCum : adaptiveCumulativePayoff U π adv T ≤ (T : Int) * pureMaximin hm hn U := by
    induction T with
    | zero =>
      dsimp only [adaptiveCumulativePayoff]
      change (0 : Int) ≤ (0 : Int) * pureMaximin hm hn U
      rw [Int.zero_mul]
      exact Int.le_refl 0
    | succ t ih =>
      dsimp only [adaptiveCumulativePayoff]
      have hRt := hRound t
      have hCast : ((t + 1 : Nat) : Int) * pureMaximin hm hn U =
          (t : Int) * pureMaximin hm hn U + pureMaximin hm hn U := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      rw [hCast]
      exact Int.add_le_add ih hRt
  refine ⟨hRound, hCum, ?_, ?_⟩
  · intro hStrict
    refine ⟨Int.sub_pos.mpr hStrict, ?_⟩
    rw [Int.mul_sub]
    dsimp only [adv] at hCum
    exact Int.sub_le_sub_left hCum ((T : Int) * pureMinimax hm hn U)
  · intro w V hWPos hMix
    let W := mixedWeightSum w
    have hWPosInt : (0 : Int) < (W : Int) := Int.ofNat_lt.mpr hWPos
    have hUpper : V ≤ (W : Int) * pureMinimax hm hn U := by
      let jStar := argMinFin hn (fun j => finMaxInt hm (fun i => U i j))
      have hjStarEq : finMaxInt hm (fun i => U i jStar) = pureMinimax hm hn U :=
        argMinFin_eq_finMinInt hn (fun j => finMaxInt hm (fun i => U i j))
      have hRowLe : ∀ i : Fin m, i ∈ List.finRange m → U i jStar ≤ pureMinimax hm hn U := by
        intro i _
        rw [← hjStarEq]
        exact le_finMaxInt hm (fun i' => U i' jStar) i
      have hMixLe : mixedPayoff w U jStar ≤ (W : Int) * pureMinimax hm hn U := by
        unfold mixedPayoff
        have hBase : (0 : Int) ≤ ((0 : Nat) : Int) * pureMinimax hm hn U := by
          change (0 : Int) ≤ (0 : Int) * pureMinimax hm hn U
          rw [Int.zero_mul]
          exact Int.le_refl 0
        exact foldl_mixedPayoff_le_bound w (fun i => U i jStar) (pureMinimax hm hn U)
          (List.finRange m) 0 0 hBase hRowLe
      exact Int.le_trans (hMix jStar) hMixLe
    have hShortfall :
        (W : Int) * adaptiveCumulativePayoff U π adv T +
          (T : Int) * (V - (W : Int) * pureMaximin hm hn U) ≤ (T : Int) * V := by
      have hNonNegW : (0 : Int) ≤ (W : Int) := Int.le_of_lt hWPosInt
      have hMul := Int.mul_le_mul_of_nonneg_left hCum hNonNegW
      have hSub : (T : Int) * (V - (W : Int) * pureMaximin hm hn U) =
          (T : Int) * V - (T : Int) * ((W : Int) * pureMaximin hm hn U) := Int.mul_sub _ _ _
      have hComm : (W : Int) * ((T : Int) * pureMaximin hm hn U) =
          (T : Int) * ((W : Int) * pureMaximin hm hn U) := by
        rw [← Int.mul_assoc, Int.mul_comm (W : Int) (T : Int), Int.mul_assoc]
      rw [hComm] at hMul
      rw [hSub]
      have hAdd := Int.add_le_add_right hMul ((T : Int) * V - (T : Int) * ((W : Int) * pureMaximin hm hn U))
      rw [Int.add_comm ((T : Int) * ((W : Int) * pureMaximin hm hn U)), Int.sub_add_cancel] at hAdd
      exact hAdd
    refine ⟨hUpper, hShortfall, ?_⟩
    intro hOpt
    rcases finMaxInt_attained hm (fun i => finMinInt hn (fun j => U i j)) with ⟨iStar, hEq⟩
    have hOptPure := hOpt (pureWeight W iStar) (pureWeight_mixedWeightSum W iStar)
    rw [finMinInt_pureWeight hn W iStar U] at hOptPure
    change (W : Int) * finMaxInt hm (fun i => finMinInt hn (fun j => U i j)) ≤ V
    rw [hEq]
    exact hOptPure

/-!
## 3. Absorbing-Top Lexicographic-Pareto Quantale `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}`
-/

/-- Fixed-dimension absorbing-top Lexicographic-Pareto cost `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}`.
    Collapsing unviable states into a single absorbing top element `.top` guarantees order-monotonicity
    of `+` across all operands (eliminating the order-reversal pathology of `Cost ×_lex List Cost`). -/
inductive LexParetoCost (m : Nat) where
  | finite (viability : Nat) (objectives : Fin m → Cost) : LexParetoCost m
  | top : LexParetoCost m

/-- Additive identity `(0, [0, ..., 0])` in `Q_viable`. -/
def lexParetoZero (m : Nat) : LexParetoCost m :=
  .finite 0 (fun _ => Cost.finite 0)

/-- Monoidal addition in `Q_viable` with absorbing `.top`. -/
def lexParetoAdd {m : Nat} : LexParetoCost m → LexParetoCost m → LexParetoCost m
  | .finite v1 f1, .finite v2 f2 => .finite (v1 + v2) (fun i => Cost.add (f1 i) (f2 i))
  | _, _ => .top

/-- Partial order `≤` on `Q_viable`: `.top` sits above all finite elements; finite elements compare
    lexicographically on `viability : Nat` and Pareto-componentwise on `objectives : Fin m → Cost`. -/
def lexParetoLe {m : Nat} : LexParetoCost m → LexParetoCost m → Prop
  | _, .top => True
  | .top, .finite _ _ => False
  | .finite v1 f1, .finite v2 f2 =>
      v1 < v2 ∨ (v1 = v2 ∧ ∀ i : Fin m, Cost.le (f1 i) (f2 i))

/-- Strict dominance `<` on `Q_viable`. -/
def lexParetoLt {m : Nat} (a b : LexParetoCost m) : Prop :=
  lexParetoLe a b ∧ a ≠ b

/-- Exact binary greatest lower bound (meet) `a ⊓ b` in `Q_viable`. -/
def lexParetoInf {m : Nat} : LexParetoCost m → LexParetoCost m → LexParetoCost m
  | .top, b => b
  | a, .top => a
  | .finite v1 f1, .finite v2 f2 =>
      if v1 < v2 then
        .finite v1 f1
      else if v2 < v1 then
        .finite v2 f2
      else
        .finite v1 (fun i => Cost.min (f1 i) (f2 i))

private theorem cost_add_min_distrib (a b c : Cost) :
    Cost.add (Cost.min a b) c = Cost.min (Cost.add a c) (Cost.add b c) := by
  cases a with
  | inf =>
    cases b <;> cases c <;> rfl
  | finite x =>
    cases b with
    | inf =>
      cases c <;> rfl
    | finite y =>
      cases c with
      | inf => rfl
      | finite z =>
        apply congrArg Cost.finite
        change min x y + z = min (x + z) (y + z)
        omega

private theorem lexParetoLe_refl {m : Nat} (a : LexParetoCost m) : lexParetoLe a a := by
  cases a with
  | top => trivial
  | finite v f => exact Or.inr ⟨rfl, fun i => Cost.le_refl (f i)⟩

private theorem lexParetoLe_trans {m : Nat} {a b c : LexParetoCost m}
    (hab : lexParetoLe a b) (hbc : lexParetoLe b c) : lexParetoLe a c := by
  cases c with
  | top => trivial
  | finite v3 f3 =>
    cases b with
    | top => exact False.elim hbc
    | finite v2 f2 =>
      cases a with
      | top => exact False.elim hab
      | finite v1 f1 =>
        rcases hab with h12 | ⟨h12, hf12⟩
        · rcases hbc with h23 | ⟨h23, _⟩
          · exact Or.inl (Nat.lt_trans h12 h23)
          · exact Or.inl (h23 ▸ h12)
        · rcases hbc with h23 | ⟨h23, hf23⟩
          · exact Or.inl (h12.symm ▸ h23)
          · exact Or.inr ⟨h12.trans h23, fun i => Cost.le_trans (hf12 i) (hf23 i)⟩

private theorem lexParetoLe_antisymm {m : Nat} {a b : LexParetoCost m}
    (hab : lexParetoLe a b) (hba : lexParetoLe b a) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | finite _ _ => exact False.elim hab
  | finite v1 f1 =>
    cases b with
    | top => exact False.elim hba
    | finite v2 f2 =>
      rcases hab with h12 | ⟨h12, hf12⟩
      · rcases hba with h21 | ⟨h21, _⟩
        · exact False.elim (Nat.lt_asymm h12 h21)
        · exact False.elim (Nat.lt_irrefl v1 (h21 ▸ h12))
      · rcases hba with h21 | ⟨_, hf21⟩
        · exact False.elim (Nat.lt_irrefl v1 (h12 ▸ h21))
        · subst h12
          have hfEq : f1 = f2 := funext (fun i => Cost.le_antisymm (hf12 i) (hf21 i))
          rw [hfEq]

/-- Absorbing-Top Lexicographic-Pareto Quantale Theorem (`Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}`):
1. Commutative monoid with unit `lexParetoZero` and absorbing `.top` (`assoc`, `comm`, `zero`, `top`).
2. Partial order on `lexParetoLe` (`refl`, `trans`, `antisymm`) and strict partial order on `lexParetoLt` (`irrefl`, `asymm`, `trans`), with strict viability and `.top` dominance.
3. Exact monotonicity of `+`: `lexParetoLe a b → lexParetoLe (lexParetoAdd a c) (lexParetoAdd b c)` (ruling out any `∞`-coordinate order reversal).
4. Exact greatest lower bound `lexParetoInf` and unconditional quantale distributivity:
   `lexParetoAdd (lexParetoInf a b) c = lexParetoInf (lexParetoAdd a c) (lexParetoAdd b c)`.
5. Explicit `m = 2` Pareto incomparability witness proving `lexParetoLe` is a genuine partial (non-total) order. -/
theorem lex_pareto_quantale_strict_partial_order :
    (∀ {m : Nat} (a b c : LexParetoCost m),
      lexParetoAdd (lexParetoAdd a b) c = lexParetoAdd a (lexParetoAdd b c) ∧
      lexParetoAdd a b = lexParetoAdd b a ∧
      lexParetoAdd (lexParetoZero m) a = a ∧
      lexParetoAdd a (lexParetoZero m) = a ∧
      lexParetoAdd .top a = .top ∧
      lexParetoAdd a .top = .top) ∧
    (∀ {m : Nat} (a b c : LexParetoCost m),
      lexParetoLe a a ∧
      (lexParetoLe a b → lexParetoLe b c → lexParetoLe a c) ∧
      (lexParetoLe a b → lexParetoLe b a → a = b) ∧
      ¬ lexParetoLt a a ∧
      (lexParetoLt a b → ¬ lexParetoLt b a) ∧
      (lexParetoLt a b → lexParetoLt b c → lexParetoLt a c)) ∧
    (∀ {m : Nat} (v1 v2 : Nat) (f1 f2 : Fin m → Cost),
      (v1 < v2 → lexParetoLt (.finite v1 f1) (.finite v2 f2)) ∧
      lexParetoLt (.finite v1 f1) .top) ∧
    (∀ {m : Nat} (a b c : LexParetoCost m),
      lexParetoLe a b → lexParetoLe (lexParetoAdd a c) (lexParetoAdd b c)) ∧
    (∀ {m : Nat} (a b c : LexParetoCost m),
      lexParetoLe (lexParetoInf a b) a ∧
      lexParetoLe (lexParetoInf a b) b ∧
      (lexParetoLe c a → lexParetoLe c b → lexParetoLe c (lexParetoInf a b)) ∧
      lexParetoAdd (lexParetoInf a b) c =
        lexParetoInf (lexParetoAdd a c) (lexParetoAdd b c)) ∧
    (let pA : LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Cost.finite 1 else Cost.finite 2)
     let pB : LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Cost.finite 2 else Cost.finite 1)
     ¬ lexParetoLe pA pB ∧ ¬ lexParetoLe pB pA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m a b c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases a <;> cases b <;> cases c <;> simp only [lexParetoAdd]
      rw [Nat.add_assoc]
      congr 1
      funext i
      exact Cost.add_assoc _ _ _
    · cases a <;> cases b <;> simp only [lexParetoAdd]
      rw [Nat.add_comm]
      congr 1
      funext i
      exact Cost.add_comm _ _
    · cases a with
      | top => rfl
      | finite v f =>
        simp only [lexParetoZero, lexParetoAdd, Nat.zero_add]
        congr 1
        funext i
        exact Cost.add_zero_left (f i)
    · cases a with
      | top => rfl
      | finite v f =>
        simp only [lexParetoZero, lexParetoAdd, Nat.add_zero]
        congr 1
        funext i
        exact Cost.add_zero_right (f i)
    · cases a <;> rfl
    · cases a <;> rfl
  · intro m a b c
    refine ⟨lexParetoLe_refl a, lexParetoLe_trans, lexParetoLe_antisymm,
      fun h => h.2 rfl, ?_, ?_⟩
    · intro hab hba
      exact hab.2 (lexParetoLe_antisymm hab.1 hba.1)
    · intro hab hbc
      refine ⟨lexParetoLe_trans hab.1 hbc.1, ?_⟩
      intro hEq
      subst hEq
      exact hab.2 (lexParetoLe_antisymm hab.1 hbc.1)
  · intro m v1 v2 f1 f2
    refine ⟨fun hlt => ⟨Or.inl hlt, fun hEq => Nat.ne_of_lt hlt (LexParetoCost.finite.inj hEq).1⟩,
      ⟨trivial, fun hEq => by cases hEq⟩⟩
  · intro m a b c hab
    cases c with
    | top =>
      cases a <;> cases b <;> trivial
    | finite v3 f3 =>
      cases b with
      | top =>
        cases a <;> trivial
      | finite v2 f2 =>
        cases a with
        | top => exact False.elim hab
        | finite v1 f1 =>
          simp only [lexParetoAdd, lexParetoLe]
          rcases hab with hLt | ⟨hEq, hObj⟩
          · exact Or.inl (Nat.add_lt_add_right hLt v3)
          · exact Or.inr ⟨congrArg (· + v3) hEq, fun i => Cost.add_le_add (hObj i) (Cost.le_refl (f3 i))⟩
  · intro m a b c
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a with
      | top => cases b <;> trivial
      | finite v1 f1 =>
        cases b with
        | top => exact lexParetoLe_refl _
        | finite v2 f2 =>
          dsimp only [lexParetoInf]
          split
          · exact lexParetoLe_refl _
          · split
            · rename_i h21; exact Or.inl h21
            · exact Or.inr ⟨rfl, fun i => Cost.min_le_left (f1 i) (f2 i)⟩
    · cases a with
      | top => cases b <;> exact lexParetoLe_refl _
      | finite v1 f1 =>
        cases b with
        | top => trivial
        | finite v2 f2 =>
          dsimp only [lexParetoInf]
          split
          · rename_i h12; exact Or.inl h12
          · split
            · exact lexParetoLe_refl _
            · rename_i hNot12 hNot21
              have hEq : v1 = v2 := by omega
              exact Or.inr ⟨hEq, fun i => Cost.min_le_right (f1 i) (f2 i)⟩
    · intro hca hcb
      cases a with
      | top => exact hcb
      | finite v1 f1 =>
        cases b with
        | top => exact hca
        | finite v2 f2 =>
          cases c with
          | top => exact False.elim hca
          | finite vc fc =>
            dsimp only [lexParetoInf]
            split
            · exact hca
            · split
              · exact hcb
              · rename_i hNot12 hNot21
                have hEq12 : v1 = v2 := by omega
                subst hEq12
                rcases hca with h1 | ⟨rfl, hf1⟩
                · exact Or.inl h1
                · rcases hcb with h2 | ⟨_, hf2⟩
                  · exact Or.inl h2
                  · exact Or.inr ⟨rfl, fun i => Cost.le_min (hf1 i) (hf2 i)⟩
    · cases c with
      | top =>
        have hTopR : ∀ x : LexParetoCost m, lexParetoAdd x .top = .top := fun x => by cases x <;> rfl
        rw [hTopR, hTopR, hTopR]
        rfl
      | finite v3 f3 =>
        cases a with
        | top =>
          cases b <;> rfl
        | finite v1 f1 =>
          cases b with
          | top => rfl
          | finite v2 f2 =>
            dsimp only [lexParetoInf, lexParetoAdd]
            by_cases h12 : v1 < v2
            · have h12' : v1 + v3 < v2 + v3 := Nat.add_lt_add_right h12 v3
              simp only [h12, h12', ↓reduceIte]
            · by_cases h21 : v2 < v1
              · have hNot12' : ¬ (v1 + v3 < v2 + v3) := by omega
                have h21' : v2 + v3 < v1 + v3 := Nat.add_lt_add_right h21 v3
                simp only [h12, h21, hNot12', h21', ↓reduceIte]
              · have hNot12' : ¬ (v1 + v3 < v2 + v3) := by omega
                have hNot21' : ¬ (v2 + v3 < v1 + v3) := by omega
                simp only [h12, h21, hNot12', hNot21', ↓reduceIte]
                congr 1
                funext i
                exact cost_add_min_distrib (f1 i) (f2 i) (f3 i)
  · dsimp only
    constructor
    · intro h
      rcases h with hLt | ⟨_, hObj⟩
      · exact Nat.lt_irrefl 0 hLt
      · have h1 := hObj ⟨1, by decide⟩
        exact (by decide : ¬ (2 ≤ 1)) h1
    · intro h
      rcases h with hLt | ⟨_, hObj⟩
      · exact Nat.lt_irrefl 0 hLt
      · have h0 := hObj ⟨0, by decide⟩
        exact (by decide : ¬ (2 ≤ 1)) h0

/-!
## 3B. Constructive Pareto-Antichain Quantale `𝒫_↑(Q_viable)` (Exact Upward-Closed Antichain Monoid & Distributivity)
-/

/-- Computable Boolean order `a ≤ b` on `Cost = ℕ ∪ {∞}`. -/
def costLeB : Cost → Cost → Bool
  | .finite a, .finite b => decide (a ≤ b)
  | .finite _, .inf => true
  | .inf, .finite _ => false
  | .inf, .inf => true

private theorem costLeB_iff (a b : Cost) : costLeB a b = true ↔ Cost.le a b := by
  cases a with
  | finite x =>
    cases b with
    | finite y => exact decide_eq_true_iff
    | inf => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | inf =>
    cases b with
    | finite _ => exact ⟨fun h => (by cases h), fun h => False.elim h⟩
    | inf => exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- Computable Boolean partial order `a ≤ b` on `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}`. -/
def lexParetoLeB {m : Nat} : LexParetoCost m → LexParetoCost m → Bool
  | _, .top => true
  | .top, .finite _ _ => false
  | .finite v1 f1, .finite v2 f2 =>
    decide (v1 < v2) || (decide (v1 = v2) && (List.finRange m).all (fun i => costLeB (f1 i) (f2 i)))

private theorem lexParetoLeB_iff {m : Nat} (a b : LexParetoCost m) :
    lexParetoLeB a b = true ↔ lexParetoLe a b := by
  cases b with
  | top =>
    cases a <;> exact ⟨fun _ => trivial, fun _ => rfl⟩
  | finite v2 f2 =>
    cases a with
    | top => exact ⟨fun h => (by cases h), fun h => False.elim h⟩
    | finite v1 f1 =>
      unfold lexParetoLeB lexParetoLe
      rw [Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, List.all_eq_true]
      constructor
      · intro h
        rcases h with hLt | ⟨hEq, hAll⟩
        · exact Or.inl hLt
        · exact Or.inr ⟨hEq, fun i => (costLeB_iff _ _).mp (hAll i (List.mem_finRange i))⟩
      · intro h
        rcases h with hLt | ⟨hEq, hAll⟩
        · exact Or.inl hLt
        · exact Or.inr ⟨hEq, fun i _ => (costLeB_iff _ _).mpr (hAll i)⟩

/-- Upward-closure membership `x ∈ ↑U`: some element `u ∈ U` satisfies `u ≤ x` in `Q_viable`. -/
def inUpwardClosure {m : Nat} (U : List (LexParetoCost m)) (x : LexParetoCost m) : Prop :=
  ∃ u, u ∈ U ∧ lexParetoLe u x

/-- Minimal duplicate-free Pareto antichain predicate: every pair of distinct list entries is strictly incomparable. -/
def IsParetoAntichain {m : Nat} : List (LexParetoCost m) → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → ¬ lexParetoLe x y ∧ ¬ lexParetoLe y x) ∧ IsParetoAntichain xs

/-- Incremental minimal-antichain insertion: drops `x` if dominated/duplicated by `acc`,
    otherwise removes elements of `acc` dominated by `x` and prepends `x`. -/
def paretoInsert {m : Nat} (x : LexParetoCost m) (acc : List (LexParetoCost m)) : List (LexParetoCost m) :=
  if acc.any (fun y => lexParetoLeB y x) then
    acc
  else
    x :: acc.filter (fun y => !(lexParetoLeB x y))

/-- Constructive reduction of any finite list of `Q_viable` costs to its minimal Pareto antichain. -/
def paretoAntichainReduce {m : Nat} : List (LexParetoCost m) → List (LexParetoCost m)
  | [] => []
  | x :: xs => paretoInsert x (paretoAntichainReduce xs)

/-- Antichain join (nondeterministic choice / union in `𝒫_↑(Q_viable)`). -/
def paretoUnion {m : Nat} (A B : List (LexParetoCost m)) : List (LexParetoCost m) :=
  paretoAntichainReduce (A ++ B)

/-- Antichain monoidal composition (Minkowski sum in `𝒫_↑(Q_viable)`). -/
def paretoMinkowskiAdd {m : Nat} (A B : List (LexParetoCost m)) : List (LexParetoCost m) :=
  paretoAntichainReduce (A.flatMap (fun a => B.map (lexParetoAdd a)))

/-- Monoidal identity `{ (0, [0, ..., 0]) }` of `𝒫_↑(Q_viable)`. -/
def paretoOne (m : Nat) : List (LexParetoCost m) :=
  [lexParetoZero m]

private theorem isParetoAntichain_filter {m : Nat} (p : LexParetoCost m → Bool) :
    ∀ l : List (LexParetoCost m), IsParetoAntichain l → IsParetoAntichain (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hHead, hTail⟩ => by
    rw [List.filter_cons]
    cases p x with
    | false => exact isParetoAntichain_filter p xs hTail
    | true =>
      refine ⟨?_, isParetoAntichain_filter p xs hTail⟩
      intro y hy
      exact hHead y (List.mem_filter.mp hy).1

private theorem paretoInsert_antichain {m : Nat} (x : LexParetoCost m) (acc : List (LexParetoCost m))
    (hAcc : IsParetoAntichain acc) :
    IsParetoAntichain (paretoInsert x acc) := by
  unfold paretoInsert
  cases hAny : acc.any (fun y => lexParetoLeB y x) with
  | true => exact hAcc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, isParetoAntichain_filter _ acc hAcc⟩
    intro y hy
    rcases List.mem_filter.mp hy with ⟨hyAcc, hNotXY⟩
    constructor
    · intro hLe
      have hB : lexParetoLeB x y = true := (lexParetoLeB_iff x y).mpr hLe
      rw [hB] at hNotXY
      cases hNotXY
    · intro hLe
      have hB : lexParetoLeB y x = true := (lexParetoLeB_iff y x).mpr hLe
      have hTrue : acc.any (fun z => lexParetoLeB z x) = true :=
        List.any_eq_true.mpr ⟨y, hyAcc, hB⟩
      rw [hTrue] at hAny
      cases hAny

private theorem paretoAntichainReduce_antichain {m : Nat} :
    ∀ U : List (LexParetoCost m), IsParetoAntichain (paretoAntichainReduce U)
  | [] => trivial
  | x :: xs => paretoInsert_antichain x (paretoAntichainReduce xs) (paretoAntichainReduce_antichain xs)

private theorem paretoInsert_upward_iff {m : Nat} (x : LexParetoCost m)
    (acc : List (LexParetoCost m)) (z : LexParetoCost m) :
    inUpwardClosure (paretoInsert x acc) z ↔ lexParetoLe x z ∨ inUpwardClosure acc z := by
  unfold paretoInsert
  cases hAny : acc.any (fun y => lexParetoLeB y x) with
  | true =>
    simp only [↓reduceIte]
    constructor
    · intro h; exact Or.inr h
    · intro h
      rcases h with hxz | hAcc
      · rcases List.any_eq_true.mp hAny with ⟨y, hyAcc, hyxB⟩
        exact ⟨y, hyAcc, lexParetoLe_trans ((lexParetoLeB_iff y x).mp hyxB) hxz⟩
      · exact hAcc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro ⟨u, huIn, huz⟩
      cases huIn with
      | head => exact Or.inl huz
      | tail _ huFilt =>
        exact Or.inr ⟨u, (List.mem_filter.mp huFilt).1, huz⟩
    · intro h
      rcases h with hxz | ⟨y, hyAcc, hyz⟩
      · exact ⟨x, List.Mem.head _, hxz⟩
      · cases hxy : lexParetoLeB x y with
        | true =>
          exact ⟨x, List.Mem.head _, lexParetoLe_trans ((lexParetoLeB_iff x y).mp hxy) hyz⟩
        | false =>
          refine ⟨y, List.Mem.tail x (List.mem_filter.mpr ⟨hyAcc, ?_⟩), hyz⟩
          rw [hxy]
          rfl

private theorem paretoAntichainReduce_upward_iff {m : Nat}
    (U : List (LexParetoCost m)) (z : LexParetoCost m) :
    inUpwardClosure (paretoAntichainReduce U) z ↔ inUpwardClosure U z := by
  induction U with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    dsimp only [paretoAntichainReduce]
    rw [paretoInsert_upward_iff, ih]
    constructor
    · intro h
      rcases h with hxz | ⟨u, huXs, huz⟩
      · exact ⟨x, List.Mem.head xs, hxz⟩
      · exact ⟨u, List.Mem.tail x huXs, huz⟩
    · intro ⟨u, huIn, huz⟩
      cases huIn with
      | head => exact Or.inl huz
      | tail _ huXs => exact Or.inr ⟨u, huXs, huz⟩

private theorem paretoAntichainReduce_subset {m : Nat} :
    ∀ (U : List (LexParetoCost m)) (u : LexParetoCost m), u ∈ paretoAntichainReduce U → u ∈ U
  | [], _, h => h
  | x :: xs, u, h => by
    dsimp only [paretoAntichainReduce, paretoInsert] at h
    cases hAny : (paretoAntichainReduce xs).any (fun y => lexParetoLeB y x) with
    | true =>
      rw [hAny] at h
      simp only [↓reduceIte] at h
      exact List.Mem.tail x (paretoAntichainReduce_subset xs u h)
    | false =>
      rw [hAny] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | head => exact List.Mem.head xs
      | tail _ hFilt =>
        exact List.Mem.tail x (paretoAntichainReduce_subset xs u (List.mem_filter.mp hFilt).1)

private theorem lexParetoAdd_mono_both {m : Nat} {a1 a2 b1 b2 : LexParetoCost m}
    (ha : lexParetoLe a1 a2) (hb : lexParetoLe b1 b2) :
    lexParetoLe (lexParetoAdd a1 b1) (lexParetoAdd a2 b2) := by
  have h1 := lex_pareto_quantale_strict_partial_order.2.2.2.1 a1 a2 b1 ha
  have h2 := lex_pareto_quantale_strict_partial_order.2.2.2.1 b1 b2 a2 hb
  have hComm1 := (lex_pareto_quantale_strict_partial_order.1 a2 b1 b1).2.1
  have hComm2 := (lex_pareto_quantale_strict_partial_order.1 a2 b2 b2).2.1
  rw [hComm1] at h1
  rw [← hComm2] at h2
  exact lexParetoLe_trans h1 h2

private theorem paretoUnion_upward_iff {m : Nat} (A B : List (LexParetoCost m)) (x : LexParetoCost m) :
    inUpwardClosure (paretoUnion A B) x ↔ inUpwardClosure A x ∨ inUpwardClosure B x := by
  unfold paretoUnion
  rw [paretoAntichainReduce_upward_iff]
  constructor
  · intro ⟨u, huAB, hux⟩
    rcases List.mem_append.mp huAB with huA | huB
    · exact Or.inl ⟨u, huA, hux⟩
    · exact Or.inr ⟨u, huB, hux⟩
  · intro h
    rcases h with ⟨u, huA, hux⟩ | ⟨u, huB, hux⟩
    · exact ⟨u, List.mem_append_left B huA, hux⟩
    · exact ⟨u, List.mem_append_right A huB, hux⟩

private theorem paretoMinkowskiAdd_upward_iff {m : Nat} (A B : List (LexParetoCost m)) (x : LexParetoCost m) :
    inUpwardClosure (paretoMinkowskiAdd A B) x ↔
      ∃ a b, a ∈ A ∧ b ∈ B ∧ lexParetoLe (lexParetoAdd a b) x := by
  unfold paretoMinkowskiAdd
  rw [paretoAntichainReduce_upward_iff]
  constructor
  · intro ⟨u, huIn, hux⟩
    rcases List.mem_flatMap.mp huIn with ⟨a, haA, huMap⟩
    rcases List.mem_map.mp huMap with ⟨b, hbB, rfl⟩
    exact ⟨a, b, haA, hbB, hux⟩
  · intro ⟨a, b, haA, hbB, habx⟩
    refine ⟨lexParetoAdd a b, ?_, habx⟩
    exact List.mem_flatMap.mpr ⟨a, haA, List.mem_map.mpr ⟨b, hbB, rfl⟩⟩

private theorem paretoMinkowskiAdd_upward_lift {m : Nat} (A B : List (LexParetoCost m)) (x : LexParetoCost m) :
    inUpwardClosure (paretoMinkowskiAdd A B) x ↔
      ∃ a b, inUpwardClosure A a ∧ inUpwardClosure B b ∧ lexParetoLe (lexParetoAdd a b) x := by
  rw [paretoMinkowskiAdd_upward_iff]
  constructor
  · intro ⟨a, b, haA, hbB, habx⟩
    exact ⟨a, b, ⟨a, haA, lexParetoLe_refl a⟩, ⟨b, hbB, lexParetoLe_refl b⟩, habx⟩
  · intro ⟨a, b, ⟨ua, huaA, huaLe⟩, ⟨ub, hubB, hubLe⟩, habx⟩
    exact ⟨ua, ub, huaA, hubB, lexParetoLe_trans (lexParetoAdd_mono_both huaLe hubLe) habx⟩

/-- Constructive Pareto-Antichain Quantale `𝒫_↑(Q_viable)` Soundness Theorem:
1. Minimal antichain reduction: `paretoAntichainReduce U` is always a pairwise-incomparable minimal `IsParetoAntichain` generating the exact same upward closure (`inUpwardClosure (paretoAntichainReduce U) x ↔ inUpwardClosure U x`).
2. Commutative monoid on upward closures: `paretoMinkowskiAdd` is associative and commutative with left/right unit `paretoOne m = [lexParetoZero m]` and empty-set absorption `[]`.
3. Exact quantale distributivity over `paretoUnion` (both left and right):
   `inUpwardClosure (paretoMinkowskiAdd (paretoUnion A B) C) x ↔ inUpwardClosure (paretoUnion (paretoMinkowskiAdd A C) (paretoMinkowskiAdd B C)) x`
   and `inUpwardClosure (paretoMinkowskiAdd C (paretoUnion A B)) x ↔ inUpwardClosure (paretoUnion (paretoMinkowskiAdd C A) (paretoMinkowskiAdd C B)) x`.
4. Explicit 2-element incomparable antichain witness `{(0, (1, 10)), (0, (10, 1))}`: stays exact size `2` under `paretoAntichainReduce`, satisfies `IsParetoAntichain`, and excludes the unrealizable utopia `(0, (1, 1))` (whereas pointwise `lexParetoInf` collapses the pair to `(0, (1, 1))`). -/
theorem pareto_antichain_quantale_soundness :
    (∀ {m : Nat} (U : List (LexParetoCost m)),
      IsParetoAntichain (paretoAntichainReduce U) ∧
      (∀ x : LexParetoCost m, inUpwardClosure (paretoAntichainReduce U) x ↔ inUpwardClosure U x)) ∧
    (∀ {m : Nat} (A B C : List (LexParetoCost m)) (x : LexParetoCost m),
      (inUpwardClosure (paretoMinkowskiAdd (paretoMinkowskiAdd A B) C) x ↔
        inUpwardClosure (paretoMinkowskiAdd A (paretoMinkowskiAdd B C)) x) ∧
      (inUpwardClosure (paretoMinkowskiAdd A B) x ↔
        inUpwardClosure (paretoMinkowskiAdd B A) x) ∧
      (inUpwardClosure (paretoMinkowskiAdd (paretoOne m) A) x ↔ inUpwardClosure A x) ∧
      (inUpwardClosure (paretoMinkowskiAdd A (paretoOne m)) x ↔ inUpwardClosure A x) ∧
      (inUpwardClosure (paretoMinkowskiAdd [] A) x ↔ False) ∧
      (inUpwardClosure (paretoMinkowskiAdd A []) x ↔ False)) ∧
    (∀ {m : Nat} (A B C : List (LexParetoCost m)) (x : LexParetoCost m),
      (inUpwardClosure (paretoMinkowskiAdd (paretoUnion A B) C) x ↔
        inUpwardClosure (paretoUnion (paretoMinkowskiAdd A C) (paretoMinkowskiAdd B C)) x) ∧
      (inUpwardClosure (paretoMinkowskiAdd C (paretoUnion A B)) x ↔
        inUpwardClosure (paretoUnion (paretoMinkowskiAdd C A) (paretoMinkowskiAdd C B)) x)) ∧
    (let p1 : LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Cost.finite 1 else Cost.finite 10)
     let p2 : LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Cost.finite 10 else Cost.finite 1)
     let utopia : LexParetoCost 2 := .finite 0 (fun _ => Cost.finite 1)
     let reduced := paretoAntichainReduce [p1, p2]
     reduced.length = 2 ∧
     IsParetoAntichain reduced ∧
     ¬ inUpwardClosure [p1, p2] utopia ∧
     ¬ inUpwardClosure reduced utopia ∧
     lexParetoInf p1 p2 = utopia) := by
  refine ⟨fun U => ⟨paretoAntichainReduce_antichain U, paretoAntichainReduce_upward_iff U⟩, ?_, ?_, ?_⟩
  · intro m A B C x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [paretoMinkowskiAdd_upward_iff, paretoMinkowskiAdd_upward_iff]
      constructor
      · intro ⟨u, c, huAB, hcC, hucx⟩
        rcases (paretoMinkowskiAdd_upward_iff A B u).mp ⟨u, huAB, lexParetoLe_refl u⟩ with ⟨a, b, haA, hbB, habu⟩
        have habcx : lexParetoLe (lexParetoAdd a (lexParetoAdd b c)) x := by
          rw [← (lex_pareto_quantale_strict_partial_order.1 a b c).1]
          exact lexParetoLe_trans (lexParetoAdd_mono_both habu (lexParetoLe_refl c)) hucx
        rcases (paretoMinkowskiAdd_upward_iff B C (lexParetoAdd b c)).mpr ⟨b, c, hbB, hcC, lexParetoLe_refl _⟩ with ⟨w, hwBC, hwb⟩
        exact ⟨a, w, haA, hwBC, lexParetoLe_trans (lexParetoAdd_mono_both (lexParetoLe_refl a) hwb) habcx⟩
      · intro ⟨a, w, haA, hwBC, hawx⟩
        rcases (paretoMinkowskiAdd_upward_iff B C w).mp ⟨w, hwBC, lexParetoLe_refl w⟩ with ⟨b, c, hbB, hcC, hbcw⟩
        have habcx : lexParetoLe (lexParetoAdd (lexParetoAdd a b) c) x := by
          rw [(lex_pareto_quantale_strict_partial_order.1 a b c).1]
          exact lexParetoLe_trans (lexParetoAdd_mono_both (lexParetoLe_refl a) hbcw) hawx
        rcases (paretoMinkowskiAdd_upward_iff A B (lexParetoAdd a b)).mpr ⟨a, b, haA, hbB, lexParetoLe_refl _⟩ with ⟨u, huAB, hua⟩
        exact ⟨u, c, huAB, hcC, lexParetoLe_trans (lexParetoAdd_mono_both hua (lexParetoLe_refl c)) habcx⟩
    · rw [paretoMinkowskiAdd_upward_iff, paretoMinkowskiAdd_upward_iff]
      constructor
      · intro ⟨a, b, haA, hbB, habx⟩
        exact ⟨b, a, hbB, haA, (lex_pareto_quantale_strict_partial_order.1 a b a).2.1 ▸ habx⟩
      · intro ⟨b, a, hbB, haA, hbax⟩
        exact ⟨a, b, haA, hbB, (lex_pareto_quantale_strict_partial_order.1 b a b).2.1 ▸ hbax⟩
    · rw [paretoMinkowskiAdd_upward_iff]
      constructor
      · intro ⟨a, b, ha1, hbA, habx⟩
        cases ha1 with
        | head =>
          rw [(lex_pareto_quantale_strict_partial_order.1 b b b).2.2.1] at habx
          exact ⟨b, hbA, habx⟩
        | tail _ hNil => cases hNil
      · intro ⟨b, hbA, hbx⟩
        refine ⟨lexParetoZero m, b, List.Mem.head [], hbA, ?_⟩
        rw [(lex_pareto_quantale_strict_partial_order.1 b b b).2.2.1]
        exact hbx
    · rw [paretoMinkowskiAdd_upward_iff]
      constructor
      · intro ⟨a, b, haA, hb1, habx⟩
        cases hb1 with
        | head =>
          rw [(lex_pareto_quantale_strict_partial_order.1 a a a).2.2.2.1] at habx
          exact ⟨a, haA, habx⟩
        | tail _ hNil => cases hNil
      · intro ⟨a, haA, hax⟩
        refine ⟨a, lexParetoZero m, haA, List.Mem.head [], ?_⟩
        rw [(lex_pareto_quantale_strict_partial_order.1 a a a).2.2.2.1]
        exact hax
    · rw [paretoMinkowskiAdd_upward_iff]
      exact ⟨fun ⟨_, _, ha, _, _⟩ => (by cases ha), fun h => False.elim h⟩
    · rw [paretoMinkowskiAdd_upward_iff]
      exact ⟨fun ⟨_, _, _, hb, _⟩ => (by cases hb), fun h => False.elim h⟩
  · intro m A B C x
    have hLeftDist : ∀ (X Y Z : List (LexParetoCost m)),
        inUpwardClosure (paretoMinkowskiAdd (paretoUnion X Y) Z) x ↔
          inUpwardClosure (paretoUnion (paretoMinkowskiAdd X Z) (paretoMinkowskiAdd Y Z)) x := by
      intro X Y Z
      rw [paretoMinkowskiAdd_upward_iff, paretoUnion_upward_iff,
          paretoMinkowskiAdd_upward_iff, paretoMinkowskiAdd_upward_iff]
      constructor
      · intro ⟨u, z, huU, hzZ, huzx⟩
        have huApp := paretoAntichainReduce_subset (X ++ Y) u huU
        rcases List.mem_append.mp huApp with huX | huY
        · exact Or.inl ⟨u, z, huX, hzZ, huzx⟩
        · exact Or.inr ⟨u, z, huY, hzZ, huzx⟩
      · intro h
        rcases h with ⟨u, z, huX, hzZ, huzx⟩ | ⟨u, z, huY, hzZ, huzx⟩
        · rcases (paretoUnion_upward_iff X Y u).mpr (Or.inl ⟨u, huX, lexParetoLe_refl u⟩) with ⟨v, hvU, hvu⟩
          exact ⟨v, z, hvU, hzZ, lexParetoLe_trans (lexParetoAdd_mono_both hvu (lexParetoLe_refl z)) huzx⟩
        · rcases (paretoUnion_upward_iff X Y u).mpr (Or.inr ⟨u, huY, lexParetoLe_refl u⟩) with ⟨v, hvU, hvu⟩
          exact ⟨v, z, hvU, hzZ, lexParetoLe_trans (lexParetoAdd_mono_both hvu (lexParetoLe_refl z)) huzx⟩
    refine ⟨hLeftDist A B C, ?_⟩
    have hComm : ∀ (X Y : List (LexParetoCost m)),
        inUpwardClosure (paretoMinkowskiAdd X Y) x ↔ inUpwardClosure (paretoMinkowskiAdd Y X) x := by
      intro X Y
      rw [paretoMinkowskiAdd_upward_iff, paretoMinkowskiAdd_upward_iff]
      constructor
      · intro ⟨a, b, ha, hb, hle⟩
        exact ⟨b, a, hb, ha, (lex_pareto_quantale_strict_partial_order.1 a b a).2.1 ▸ hle⟩
      · intro ⟨b, a, hb, ha, hle⟩
        exact ⟨a, b, ha, hb, (lex_pareto_quantale_strict_partial_order.1 b a b).2.1 ▸ hle⟩
    rw [hComm C (paretoUnion A B), hLeftDist A B C, paretoUnion_upward_iff, paretoUnion_upward_iff,
        hComm A C, hComm B C]
  · dsimp only
    let p1 : LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Cost.finite 1 else Cost.finite 10)
    let p2 : LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Cost.finite 10 else Cost.finite 1)
    let utopia : LexParetoCost 2 := .finite 0 (fun _ => Cost.finite 1)
    have hNotIn : ¬ inUpwardClosure [p1, p2] utopia := by
      intro ⟨u, huIn, huLe⟩
      cases huIn with
      | head =>
        rcases huLe with hLt | ⟨_, hObj⟩
        · exact Nat.lt_irrefl 0 hLt
        · exact (by decide : ¬ (10 ≤ 1)) (hObj ⟨1, by decide⟩)
      | tail _ hTail =>
        cases hTail with
        | head =>
          rcases huLe with hLt | ⟨_, hObj⟩
          · exact Nat.lt_irrefl 0 hLt
          · exact (by decide : ¬ (10 ≤ 1)) (hObj ⟨0, by decide⟩)
        | tail _ hNil => cases hNil
    have hInfEq : lexParetoInf p1 p2 = utopia := by
      dsimp only [lexParetoInf, p1, p2, utopia]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      congr 1
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    exact ⟨rfl, paretoAntichainReduce_antichain [p1, p2], hNotIn,
      fun h => hNotIn ((paretoAntichainReduce_upward_iff [p1, p2] utopia).mp h), hInfEq⟩

/-!
## 4. Constructive `Win(G_viable)` Greatest Fixed Point Soundness Over Finite `Fin n`
-/

/-- Computable monotone viability operator `viabilityStep X s`: `s` stays viable iff `G_viable s = true`
    and there exists an action `a : Fin k` with AT LEAST ONE `≤ r`-plausible continuation
    (`∃ s', τ s a s' ≤ r`) and whose every `r`-plausible successor (`τ s a s' ≤ r`) lies in `X`. -/
def viabilityStep {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat)
    (X : Fin n → Bool) (s : Fin n) : Bool :=
  G_viable s &&
    (List.finRange k).any (fun a =>
      (List.finRange n).any (fun s' => costLeNat (τ s a s') r) &&
      (List.finRange n).all (fun s' =>
        !costLeNat (τ s a s') r || X s'))

/-- Propositional specification of the monotone viability operator for arbitrary `X : Fin n → Prop`
    (requiring a non-empty `≤ r`-plausible continuation witness so blocked actions never vacuously keep doomed states viable). -/
def viabilityStepProp {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat)
    (X : Fin n → Prop) (s : Fin n) : Prop :=
  G_viable s = true ∧
    ∃ a : Fin k,
      (∃ s' : Fin n, Cost.le (τ s a s') (Cost.finite r)) ∧
      (∀ s' : Fin n, Cost.le (τ s a s') (Cost.finite r) → X s')

/-- `j`-step coinductive iteration of `viabilityStep` starting from `allTrue := fun _ => true`. -/
def viabilityIter {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat) :
    Nat → Fin n → Bool
  | 0 => fun _ => true
  | j + 1 => viabilityStep τ G_viable r (viabilityIter τ G_viable r j)

/-- Exact finite-state viability kernel `Win(G_viable)` computed in `n` iterations from `allTrue`. -/
def winViable {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat) :
    Fin n → Bool :=
  viabilityIter τ G_viable r n

private theorem viabilityStep_iff_prop {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat)
    (X : Fin n → Bool) (s : Fin n) :
    viabilityStep τ G_viable r X s = true ↔
      viabilityStepProp τ G_viable r (fun u => X u = true) s := by
  unfold viabilityStep viabilityStepProp
  rw [Bool.and_eq_true_iff, List.any_eq_true]
  constructor
  · intro ⟨hG, a, _, hPair⟩
    rcases Bool.and_eq_true_iff.mp hPair with ⟨hAny, hAll⟩
    rcases List.any_eq_true.mp hAny with ⟨s0, _, hC0⟩
    refine ⟨hG, a, ⟨s0, (costLeNat_iff _ r).mp hC0⟩, ?_⟩
    intro s' hLe
    have hS := List.all_eq_true.mp hAll s' (List.mem_finRange s')
    have hC : costLeNat (τ s a s') r = true := (costLeNat_iff _ r).mpr hLe
    rw [hC] at hS
    exact hS
  · intro ⟨hG, a, ⟨s0, hEx⟩, hSafe⟩
    refine ⟨hG, a, List.mem_finRange a, Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩⟩
    · exact List.any_eq_true.mpr ⟨s0, List.mem_finRange s0, (costLeNat_iff _ r).mpr hEx⟩
    · intro s' _
      cases hC : costLeNat (τ s a s') r with
      | false => rfl
      | true =>
        have hX := hSafe s' ((costLeNat_iff _ r).mp hC)
        rw [hX]
        rfl

private theorem viabilityStep_mono {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat)
    {X Y : Fin n → Bool} (hXY : ∀ s : Fin n, X s = true → Y s = true) :
    ∀ s : Fin n, viabilityStep τ G_viable r X s = true → viabilityStep τ G_viable r Y s = true := by
  intro s hX
  rcases (viabilityStep_iff_prop τ G_viable r X s).mp hX with ⟨hG, a, hEx, hSafe⟩
  exact (viabilityStep_iff_prop τ G_viable r Y s).mpr ⟨hG, a, hEx, fun s' hLe => hXY s' (hSafe s' hLe)⟩

private theorem viabilityIter_antitone {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat) :
    ∀ (j : Nat) (s : Fin n),
      viabilityIter τ G_viable r (j + 1) s = true → viabilityIter τ G_viable r j s = true
  | 0, _, _ => rfl
  | j + 1, s, h =>
    viabilityStep_mono τ G_viable r (viabilityIter_antitone τ G_viable r j) s h

private theorem viabilityIter_stable_after_fix {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat)
    (j : Nat) (hFix : ∀ s, viabilityIter τ G_viable r (j + 1) s = viabilityIter τ G_viable r j s) :
    ∀ d : Nat, ∀ s : Fin n, viabilityIter τ G_viable r (j + d) s = viabilityIter τ G_viable r j s := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ m ih =>
    intro s
    have hFun : viabilityIter τ G_viable r (j + m) = viabilityIter τ G_viable r j := funext ih
    show viabilityStep τ G_viable r (viabilityIter τ G_viable r (j + m)) s = viabilityIter τ G_viable r j s
    rw [hFun]
    exact hFix s

private theorem viability_count_le {α : Type} (l : List α) (p q : α → Bool)
    (hSub : ∀ x, x ∈ l → q x = true → p x = true) :
    (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hTail := ih (fun y hy => hSub y (List.Mem.tail x hy))
    rw [List.filter_cons, List.filter_cons]
    cases hqx : q x with
    | false =>
      cases hpx : p x with
      | false => exact hTail
      | true => exact Nat.le_succ_of_le hTail
    | true =>
      have hpx : p x = true := hSub x (List.Mem.head xs) hqx
      rw [hpx]
      exact Nat.succ_le_succ hTail

private theorem viability_count_lt {α : Type} (l : List α) (p q : α → Bool)
    (hSub : ∀ x, x ∈ l → q x = true → p x = true)
    (t : α) (htIn : t ∈ l) (hpt : p t = true) (hqt : q t = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => cases htIn
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases htIn with
    | head =>
      rw [hpt, hqt]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact Nat.lt_succ_of_le (viability_count_le xs p q (fun y hy => hSub y (List.Mem.tail t hy)))
    | tail _ hInXs =>
      have hTail := ih (fun y hy => hSub y (List.Mem.tail x hy)) hInXs
      cases hqx : q x with
      | false =>
        cases hpx : p x with
        | false => exact hTail
        | true => exact Nat.lt_succ_of_lt hTail
      | true =>
        have hpx : p x = true := hSub x (List.Mem.head xs) hqx
        rw [hpx]
        exact Nat.succ_lt_succ hTail

private theorem viability_step_or_fix {n k : Nat}
    (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat) (j : Nat) :
    (∀ s : Fin n, viabilityIter τ G_viable r (j + 1) s = viabilityIter τ G_viable r j s) ∨
    (∃ s : Fin n, viabilityIter τ G_viable r j s = true ∧ viabilityIter τ G_viable r (j + 1) s = false) := by
  cases hFind : (List.finRange n).find? (fun s =>
      viabilityIter τ G_viable r j s && !(viabilityIter τ G_viable r (j + 1) s)) with
  | some s =>
    right
    have hP := List.find?_some hFind
    rcases Bool.and_eq_true_iff.mp hP with ⟨h1, h2⟩
    refine ⟨s, h1, ?_⟩
    cases hNext : viabilityIter τ G_viable r (j + 1) s with
    | false => rfl
    | true =>
      rw [hNext] at h2
      cases h2
  | none =>
    left
    intro s
    have hF := List.find?_eq_none.mp hFind s (List.mem_finRange s)
    cases hPrev : viabilityIter τ G_viable r j s with
    | false =>
      cases hNext : viabilityIter τ G_viable r (j + 1) s with
      | false => rfl
      | true =>
        have hBad := viabilityIter_antitone τ G_viable r j s hNext
        rw [hPrev] at hBad
        cases hBad
    | true =>
      cases hNext : viabilityIter τ G_viable r (j + 1) s with
      | true => rfl
      | false =>
        rw [hPrev, hNext] at hF
        exact False.elim (hF rfl)

/-- Doomed-state blocked-action witness transition table (`τ 0 0 1 = 0`, `τ 0 1 _ = ∞`, all other transitions `∞`). -/
def doomedBlockedTau (s : Fin 2) (a : Fin 2) (s' : Fin 2) : Cost :=
  match s.val, a.val, s'.val with
  | 0, 0, 1 => Cost.finite 0
  | _, _, _ => Cost.inf

/-- Doomed-state blocked-action witness viability predicate (`G_viable 0 = true`, `G_viable 1 = false`). -/
def doomedBlockedGoal (s : Fin 2) : Bool :=
  s.val == 0

/-- Constructive `Win(G_viable)` Greatest Fixed Point Soundness Theorem over Finite `Fin n`:
1. Exact fixed point: `viabilityStep τ G_viable r (winViable τ G_viable r) = winViable τ G_viable r`, so `s ∈ Win(G_viable)` iff `G_viable s = true` and some action `a` has a non-empty `≤ r`-plausible continuation whose every `r`-plausible successor stays inside `Win(G_viable)`.
2. Greatest fixed point (coinduction over arbitrary `X : Fin n → Prop`): every post-fixed point `X` (`∀ s, X s → viabilityStepProp ... X s`) is contained in `winViable` (`∀ s, X s → winViable ... s = true`).
3. Boolean post-fixed point corollary: for every `X : Fin n → Bool`, `(∀ s, X s = true → viabilityStep ... X s = true) → ∀ s, X s = true → winViable ... s = true`.
4. Doomed-state blocked-action non-vacuity witness: on `doomedBlockedTau` (`τ 0 0 1 = 0`, `τ 0 1 _ = ∞`, `G_viable 0 = true`, `G_viable 1 = false`), blocked action `1` cannot vacuously sustain state `0`, so `winViable doomedBlockedTau doomedBlockedGoal 0 ⟨0, _⟩ = false`. -/
theorem viability_gfp_soundness :
    (∀ {n k : Nat} (τ : Fin n → Fin k → Fin n → Cost) (G_viable : Fin n → Bool) (r : Nat),
      viabilityStep τ G_viable r (winViable τ G_viable r) = winViable τ G_viable r ∧
      (∀ s : Fin n,
        winViable τ G_viable r s = true ↔
          viabilityStepProp τ G_viable r (fun u => winViable τ G_viable r u = true) s) ∧
      (∀ X : Fin n → Prop,
        (∀ s : Fin n, X s → viabilityStepProp τ G_viable r X s) →
        ∀ s : Fin n, X s → winViable τ G_viable r s = true) ∧
      (∀ X : Fin n → Bool,
        (∀ s : Fin n, X s = true → viabilityStep τ G_viable r X s = true) →
        ∀ s : Fin n, X s = true → winViable τ G_viable r s = true)) ∧
    (doomedBlockedTau ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = Cost.finite 0 ∧
     (∀ s' : Fin 2, doomedBlockedTau ⟨0, by decide⟩ ⟨1, by decide⟩ s' = Cost.inf) ∧
     doomedBlockedGoal ⟨0, by decide⟩ = true ∧
     doomedBlockedGoal ⟨1, by decide⟩ = false ∧
     winViable doomedBlockedTau doomedBlockedGoal 0 ⟨0, by decide⟩ = false) := by
  constructor
  · intro n k τ G_viable r
    have hCount0 : ((List.finRange n).filter (viabilityIter τ G_viable r 0)).length = n := by
      have hAllTrue : ∀ l : List (Fin n), (l.filter (fun _ => true)).length = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          show (x :: xs.filter (fun _ => true)).length = xs.length + 1
          exact congrArg Nat.succ ih
      dsimp only [viabilityIter]
      rw [hAllTrue (List.finRange n), List.length_finRange]
    have hChain : ∀ j : Nat,
        (∀ s : Fin n, viabilityIter τ G_viable r (j + 1) s = viabilityIter τ G_viable r j s) ∨
        ((List.finRange n).filter (viabilityIter τ G_viable r (j + 1))).length + (j + 1) ≤ n := by
      intro j
      induction j with
      | zero =>
        rcases viability_step_or_fix τ G_viable r 0 with hFix | ⟨s, h1, h2⟩
        · exact Or.inl hFix
        · right
          have hLt := viability_count_lt (List.finRange n)
            (viabilityIter τ G_viable r 0) (viabilityIter τ G_viable r 1)
            (fun x _ => viabilityIter_antitone τ G_viable r 0 x) s (List.mem_finRange s) h1 h2
          rw [hCount0] at hLt
          exact hLt
      | succ m ih =>
        rcases ih with hFixM | hDropM
        · left
          intro s
          have h1 := viabilityIter_stable_after_fix τ G_viable r m hFixM 2 s
          have h2 := viabilityIter_stable_after_fix τ G_viable r m hFixM 1 s
          exact h1.trans h2.symm
        · rcases viability_step_or_fix τ G_viable r (m + 1) with hFix | ⟨s, h1, h2⟩
          · exact Or.inl hFix
          · right
            have hLt := viability_count_lt (List.finRange n)
              (viabilityIter τ G_viable r (m + 1)) (viabilityIter τ G_viable r (m + 2))
              (fun x _ => viabilityIter_antitone τ G_viable r (m + 1) x) s (List.mem_finRange s) h1 h2
            show ((List.finRange n).filter (viabilityIter τ G_viable r (m + 2))).length + (m + 2) ≤ n
            omega
    have hFixN : ∀ s : Fin n, viabilityIter τ G_viable r (n + 1) s = viabilityIter τ G_viable r n s := by
      rcases hChain n with hFix | hImpossible
      · exact hFix
      · omega
    have hFixEq : viabilityStep τ G_viable r (winViable τ G_viable r) = winViable τ G_viable r :=
      funext hFixN
    have hGfpProp : ∀ X : Fin n → Prop,
        (∀ s : Fin n, X s → viabilityStepProp τ G_viable r X s) →
        ∀ (j : Nat) (s : Fin n), X s → viabilityIter τ G_viable r j s = true := by
      intro X hPost j
      induction j with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro s hXs
        rcases hPost s hXs with ⟨hG, a, hEx, hSafe⟩
        exact (viabilityStep_iff_prop τ G_viable r (viabilityIter τ G_viable r m) s).mpr
          ⟨hG, a, hEx, fun s' hLe => ih s' (hSafe s' hLe)⟩
    refine ⟨hFixEq, ?_, fun X hPost s hXs => hGfpProp X hPost n s hXs, ?_⟩
    · intro s
      rw [← viabilityStep_iff_prop τ G_viable r (winViable τ G_viable r) s, hFixEq]
    · intro X hPost s hXs
      exact hGfpProp (fun u => X u = true)
        (fun u hXu => (viabilityStep_iff_prop τ G_viable r X u).mp (hPost u hXu)) n s hXs
  · refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    intro s'
    match s' with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-!
## 5. Bitmask Pareto Frontier Dominance, Specialist Survival, and Arbitrary-Decoy Separation
-/

/-- Strict capability dominance over `m` binary tasks: `p` solves every task solved by `q` and strictly solves at least one extra task. -/
def profileDominates {m : Nat} (p q : Fin m → Bool) : Prop :=
  (∀ t : Fin m, q t = true → p t = true) ∧
  (∃ t : Fin m, p t = true ∧ q t = false)

/-- Computable Boolean check for strict capability dominance. -/
def profileDominatesB {m : Nat} (p q : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun t => !q t || p t) &&
  (List.finRange m).any (fun t => p t && !q t)

/-- Number of tasks solved by capability profile `p : Fin m → Bool` (popcount). -/
def profilePopcount {m : Nat} (p : Fin m → Bool) : Nat :=
  ((List.finRange m).filter p).length

/-- Computable Pareto frontier retaining every candidate not strictly dominated by any candidate in `cands`. -/
def paretoFrontier {m : Nat} (cands : List (Fin m → Bool)) : List (Fin m → Bool) :=
  cands.filter (fun q => !(cands.any (fun p => profileDominatesB p q)))

private theorem profileDominatesB_iff {m : Nat} (p q : Fin m → Bool) :
    profileDominatesB p q = true ↔ profileDominates p q := by
  unfold profileDominatesB profileDominates
  rw [Bool.and_eq_true_iff, List.all_eq_true, List.any_eq_true]
  constructor
  · intro ⟨hAll, t, _, hAny⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      have hU := hAll u (List.mem_finRange u)
      rw [hu] at hU
      cases hp : p u with
      | true => rfl
      | false =>
        rw [hp] at hU
        cases hU
    · rcases Bool.and_eq_true_iff.mp hAny with ⟨hpt, hqt⟩
      refine ⟨t, hpt, ?_⟩
      cases hq : q t with
      | false => rfl
      | true =>
        rw [hq] at hqt
        cases hqt
  · intro ⟨hSub, t, hpt, hqt⟩
    refine ⟨?_, t, List.mem_finRange t, ?_⟩
    · intro u _
      cases hq : q u with
      | false => rfl
      | true =>
        rw [hSub u hq]
        rfl
    · rw [hpt, hqt]
      rfl

private theorem filter_length_lt_of_dom {α : Type} (l : List α) (p q : α → Bool)
    (hSub : ∀ x, x ∈ l → q x = true → p x = true)
    (t : α) (htIn : t ∈ l) (hpt : p t = true) (hqt : q t = false) :
    (l.filter q).length < (l.filter p).length := by
  have hLe : ∀ u : List α, (∀ x, x ∈ u → q x = true → p x = true) →
      (u.filter q).length ≤ (u.filter p).length := by
    intro u
    induction u with
    | nil => intro _; exact Nat.le_refl 0
    | cons x xs ih =>
      intro hS
      have hTail := ih (fun y hy => hS y (List.Mem.tail x hy))
      rw [List.filter_cons, List.filter_cons]
      cases hqx : q x with
      | false =>
        cases hpx : p x with
        | false => exact hTail
        | true => exact Nat.le_succ_of_le hTail
      | true =>
        have hpx : p x = true := hS x (List.Mem.head xs) hqx
        rw [hpx]
        exact Nat.succ_le_succ hTail
  induction l with
  | nil => cases htIn
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases htIn with
    | head =>
      rw [hpt, hqt]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact Nat.lt_succ_of_le (hLe xs (fun y hy => hSub y (List.Mem.tail t hy)))
    | tail _ hInXs =>
      have hTail := ih (fun y hy => hSub y (List.Mem.tail x hy)) hInXs
      cases hqx : q x with
      | false =>
        cases hpx : p x with
        | false => exact hTail
        | true => exact Nat.lt_succ_of_lt hTail
      | true =>
        have hpx : p x = true := hSub x (List.Mem.head xs) hqx
        rw [hpx]
        exact Nat.succ_lt_succ hTail

private theorem profileDominates_popcount_lt {m : Nat} {p q : Fin m → Bool}
    (h : profileDominates p q) :
    profilePopcount q < profilePopcount p := by
  rcases h with ⟨hSub, t, hpt, hqt⟩
  exact filter_length_lt_of_dom (List.finRange m) p q (fun x _ => hSub x) t (List.mem_finRange t) hpt hqt

private theorem popcount_le_m {m : Nat} (p : Fin m → Bool) : profilePopcount p ≤ m := by
  unfold profilePopcount
  have h := List.length_filter_le p (List.finRange m)
  rw [List.length_finRange] at h
  exact h

private theorem find_undominated_in_pool {m : Nat} (cands : List (Fin m → Bool)) :
    ∀ (fuel : Nat) (x : Fin m → Bool),
      x ∈ cands → m - profilePopcount x ≤ fuel →
      ∃ y, y ∈ paretoFrontier cands := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx hFuel
    have hMax : m ≤ profilePopcount x := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    cases hAny : cands.any (fun p => profileDominatesB p x) with
    | false =>
      refine ⟨x, ?_⟩
      unfold paretoFrontier
      exact List.mem_filter.mpr ⟨hx, by rw [hAny]; rfl⟩
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨p, _, hpDom⟩
      have hLt := profileDominates_popcount_lt ((profileDominatesB_iff p x).mp hpDom)
      have hPLe := popcount_le_m p
      exact False.elim (Nat.not_lt_of_ge hPLe (Nat.lt_of_le_of_lt hMax hLt))
  | succ k ih =>
    intro x hx hFuel
    cases hAny : cands.any (fun p => profileDominatesB p x) with
    | false =>
      refine ⟨x, ?_⟩
      unfold paretoFrontier
      exact List.mem_filter.mpr ⟨hx, by rw [hAny]; rfl⟩
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨p, hpIn, hpDom⟩
      have hLt := profileDominates_popcount_lt ((profileDominatesB_iff p x).mp hpDom)
      have hFuel' : m - profilePopcount p ≤ k := by omega
      exact ih p hpIn hFuel'

/-- Decoy profile on `Fin 3` solving the two shared decoy tasks `{0, 1}` (scalar score `2`). -/
def decoyProfile3 (t : Fin 3) : Bool :=
  decide (t.val < 2)

/-- Specialist profile on `Fin 3` uniquely solving rare task `2` (scalar score `1 < 2`). -/
def specialistProfile3 (t : Fin 3) : Bool :=
  t.val == 2

/-- Candidate pool containing `1` unique-task specialist and `D + 1` higher-scalar-score decoys. -/
def decoyPool (D : Nat) : List (Fin 3 → Bool) :=
  specialistProfile3 :: List.replicate (D + 1) decoyProfile3

private theorem mem_replicate_eq {α : Type} {n : Nat} {a x : α} (h : x ∈ List.replicate n a) :
    x = a := by
  induction n with
  | zero => cases h
  | succ k ih =>
    cases h with
    | head => rfl
    | tail _ hIn => exact ih hIn

/-- Bitmask Pareto Frontier Dominance, Non-Emptiness, Specialist Survival, and Arbitrary-Decoy Separation Theorem:
1. `profileDominates` is a strict partial order (irreflexive and transitive).
2. For every non-empty finite candidate list `cands`, `paretoFrontier cands` is constructively non-empty.
3. Unconditional specialist preservation: any candidate `p ∈ cands` uniquely solving some task `t : Fin m` is NEVER dominated and always survives in `paretoFrontier cands`.
4. For EVERY decoy count `D : Nat`, `decoyPool D` gives width-1 scalar greedy a strictly higher-score decoy (`2 > 1`) while `paretoFrontier (decoyPool D)` unconditionally retains `specialistProfile3`. -/
theorem bitmask_pareto_frontier_dominance :
    (∀ {m : Nat} (p : Fin m → Bool), ¬ profileDominates p p) ∧
    (∀ {m : Nat} (p q r : Fin m → Bool),
      profileDominates p q → profileDominates q r → profileDominates p r) ∧
    (∀ {m : Nat} (cands : List (Fin m → Bool)), cands ≠ [] → paretoFrontier cands ≠ []) ∧
    (∀ {m : Nat} (cands : List (Fin m → Bool)) (p : Fin m → Bool) (t : Fin m),
      p ∈ cands → p t = true → (∀ q, q ∈ cands → q t = true → q = p) →
      p ∈ paretoFrontier cands) ∧
    (∀ D : Nat,
      profilePopcount specialistProfile3 = 1 ∧
      profilePopcount decoyProfile3 = 2 ∧
      profilePopcount specialistProfile3 < profilePopcount decoyProfile3 ∧
      decoyProfile3 ∈ decoyPool D ∧
      specialistProfile3 ∈ paretoFrontier (decoyPool D)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m p ⟨_, t, hpt, hpf⟩
    rw [hpt] at hpf
    cases hpf
  · intro m p q r ⟨hSub1, _⟩ ⟨hSub2, t, hqt, hrt⟩
    exact ⟨fun u hu => hSub1 u (hSub2 u hu), t, hSub1 t hqt, hrt⟩
  · intro m cands hne
    cases cands with
    | nil => exact False.elim (hne rfl)
    | cons x xs =>
      rcases find_undominated_in_pool (x :: xs) m x (List.Mem.head xs) (Nat.sub_le m _) with ⟨y, hy⟩
      intro hNil
      rw [hNil] at hy
      cases hy
  · intro m cands p t hpIn hpt hUnique
    unfold paretoFrontier
    refine List.mem_filter.mpr ⟨hpIn, ?_⟩
    cases hAny : cands.any (fun q => profileDominatesB q p) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨q, hqIn, hqDom⟩
      have hDom := (profileDominatesB_iff q p).mp hqDom
      have hqt : q t = true := hDom.1 t hpt
      have hEq : q = p := hUnique q hqIn hqt
      subst hEq
      rcases hDom.2 with ⟨u, hpu, hpf⟩
      rw [hpu] at hpf
      cases hpf
  · intro D
    have hSpecIn : specialistProfile3 ∈ decoyPool D := List.Mem.head _
    have hDecIn : decoyProfile3 ∈ decoyPool D := List.Mem.tail _ (List.Mem.head _)
    have hUnique2 : ∀ q, q ∈ decoyPool D → q ⟨2, by decide⟩ = true → q = specialistProfile3 := by
      intro q hqIn hq2
      cases hqIn with
      | head => rfl
      | tail _ hRep =>
        have hEq := mem_replicate_eq hRep
        subst hEq
        cases hq2
    have hSurv : specialistProfile3 ∈ paretoFrontier (decoyPool D) := by
      unfold paretoFrontier
      refine List.mem_filter.mpr ⟨hSpecIn, ?_⟩
      cases hAny : (decoyPool D).any (fun q => profileDominatesB q specialistProfile3) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp hAny with ⟨q, hqIn, hqDom⟩
        have hDom := (profileDominatesB_iff q specialistProfile3).mp hqDom
        have hEq := hUnique2 q hqIn (hDom.1 ⟨2, by decide⟩ rfl)
        subst hEq
        rcases hDom.2 with ⟨u, hpu, hpf⟩
        rw [hpu] at hpf
        cases hpf
    exact ⟨by decide, by decide, by decide, hDecIn, hSurv⟩

end Link
