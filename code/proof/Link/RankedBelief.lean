import Link.LawvereQuasimetric
import Link.TropicalUniversality

set_option autoImplicit false

namespace Link

/-!
## Spohn / Tropical Cost-Ranked Beliefs over `Cost = ℕ ∪ {∞}`
-/

/-- Encode classical Boolean membership `{true, false}` into `{0, ∞}` inside `Cost`. -/
def boolToCost (b : Bool) : Cost :=
  if b then Cost.finite 0 else Cost.inf

/-- Unnormalized min-plus Viterbi belief update over finite state space `Fin n`. -/
def viterbiRaw {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost)
    (a : A) (o : O) (s' : Fin n) : Cost :=
  Cost.add (lam s' o) (minCostList ((List.finRange n).map (fun s => Cost.add (β s) (τ s a s'))))

/-- Minimum anomaly `min_u β_tilde'(u)` across all finite states `u : Fin n`. -/
def minAnomaly {n : Nat} (raw : Fin n → Cost) : Cost :=
  minCostList ((List.finRange n).map raw)

/-- Guarded Spohn normalization `c ∸_∞ minC`: subtracts finite `minC` via `Cost.monus`,
    while mapping `∞ ∸ ∞ ↦ ∞` so an empty belief (`min_u β̃'(u) = ∞`) remains empty (`∞`)
    rather than collapsing to the full state space (`0`). -/
def spohnNormalize (c minC : Cost) : Cost :=
  match minC with
  | .inf => .inf
  | .finite m => Cost.monus c (.finite m)

/-- Guarded `Cost.monus`-normalized Spohn/Tropical belief filter `β'(s') = β_tilde'(s') ∸_∞ min_u β_tilde'(u)`. -/
def viterbiUpdate {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost)
    (a : A) (o : O) (s' : Fin n) : Cost :=
  spohnNormalize (viterbiRaw β τ lam a o s') (minAnomaly (viterbiRaw β τ lam a o))

/-- Predicate asserting that an extended cost belongs to the binary `{0, ∞}` powerset fragment. -/
def IsBinaryCost (c : Cost) : Prop :=
  c = Cost.finite 0 ∨ c = Cost.inf

/-- Multi-step normalized belief filtering over a finite trace of `(action, observation)` pairs. -/
def viterbiFilterTrace {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost) :
    (Fin n → Cost) → List (A × O) → (Fin n → Cost)
  | β, [] => β
  | β, (a, o) :: rest => viterbiFilterTrace τ lam (viterbiUpdate β τ lam a o) rest

private theorem minCostList_le_of_mem {c : Cost} {l : List Cost} (hc : c ∈ l) :
    Cost.le (minCostList l) c := by
  induction l with
  | nil => cases hc
  | cons y ys ih =>
    cases hc with
    | head => exact Cost.min_le_left c (minCostList ys)
    | tail _ hIn => exact Cost.le_trans (Cost.min_le_right y (minCostList ys)) (ih hIn)

private theorem minCostList_attained {l : List Cost} (hne : l ≠ []) :
    ∃ c, c ∈ l ∧ minCostList l = c := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine ⟨y, List.Mem.head [], ?_⟩
      dsimp only [minCostList]
      cases y <;> rfl
    | cons z zs =>
      rcases ih (by intro h; cases h) with ⟨c, hcIn, hcEq⟩
      dsimp only [minCostList] at hcEq ⊢
      rcases Cost.min_cases y (minCostList (z :: zs)) with hL | hR
      · exact ⟨y, List.Mem.head (z :: zs), hL⟩
      · exact ⟨c, List.Mem.tail y hcIn, hR.trans hcEq⟩

private theorem minCostList_eq_zero_iff {l : List Cost} :
    minCostList l = Cost.finite 0 ↔ Cost.finite 0 ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h
      cases h
    · intro h
      cases h
  | cons y ys ih =>
    dsimp only [minCostList]
    constructor
    · intro h
      rcases Cost.min_cases y (minCostList ys) with hL | hR
      · rw [hL] at h
        subst h
        exact List.Mem.head ys
      · rw [hR] at h
        exact List.Mem.tail y (ih.mp h)
    · intro h
      exact Cost.le_zero_eq (minCostList_le_of_mem h)

private theorem cost_add_eq_zero_iff (a b : Cost) :
    Cost.add a b = Cost.finite 0 ↔ a = Cost.finite 0 ∧ b = Cost.finite 0 := by
  cases a with
  | inf =>
    cases b <;> constructor <;> intro h
    · cases h
    · cases h.1
    · cases h
    · cases h.1
  | finite m =>
    cases b with
    | inf =>
      constructor <;> intro h
      · cases h
      · cases h.2
    | finite k =>
      constructor
      · intro h
        have hSum : m + k = 0 := Cost.finite.inj h
        exact ⟨congrArg Cost.finite (Nat.eq_zero_of_add_eq_zero_right hSum),
               congrArg Cost.finite (Nat.eq_zero_of_add_eq_zero_left hSum)⟩
      · intro ⟨hm, hk⟩
        rw [hm, hk]
        rfl

private theorem boolToCost_eq_zero_iff (b : Bool) :
    boolToCost b = Cost.finite 0 ↔ b = true := by
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Exact Powerset Recovery Theorem: when `β, τ, λ` take binary `{0, ∞}` values from `(B0, T0, O0)`, min-plus Viterbi filtering recovers classical `Pow(S)` belief filtering identically (and normalized `viterbiUpdate` agrees identically whenever the post-image is non-empty). -/
theorem ranked_belief_recovers_powerset {n : Nat} {A O : Type}
    (B0 : Fin n → Bool) (T0 : Fin n → A → Fin n → Bool) (O0 : Fin n → O → Bool)
    (a : A) (o : O) :
    let β : Fin n → Cost := fun s => boolToCost (B0 s)
    let τ : Fin n → A → Fin n → Cost := fun s act s' => boolToCost (T0 s act s')
    let lam : Fin n → O → Cost := fun s' obs => boolToCost (O0 s' obs)
    (∀ s' : Fin n,
      viterbiRaw β τ lam a o s' = Cost.finite 0 ↔
        (O0 s' o = true ∧ ∃ s : Fin n, B0 s = true ∧ T0 s a s' = true)) ∧
    ((∃ s0 : Fin n, O0 s0 o = true ∧ ∃ s : Fin n, B0 s = true ∧ T0 s a s0 = true) →
      ∀ s' : Fin n,
        viterbiUpdate β τ lam a o s' = Cost.finite 0 ↔
          (O0 s' o = true ∧ ∃ s : Fin n, B0 s = true ∧ T0 s a s' = true)) := by
  dsimp only
  have hRaw : ∀ s' : Fin n,
      viterbiRaw (fun s => boolToCost (B0 s)) (fun s act s' => boolToCost (T0 s act s'))
        (fun s' obs => boolToCost (O0 s' obs)) a o s' = Cost.finite 0 ↔
        (O0 s' o = true ∧ ∃ s : Fin n, B0 s = true ∧ T0 s a s' = true) := by
    intro s'
    unfold viterbiRaw
    rw [cost_add_eq_zero_iff, boolToCost_eq_zero_iff, minCostList_eq_zero_iff, List.mem_map]
    constructor
    · intro ⟨hO, s, _, hAdd⟩
      rcases (cost_add_eq_zero_iff _ _).mp hAdd with ⟨hB, hT⟩
      exact ⟨hO, s, (boolToCost_eq_zero_iff _).mp hB, (boolToCost_eq_zero_iff _).mp hT⟩
    · intro ⟨hO, s, hB, hT⟩
      refine ⟨hO, s, List.mem_finRange s, (cost_add_eq_zero_iff _ _).mpr ?_⟩
      exact ⟨(boolToCost_eq_zero_iff _).mpr hB, (boolToCost_eq_zero_iff _).mpr hT⟩
  refine ⟨hRaw, ?_⟩
  intro ⟨s0, hWitness⟩ s'
  have hS0Zero : viterbiRaw (fun s => boolToCost (B0 s)) (fun s act s' => boolToCost (T0 s act s'))
      (fun s' obs => boolToCost (O0 s' obs)) a o s0 = Cost.finite 0 :=
    (hRaw s0).mpr hWitness
  have hAnomZero : minAnomaly (viterbiRaw (fun s => boolToCost (B0 s))
      (fun s act s' => boolToCost (T0 s act s'))
      (fun s' obs => boolToCost (O0 s' obs)) a o) = Cost.finite 0 := by
    unfold minAnomaly
    exact minCostList_eq_zero_iff.mpr (List.mem_map.mpr ⟨s0, List.mem_finRange s0, hS0Zero⟩)
  unfold viterbiUpdate
  rw [hAnomZero, Cost.monus_zero]
  exact hRaw s'

/-- Non-Collapse Theorem and 1-Bit Sensor-Flip Separation:
1. Whenever any state has finite raw Viterbi cost (`viterbiRaw β τ lam a o s0 ≠ Cost.inf`), normalized belief filtering ALWAYS retains a finite-discrepancy state `sStar` at normalized rank `0` (`viterbiUpdate ... sStar = Cost.finite 0` and `viterbiRaw ... sStar ≠ Cost.inf`).
2. Concrete 2-state 1-bit sensor-flip witness: classical `{0, ∞}` `Pow(S)` collapses to empty belief (`∀ s', raw s' = Cost.inf`), whereas finite-discrepancy ranked belief retains the true state at normalized rank `0`. -/
theorem ranked_belief_non_collapse :
    (∀ {n : Nat} {A O : Type}
      (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost)
      (a : A) (o : O) (s0 : Fin n),
      viterbiRaw β τ lam a o s0 ≠ Cost.inf →
      ∃ sStar : Fin n,
        viterbiRaw β τ lam a o sStar ≠ Cost.inf ∧
        viterbiUpdate β τ lam a o sStar = Cost.finite 0) ∧
    (let β0 : Fin 2 → Cost := fun s => if s.val = 0 then Cost.finite 0 else Cost.inf
     let τ0 : Fin 2 → Unit → Fin 2 → Cost := fun s _ s' => if s = s' then Cost.finite 0 else Cost.inf
     let lamPow : Fin 2 → Bool → Cost := fun s o => if (s.val == 0) == o then Cost.finite 0 else Cost.inf
     let lamRanked : Fin 2 → Bool → Cost := fun s o => if (s.val == 0) == o then Cost.finite 0 else Cost.finite 1
     (∀ s' : Fin 2, viterbiRaw β0 τ0 lamPow () false s' = Cost.inf) ∧
     viterbiUpdate β0 τ0 lamRanked () false ⟨0, by decide⟩ = Cost.finite 0) := by
  constructor
  · intro n A O β τ lam a o s0 hFinite
    have hNonEmpty : (List.finRange n).map (viterbiRaw β τ lam a o) ≠ [] := by
      intro hNil
      have hMem : viterbiRaw β τ lam a o s0 ∈ (List.finRange n).map (viterbiRaw β τ lam a o) :=
        List.mem_map_of_mem (List.mem_finRange s0)
      rw [hNil] at hMem
      cases hMem
    rcases minCostList_attained hNonEmpty with ⟨cMin, hcIn, hcEq⟩
    rcases List.mem_map.mp hcIn with ⟨sStar, _, hsStarEq⟩
    have hAnomEq : minAnomaly (viterbiRaw β τ lam a o) = viterbiRaw β τ lam a o sStar := by
      unfold minAnomaly
      rw [hcEq, hsStarEq]
    have hMinLe : Cost.le (viterbiRaw β τ lam a o sStar) (viterbiRaw β τ lam a o s0) := by
      rw [← hAnomEq]
      exact minCostList_le_of_mem (List.mem_map_of_mem (List.mem_finRange s0))
    have hNotInf : viterbiRaw β τ lam a o sStar ≠ Cost.inf := by
      intro hInf
      rw [hInf] at hMinLe
      cases h0 : viterbiRaw β τ lam a o s0 with
      | inf => exact hFinite h0
      | finite _ =>
        rw [h0] at hMinLe
        exact False.elim hMinLe
    refine ⟨sStar, hNotInf, ?_⟩
    unfold viterbiUpdate
    rw [hAnomEq, Cost.monus_self]
  · dsimp only
    constructor
    · intro s'
      match s' with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · rfl

/-- True-State Rank Bound Theorem: for any true transition `sTrue --(a, o)--> sTrue'`, both unnormalized `viterbiRaw` and normalized `viterbiUpdate` at `sTrue'` are bounded above by `β(sTrue) + τ(sTrue, a, sTrue') + λ(sTrue', o)`. -/
theorem ranked_belief_true_state_bound {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost)
    (sTrue sTrue' : Fin n) (a : A) (o : O) :
    Cost.le (viterbiRaw β τ lam a o sTrue')
      (Cost.add (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' o)) ∧
    Cost.le (viterbiUpdate β τ lam a o sTrue') (viterbiRaw β τ lam a o sTrue') ∧
    Cost.le (viterbiUpdate β τ lam a o sTrue')
      (Cost.add (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' o)) := by
  have hMinLe :
      Cost.le (minCostList ((List.finRange n).map (fun s => Cost.add (β s) (τ s a sTrue'))))
        (Cost.add (β sTrue) (τ sTrue a sTrue')) :=
    minCostList_le_of_mem (List.mem_map_of_mem (List.mem_finRange sTrue))
  have hRawLe :
      Cost.le (viterbiRaw β τ lam a o sTrue')
        (Cost.add (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' o)) := by
    unfold viterbiRaw
    rw [Cost.add_comm (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' o)]
    exact Cost.add_le_add (Cost.le_refl (lam sTrue' o)) hMinLe
  have hNormLe : Cost.le (viterbiUpdate β τ lam a o sTrue') (viterbiRaw β τ lam a o sTrue') :=
    Cost.monus_le_self _ _
  exact ⟨hRawLe, hNormLe, Cost.le_trans hNormLe hRawLe⟩

/-- Accumulated transition and observation discrepancy along a true state trajectory `s0 → ... → sT`. -/
def trajDiscrepancy {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost) :
    Fin n → List (A × O × Fin n) → Cost
  | _, [] => Cost.finite 0
  | s, (a, o, s') :: rest =>
    Cost.add (Cost.add (τ s a s') (lam s' o)) (trajDiscrepancy τ lam s' rest)

/-- Final true state of a trajectory starting at `s0`. -/
def trajEnd {n : Nat} {A O : Type} : Fin n → List (A × O × Fin n) → Fin n
  | s, [] => s
  | _, (_, _, s') :: rest => trajEnd s' rest

private theorem viterbiFilterTrace_true_bound {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost)
    (β : Fin n → Cost) (s : Fin n) (traj : List (A × O × Fin n)) :
    Cost.le
      (viterbiFilterTrace τ lam β (traj.map (fun t => (t.1, t.2.1))) (trajEnd s traj))
      (Cost.add (β s) (trajDiscrepancy τ lam s traj)) := by
  induction traj generalizing β s with
  | nil =>
    dsimp only [List.map, viterbiFilterTrace, trajEnd, trajDiscrepancy]
    rw [Cost.add_zero_right]
    exact Cost.le_refl _
  | cons step rest ih =>
    rcases step with ⟨a, o, s'⟩
    dsimp only [List.map, viterbiFilterTrace, trajEnd, trajDiscrepancy]
    have hTail := ih (viterbiUpdate β τ lam a o) s'
    have hStep := (ranked_belief_true_state_bound β τ lam s s' a o).2.2
    have hLift := Cost.add_le_add hStep (Cost.le_refl (trajDiscrepancy τ lam s' rest))
    have hComb := Cost.le_trans hTail hLift
    rw [Cost.add_assoc (β s) (τ s a s') (lam s' o)] at hComb
    rw [Cost.add_assoc (β s) (Cost.add (τ s a s') (lam s' o)) (trajDiscrepancy τ lam s' rest)] at hComb
    exact hComb

/-- `r`-Plausible Safe Planning Soundness Theorem:
1. Single-state soundness: verifying `G s = true` for all `r`-plausible states (`β s ≤ r`) certifies `G sTrue = true` whenever `β sTrue ≤ r`.
2. Multi-step trajectory soundness: if initial belief rank `β0 s0 ≤ r0` and total transition + observation discrepancy along the true trajectory is `≤ rErr`, then the final filtered rank at `sFinal` is `≤ r0 + rErr`, so verifying `G` on the `(r0 + rErr)`-plausible support guarantees `G sFinal = true`. -/
theorem ranked_belief_safe_planning_soundness {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → O → Cost)
    (G : Fin n → Bool) :
    (∀ (β : Fin n → Cost) (r : Nat) (sTrue : Fin n),
      (∀ s : Fin n, Cost.le (β s) (Cost.finite r) → G s = true) →
      Cost.le (β sTrue) (Cost.finite r) →
      G sTrue = true) ∧
    (∀ (β0 : Fin n → Cost) (s0 : Fin n) (traj : List (A × O × Fin n)) (r0 rErr : Nat),
      Cost.le (β0 s0) (Cost.finite r0) →
      Cost.le (trajDiscrepancy τ lam s0 traj) (Cost.finite rErr) →
      let βFinal := viterbiFilterTrace τ lam β0 (traj.map (fun t => (t.1, t.2.1)))
      let sFinal := trajEnd s0 traj
      Cost.le (βFinal sFinal) (Cost.finite (r0 + rErr)) ∧
      ((∀ s : Fin n, Cost.le (βFinal s) (Cost.finite (r0 + rErr)) → G s = true) →
        G sFinal = true)) := by
  constructor
  · intro β r sTrue hSafe hPlaus
    exact hSafe sTrue hPlaus
  · intro β0 s0 traj r0 rErr hInit hDisc
    dsimp only
    have hBound := viterbiFilterTrace_true_bound τ lam β0 s0 traj
    have hSum : Cost.le (Cost.add (β0 s0) (trajDiscrepancy τ lam s0 traj)) (Cost.finite (r0 + rErr)) :=
      Cost.add_le_add hInit hDisc
    have hPlaus := Cost.le_trans hBound hSum
    exact ⟨hPlaus, fun hSafe => hSafe (trajEnd s0 traj) hPlaus⟩

end Link
