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

/-- Lift a state-only observation model `lam : Fin n → O → Cost` to an action-conditioned one. -/
def stateOnlyLam {n : Nat} {A O : Type} (lam : Fin n → O → Cost) : Fin n → A → O → Cost :=
  fun s' _ o => lam s' o

/-- Unnormalized min-plus Viterbi belief update over finite state space `Fin n` with action-conditioned observation cost `lam : Fin n → A → O → Cost`. -/
def viterbiRaw {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (a : A) (o : O) (s' : Fin n) : Cost :=
  Cost.add (lam s' a o) (minCostList ((List.finRange n).map (fun s => Cost.add (β s) (τ s a s'))))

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
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (a : A) (o : O) (s' : Fin n) : Cost :=
  spohnNormalize (viterbiRaw β τ lam a o s') (minAnomaly (viterbiRaw β τ lam a o))

/-- Predicate asserting that an extended cost belongs to the binary `{0, ∞}` powerset fragment. -/
def IsBinaryCost (c : Cost) : Prop :=
  c = Cost.finite 0 ∨ c = Cost.inf

/-- Multi-step normalized belief filtering over a finite trace of `(action, observation)` pairs. -/
def viterbiFilterTrace {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost) :
    (Fin n → Cost) → List (A × O) → (Fin n → Cost)
  | β, [] => β
  | β, (a, o) :: rest => viterbiFilterTrace τ lam (viterbiUpdate β τ lam a o) rest

/-- Cumulative minimum anomaly consumed across a multi-step belief filter trace. -/
def viterbiFilterAnomaly {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost) :
    (Fin n → Cost) → List (A × O) → Cost
  | _, [] => Cost.finite 0
  | β, (a, o) :: rest =>
    Cost.add (minAnomaly (viterbiRaw β τ lam a o))
      (viterbiFilterAnomaly τ lam (viterbiUpdate β τ lam a o) rest)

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

private theorem boolToCost_binary (b : Bool) : IsBinaryCost (boolToCost b) := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

private theorem cost_add_binary {a b : Cost} (ha : IsBinaryCost a) (hb : IsBinaryCost b) :
    IsBinaryCost (Cost.add a b) := by
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hb with rfl | rfl <;> exact Or.inr rfl

private theorem minCostList_binary {l : List Cost} (hAll : ∀ c, c ∈ l → IsBinaryCost c) :
    IsBinaryCost (minCostList l) := by
  induction l with
  | nil => exact Or.inr rfl
  | cons y ys ih =>
    have hy := hAll y (List.Mem.head ys)
    have hys := ih (fun c hc => hAll c (List.Mem.tail y hc))
    dsimp only [minCostList]
    rcases Cost.min_cases y (minCostList ys) with hL | hR
    · rw [hL]; exact hy
    · rw [hR]; exact hys

private theorem minCostList_eq_inf_of_all_inf {l : List Cost} (hAll : ∀ c, c ∈ l → c = Cost.inf) :
    minCostList l = Cost.inf := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [minCostList]
    rw [hAll y (List.Mem.head ys), ih (fun c hc => hAll c (List.Mem.tail y hc))]
    rfl

private theorem viterbiRaw_binary {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (a : A) (o : O)
    (hβ : ∀ s, IsBinaryCost (β s))
    (hτ : ∀ s s', IsBinaryCost (τ s a s'))
    (hLam : ∀ s', IsBinaryCost (lam s' a o))
    (s' : Fin n) :
    IsBinaryCost (viterbiRaw β τ lam a o s') := by
  unfold viterbiRaw
  apply cost_add_binary (hLam s')
  apply minCostList_binary
  intro c hc
  rcases List.mem_map.mp hc with ⟨s, _, rfl⟩
  exact cost_add_binary (hβ s) (hτ s s')

private theorem spohnNormalize_le_self_of_min_le {c minC : Cost} (hMin : Cost.le minC c) :
    Cost.le (spohnNormalize c minC) c := by
  cases minC with
  | finite m =>
    exact Cost.monus_le_self c (.finite m)
  | inf =>
    cases c with
    | finite _ => exact False.elim hMin
    | inf => exact Cost.le_refl .inf

private theorem spohnNormalize_add_eq_of_min_le {c minC : Cost} (hMin : Cost.le minC c) :
    Cost.add minC (spohnNormalize c minC) = c := by
  cases minC with
  | finite m =>
    cases c with
    | finite v =>
      dsimp only [spohnNormalize, Cost.monus, Cost.add]
      exact congrArg Cost.finite (Nat.add_sub_of_le hMin)
    | inf => rfl
  | inf =>
    cases c with
    | finite _ => exact False.elim hMin
    | inf => rfl

private theorem viterbiUpdate_minAnomaly_zero {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (a : A) (o : O) (s0 : Fin n)
    (hFinite : viterbiRaw β τ lam a o s0 ≠ Cost.inf) :
    ∃ sStar : Fin n,
      viterbiRaw β τ lam a o sStar ≠ Cost.inf ∧
      viterbiUpdate β τ lam a o sStar = Cost.finite 0 ∧
      minAnomaly (viterbiUpdate β τ lam a o) = Cost.finite 0 := by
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
  cases hVal : viterbiRaw β τ lam a o sStar with
  | inf => exact False.elim (hNotInf hVal)
  | finite m =>
    have hUpdStar : viterbiUpdate β τ lam a o sStar = Cost.finite 0 := by
      unfold viterbiUpdate
      rw [hAnomEq, hVal]
      exact Cost.monus_self (.finite m)
    have hAnomUpd : minAnomaly (viterbiUpdate β τ lam a o) = Cost.finite 0 := by
      unfold minAnomaly
      exact minCostList_eq_zero_iff.mpr (List.mem_map.mpr ⟨sStar, List.mem_finRange sStar, hUpdStar⟩)
    exact ⟨sStar, hNotInf, hUpdStar, hAnomUpd⟩

/-- Exact Guarded Powerset Recovery and Normalization Theorem (Action-Conditioned `λ(s', a, o)` + State-Only Specialization):
1. For ANY binary `{0, ∞}` belief `β`, transition `τ`, and action-conditioned observation `λ(s', a, o)`, guarded `viterbiUpdate` equals `viterbiRaw` identically across ALL cases (including the empty post-image `∅`, which stays `Cost.inf` everywhere via `∞ ∸_∞ ∞ = ∞` rather than collapsing to `S`), and recovers classical `Pow(S)` filtering identically.
2. Specialized to Boolean `(B0, T0, O0)` (both action-conditioned `O0(s', a, o)` and state-only `stateOnlyLam`) via `boolToCost`, `viterbiUpdate` recovers classical `Pow(S)` unconditionally for EVERY state `s'` (with ZERO non-emptiness restriction!).
3. For ANY ranked belief `(β, τ, λ)`: non-empty finite support normalizes to exact `min_s β'(s) = 0`, while impossible observations (`∀ s', raw s' = ∞`) yield `minAnomaly raw = ∞` and `∀ s', viterbiUpdate ... s' = ∞`. -/
theorem ranked_belief_recovers_powerset_and_normalizes {n : Nat} {A O : Type}
    (a : A) (o : O) :
    (∀ (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost),
      (∀ s, IsBinaryCost (β s)) →
      (∀ s s', IsBinaryCost (τ s a s')) →
      (∀ s', IsBinaryCost (lam s' a o)) →
      (∀ s' : Fin n, viterbiUpdate β τ lam a o s' = viterbiRaw β τ lam a o s') ∧
      (∀ s' : Fin n,
        viterbiUpdate β τ lam a o s' = Cost.finite 0 ↔
          (lam s' a o = Cost.finite 0 ∧ ∃ s : Fin n, β s = Cost.finite 0 ∧ τ s a s' = Cost.finite 0))) ∧
    (∀ (B0 : Fin n → Bool) (T0 : Fin n → A → Fin n → Bool) (O0 : Fin n → A → O → Bool),
      let β : Fin n → Cost := fun s => boolToCost (B0 s)
      let τ : Fin n → A → Fin n → Cost := fun s act s' => boolToCost (T0 s act s')
      let lam : Fin n → A → O → Cost := fun s' act obs => boolToCost (O0 s' act obs)
      ∀ s' : Fin n,
        viterbiUpdate β τ lam a o s' = Cost.finite 0 ↔
          (O0 s' a o = true ∧ ∃ s : Fin n, B0 s = true ∧ T0 s a s' = true)) ∧
    (∀ (B0 : Fin n → Bool) (T0 : Fin n → A → Fin n → Bool) (O0State : Fin n → O → Bool),
      let β : Fin n → Cost := fun s => boolToCost (B0 s)
      let τ : Fin n → A → Fin n → Cost := fun s act s' => boolToCost (T0 s act s')
      let lam : Fin n → A → O → Cost := stateOnlyLam (fun s' obs => boolToCost (O0State s' obs))
      ∀ s' : Fin n,
        viterbiUpdate β τ lam a o s' = Cost.finite 0 ↔
          (O0State s' o = true ∧ ∃ s : Fin n, B0 s = true ∧ T0 s a s' = true)) ∧
    (∀ (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost),
      ((∃ s0 : Fin n, viterbiRaw β τ lam a o s0 ≠ Cost.inf) →
        minAnomaly (viterbiUpdate β τ lam a o) = Cost.finite 0) ∧
      ((∀ s' : Fin n, viterbiRaw β τ lam a o s' = Cost.inf) →
        minAnomaly (viterbiRaw β τ lam a o) = Cost.inf ∧
        (∀ s' : Fin n, viterbiUpdate β τ lam a o s' = Cost.inf))) := by
  have hBinEq :
      ∀ (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost),
        (∀ s, IsBinaryCost (β s)) →
        (∀ s s', IsBinaryCost (τ s a s')) →
        (∀ s', IsBinaryCost (lam s' a o)) →
        (∀ s' : Fin n, viterbiUpdate β τ lam a o s' = viterbiRaw β τ lam a o s') ∧
        (∀ s' : Fin n,
          viterbiRaw β τ lam a o s' = Cost.finite 0 ↔
            (lam s' a o = Cost.finite 0 ∧ ∃ s : Fin n, β s = Cost.finite 0 ∧ τ s a s' = Cost.finite 0)) := by
    intro β τ lam hβ hτ hLam
    have hRawBin : ∀ s' : Fin n, IsBinaryCost (viterbiRaw β τ lam a o s') :=
      viterbiRaw_binary β τ lam a o hβ hτ hLam
    have hAnomBin : IsBinaryCost (minAnomaly (viterbiRaw β τ lam a o)) := by
      unfold minAnomaly
      apply minCostList_binary
      intro c hc
      rcases List.mem_map.mp hc with ⟨s', _, rfl⟩
      exact hRawBin s'
    have hEqUpd : ∀ s' : Fin n, viterbiUpdate β τ lam a o s' = viterbiRaw β τ lam a o s' := by
      intro s'
      unfold viterbiUpdate
      rcases hAnomBin with hZero | hInf
      · rw [hZero]
        exact Cost.monus_zero _
      · rw [hInf]
        dsimp only [spohnNormalize]
        have hLe : Cost.le (minAnomaly (viterbiRaw β τ lam a o)) (viterbiRaw β τ lam a o s') :=
          minCostList_le_of_mem (List.mem_map_of_mem (List.mem_finRange s'))
        rw [hInf] at hLe
        cases hR : viterbiRaw β τ lam a o s' with
        | inf => rfl
        | finite _ =>
          rw [hR] at hLe
          exact False.elim hLe
    have hRawIff : ∀ s' : Fin n,
        viterbiRaw β τ lam a o s' = Cost.finite 0 ↔
          (lam s' a o = Cost.finite 0 ∧ ∃ s : Fin n, β s = Cost.finite 0 ∧ τ s a s' = Cost.finite 0) := by
      intro s'
      unfold viterbiRaw
      rw [cost_add_eq_zero_iff, minCostList_eq_zero_iff, List.mem_map]
      constructor
      · intro ⟨hO, s, _, hAdd⟩
        rcases (cost_add_eq_zero_iff _ _).mp hAdd with ⟨hB, hT⟩
        exact ⟨hO, s, hB, hT⟩
      · intro ⟨hO, s, hB, hT⟩
        exact ⟨hO, s, List.mem_finRange s, (cost_add_eq_zero_iff _ _).mpr ⟨hB, hT⟩⟩
    exact ⟨hEqUpd, hRawIff⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β τ lam hβ hτ hLam
    rcases hBinEq β τ lam hβ hτ hLam with ⟨hEqUpd, hRawIff⟩
    exact ⟨hEqUpd, fun s' => by rw [hEqUpd s']; exact hRawIff s'⟩
  · intro B0 T0 O0
    dsimp only
    rcases hBinEq (fun s => boolToCost (B0 s)) (fun s act s' => boolToCost (T0 s act s'))
        (fun s' act obs => boolToCost (O0 s' act obs))
        (fun s => boolToCost_binary (B0 s))
        (fun s s' => boolToCost_binary (T0 s a s'))
        (fun s' => boolToCost_binary (O0 s' a o)) with ⟨hEqUpd, hRawIff⟩
    intro s'
    rw [hEqUpd s', hRawIff s', boolToCost_eq_zero_iff]
    constructor
    · intro ⟨hO, s, hB, hT⟩
      exact ⟨hO, s, (boolToCost_eq_zero_iff _).mp hB, (boolToCost_eq_zero_iff _).mp hT⟩
    · intro ⟨hO, s, hB, hT⟩
      exact ⟨hO, s, (boolToCost_eq_zero_iff _).mpr hB, (boolToCost_eq_zero_iff _).mpr hT⟩
  · intro B0 T0 O0State
    dsimp only
    rcases hBinEq (fun s => boolToCost (B0 s)) (fun s act s' => boolToCost (T0 s act s'))
        (stateOnlyLam (fun s' obs => boolToCost (O0State s' obs)))
        (fun s => boolToCost_binary (B0 s))
        (fun s s' => boolToCost_binary (T0 s a s'))
        (fun s' => boolToCost_binary (O0State s' o)) with ⟨hEqUpd, hRawIff⟩
    intro s'
    rw [hEqUpd s', hRawIff s']
    dsimp only [stateOnlyLam]
    rw [boolToCost_eq_zero_iff]
    constructor
    · intro ⟨hO, s, hB, hT⟩
      exact ⟨hO, s, (boolToCost_eq_zero_iff _).mp hB, (boolToCost_eq_zero_iff _).mp hT⟩
    · intro ⟨hO, s, hB, hT⟩
      exact ⟨hO, s, (boolToCost_eq_zero_iff _).mpr hB, (boolToCost_eq_zero_iff _).mpr hT⟩
  · intro β τ lam
    constructor
    · intro ⟨s0, hFin⟩
      rcases viterbiUpdate_minAnomaly_zero β τ lam a o s0 hFin with ⟨_, _, _, hAnom⟩
      exact hAnom
    · intro hAllInf
      have hAnomInf : minAnomaly (viterbiRaw β τ lam a o) = Cost.inf := by
        unfold minAnomaly
        apply minCostList_eq_inf_of_all_inf
        intro c hc
        rcases List.mem_map.mp hc with ⟨s', _, rfl⟩
        exact hAllInf s'
      refine ⟨hAnomInf, ?_⟩
      intro s'
      unfold viterbiUpdate
      rw [hAnomInf]
      rfl

/-- Non-Collapse Theorem and 1-Bit Sensor-Flip / Contradiction Detection Separation:
1. Whenever any state has finite raw Viterbi cost (`viterbiRaw β τ lam a o s0 ≠ Cost.inf`), guarded normalized belief filtering ALWAYS retains a finite-discrepancy state `sStar` at normalized rank `0` and normalizes `minAnomaly (viterbiUpdate ...) = Cost.finite 0`.
2. Concrete 2-state witness separating impossible observation from 1-bit sensor glitch (via `stateOnlyLam`):
   - Classical `{0, ∞}` `Pow(S)` has `minAnomaly raw = Cost.inf` and guarded `viterbiUpdate` returns `Cost.inf` on ALL states (faithfully preserving `∅` without collapsing to `S`).
   - Finite-discrepancy ranked belief detects the 1-bit glitch via strictly positive anomaly `minAnomaly raw = Cost.finite 1` (`1 > 0`), retains the true state at normalized rank `0`, and normalizes `minAnomaly update = Cost.finite 0`. -/
theorem ranked_belief_non_collapse :
    (∀ {n : Nat} {A O : Type}
      (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
      (a : A) (o : O) (s0 : Fin n),
      viterbiRaw β τ lam a o s0 ≠ Cost.inf →
      ∃ sStar : Fin n,
        viterbiRaw β τ lam a o sStar ≠ Cost.inf ∧
        viterbiUpdate β τ lam a o sStar = Cost.finite 0 ∧
        minAnomaly (viterbiUpdate β τ lam a o) = Cost.finite 0) ∧
    (let β0 : Fin 2 → Cost := fun s => if s.val = 0 then Cost.finite 0 else Cost.inf
     let τ0 : Fin 2 → Unit → Fin 2 → Cost := fun s _ s' => if s = s' then Cost.finite 0 else Cost.inf
     let lamPow : Fin 2 → Unit → Bool → Cost :=
       stateOnlyLam (fun s o => if (s.val == 0) == o then Cost.finite 0 else Cost.inf)
     let lamRanked : Fin 2 → Unit → Bool → Cost :=
       stateOnlyLam (fun s o => if (s.val == 0) == o then Cost.finite 0 else Cost.finite 1)
     minAnomaly (viterbiRaw β0 τ0 lamPow () false) = Cost.inf ∧
     (∀ s' : Fin 2, viterbiRaw β0 τ0 lamPow () false s' = Cost.inf) ∧
     (∀ s' : Fin 2, viterbiUpdate β0 τ0 lamPow () false s' = Cost.inf) ∧
     minAnomaly (viterbiRaw β0 τ0 lamRanked () false) = Cost.finite 1 ∧
     viterbiUpdate β0 τ0 lamRanked () false ⟨0, by decide⟩ = Cost.finite 0 ∧
     minAnomaly (viterbiUpdate β0 τ0 lamRanked () false) = Cost.finite 0) := by
  constructor
  · intro n A O β τ lam a o s0 hFinite
    exact viterbiUpdate_minAnomaly_zero β τ lam a o s0 hFinite
  · dsimp only
    refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
    · intro s'
      match s' with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · intro s'
      match s' with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl

/-- True-State Rank Bound and Exact Spohn Normalization Decomposition Theorem:
    for any true transition `sTrue --(a, o)--> sTrue'`:
    1. `viterbiRaw β τ lam a o sTrue' ≤ β(sTrue) + τ(sTrue, a, sTrue') + λ(sTrue', a, o)`.
    2. `viterbiUpdate β τ lam a o sTrue' ≤ viterbiRaw β τ lam a o sTrue'`.
    3. `viterbiUpdate β τ lam a o sTrue' ≤ β(sTrue) + τ(sTrue, a, sTrue') + λ(sTrue', a, o)`.
    4. Exact Spohn decomposition: `minAnomaly (viterbiRaw ...) + viterbiUpdate ... sTrue' = viterbiRaw ... sTrue'`. -/
theorem ranked_belief_true_state_bound {n : Nat} {A O : Type}
    (β : Fin n → Cost) (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (sTrue sTrue' : Fin n) (a : A) (o : O) :
    Cost.le (viterbiRaw β τ lam a o sTrue')
      (Cost.add (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' a o)) ∧
    Cost.le (viterbiUpdate β τ lam a o sTrue') (viterbiRaw β τ lam a o sTrue') ∧
    Cost.le (viterbiUpdate β τ lam a o sTrue')
      (Cost.add (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' a o)) ∧
    Cost.add (minAnomaly (viterbiRaw β τ lam a o)) (viterbiUpdate β τ lam a o sTrue') =
      viterbiRaw β τ lam a o sTrue' := by
  have hMinLe :
      Cost.le (minCostList ((List.finRange n).map (fun s => Cost.add (β s) (τ s a sTrue'))))
        (Cost.add (β sTrue) (τ sTrue a sTrue')) :=
    minCostList_le_of_mem (List.mem_map_of_mem (List.mem_finRange sTrue))
  have hRawLe :
      Cost.le (viterbiRaw β τ lam a o sTrue')
        (Cost.add (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' a o)) := by
    unfold viterbiRaw
    rw [Cost.add_comm (Cost.add (β sTrue) (τ sTrue a sTrue')) (lam sTrue' a o)]
    exact Cost.add_le_add (Cost.le_refl (lam sTrue' a o)) hMinLe
  have hAnomLe : Cost.le (minAnomaly (viterbiRaw β τ lam a o)) (viterbiRaw β τ lam a o sTrue') :=
    minCostList_le_of_mem (List.mem_map_of_mem (List.mem_finRange sTrue'))
  have hNormLe : Cost.le (viterbiUpdate β τ lam a o sTrue') (viterbiRaw β τ lam a o sTrue') :=
    spohnNormalize_le_self_of_min_le hAnomLe
  have hDecomp : Cost.add (minAnomaly (viterbiRaw β τ lam a o)) (viterbiUpdate β τ lam a o sTrue') =
      viterbiRaw β τ lam a o sTrue' :=
    spohnNormalize_add_eq_of_min_le hAnomLe
  exact ⟨hRawLe, hNormLe, Cost.le_trans hNormLe hRawLe, hDecomp⟩

/-- Accumulated transition and action-conditioned observation discrepancy along a true state trajectory `s0 → ... → sT`. -/
def trajDiscrepancy {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost) :
    Fin n → List (A × O × Fin n) → Cost
  | _, [] => Cost.finite 0
  | s, (a, o, s') :: rest =>
    Cost.add (Cost.add (τ s a s') (lam s' a o)) (trajDiscrepancy τ lam s' rest)

/-- Final true state of a trajectory starting at `s0`. -/
def trajEnd {n : Nat} {A O : Type} : Fin n → List (A × O × Fin n) → Fin n
  | s, [] => s
  | _, (_, _, s') :: rest => trajEnd s' rest

private theorem viterbiFilterTrace_cumulative_bound {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (β : Fin n → Cost) (s : Fin n) (traj : List (A × O × Fin n)) :
    Cost.le
      (Cost.add
        (viterbiFilterAnomaly τ lam β (traj.map (fun t => (t.1, t.2.1))))
        (viterbiFilterTrace τ lam β (traj.map (fun t => (t.1, t.2.1))) (trajEnd s traj)))
      (Cost.add (β s) (trajDiscrepancy τ lam s traj)) := by
  induction traj generalizing β s with
  | nil =>
    dsimp only [List.map, viterbiFilterAnomaly, viterbiFilterTrace, trajEnd, trajDiscrepancy]
    rw [Cost.add_zero_left, Cost.add_zero_right]
    exact Cost.le_refl _
  | cons step rest ih =>
    rcases step with ⟨a, o, s'⟩
    dsimp only [List.map, viterbiFilterAnomaly, viterbiFilterTrace, trajEnd, trajDiscrepancy]
    let m := minAnomaly (viterbiRaw β τ lam a o)
    have hTail := ih (viterbiUpdate β τ lam a o) s'
    have hLiftM := Cost.add_le_add (Cost.le_refl m) hTail
    have hBound := ranked_belief_true_state_bound β τ lam s s' a o
    have hDecomp : Cost.add m (viterbiUpdate β τ lam a o s') = viterbiRaw β τ lam a o s' :=
      hBound.2.2.2
    have hLhsAssoc :
        Cost.add (Cost.add m (viterbiFilterAnomaly τ lam (viterbiUpdate β τ lam a o) (rest.map (fun t => (t.1, t.2.1)))))
          (viterbiFilterTrace τ lam (viterbiUpdate β τ lam a o) (rest.map (fun t => (t.1, t.2.1))) (trajEnd s' rest)) =
        Cost.add m (Cost.add (viterbiFilterAnomaly τ lam (viterbiUpdate β τ lam a o) (rest.map (fun t => (t.1, t.2.1))))
          (viterbiFilterTrace τ lam (viterbiUpdate β τ lam a o) (rest.map (fun t => (t.1, t.2.1))) (trajEnd s' rest))) :=
      Cost.add_assoc _ _ _
    have hMidAssoc :
        Cost.add m (Cost.add (viterbiUpdate β τ lam a o s') (trajDiscrepancy τ lam s' rest)) =
        Cost.add (viterbiRaw β τ lam a o s') (trajDiscrepancy τ lam s' rest) := by
      rw [← Cost.add_assoc, hDecomp]
    have hStepLift := Cost.add_le_add hBound.1 (Cost.le_refl (trajDiscrepancy τ lam s' rest))
    have hRhsAssoc :
        Cost.add (Cost.add (Cost.add (β s) (τ s a s')) (lam s' a o)) (trajDiscrepancy τ lam s' rest) =
        Cost.add (β s) (Cost.add (Cost.add (τ s a s') (lam s' a o)) (trajDiscrepancy τ lam s' rest)) := by
      rw [Cost.add_assoc (β s) (τ s a s') (lam s' a o),
          Cost.add_assoc (β s) (Cost.add (τ s a s') (lam s' a o)) (trajDiscrepancy τ lam s' rest)]
    rw [hLhsAssoc]
    rw [hMidAssoc] at hLiftM
    rw [hRhsAssoc] at hStepLift
    exact Cost.le_trans hLiftM hStepLift

/-- `r`-Plausible Safe Planning Soundness Theorem (with Cumulative Consumed Anomaly Accounting):
1. Single-state soundness: verifying `G s = true` for all `r`-plausible states (`β s ≤ r`) certifies `G sTrue = true` whenever `β sTrue ≤ r`.
2. Multi-step trajectory soundness: if initial belief rank `β0 s0 ≤ r0` and total transition + action-conditioned observation discrepancy along the true trajectory is `≤ rErr`, then `viterbiFilterAnomaly + βFinal sFinal ≤ r0 + rErr` (so in particular `βFinal sFinal ≤ r0 + rErr`), and verifying `G` on the `(r0 + rErr)`-plausible support guarantees `G sFinal = true`. -/
theorem ranked_belief_safe_planning_soundness {n : Nat} {A O : Type}
    (τ : Fin n → A → Fin n → Cost) (lam : Fin n → A → O → Cost)
    (G : Fin n → Bool) :
    (∀ (β : Fin n → Cost) (r : Nat) (sTrue : Fin n),
      (∀ s : Fin n, Cost.le (β s) (Cost.finite r) → G s = true) →
      Cost.le (β sTrue) (Cost.finite r) →
      G sTrue = true) ∧
    (∀ (β0 : Fin n → Cost) (s0 : Fin n) (traj : List (A × O × Fin n)) (r0 rErr : Nat),
      Cost.le (β0 s0) (Cost.finite r0) →
      Cost.le (trajDiscrepancy τ lam s0 traj) (Cost.finite rErr) →
      let βFinal := viterbiFilterTrace τ lam β0 (traj.map (fun t => (t.1, t.2.1)))
      let anomTotal := viterbiFilterAnomaly τ lam β0 (traj.map (fun t => (t.1, t.2.1)))
      let sFinal := trajEnd s0 traj
      Cost.le (Cost.add anomTotal (βFinal sFinal)) (Cost.finite (r0 + rErr)) ∧
      Cost.le (βFinal sFinal) (Cost.finite (r0 + rErr)) ∧
      ((∀ s : Fin n, Cost.le (βFinal s) (Cost.finite (r0 + rErr)) → G s = true) →
        G sFinal = true)) := by
  constructor
  · intro β r sTrue hSafe hPlaus
    exact hSafe sTrue hPlaus
  · intro β0 s0 traj r0 rErr hInit hDisc
    dsimp only
    have hBound := viterbiFilterTrace_cumulative_bound τ lam β0 s0 traj
    have hSum : Cost.le (Cost.add (β0 s0) (trajDiscrepancy τ lam s0 traj)) (Cost.finite (r0 + rErr)) :=
      Cost.add_le_add hInit hDisc
    have hCum := Cost.le_trans hBound hSum
    have hPlaus := Cost.le_trans (Cost.le_add_left _ _) hCum
    exact ⟨hCum, hPlaus, fun hSafe => hSafe (trajEnd s0 traj) hPlaus⟩

end Link
