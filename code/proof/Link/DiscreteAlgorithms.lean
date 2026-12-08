import Link.CegarRefinement
import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Moore Top-Down Coinductive Coarsest-Partition Bisimulation Refinement (`(G, dom, w)` Over Partial `Option (Fin n)` and Extended `Cost`)
-/

/-- Lift a state relation `R` to partial transitions `Option α`: both states must agree on action domain
    (`none` vs `some`), and defined successors must be related by `R`. -/
def OptionRel {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

/-- Computable Boolean option-lifted equivalence check for partial transitions. -/
def optionBisimEq {n : Nat} (eq : Fin n → Fin n → Bool) : Option (Fin n) → Option (Fin n) → Bool
  | none, none => true
  | some s1, some s2 => eq s1 s2
  | _, _ => false

/-- Computable Boolean equality test on extended costs `Cost = ℕ ∪ {∞}`. -/
def costBeq : Cost → Cost → Bool
  | .finite a, .finite b => a == b
  | .inf, .inf => true
  | _, _ => false

private theorem costBeq_iff (c1 c2 : Cost) : costBeq c1 c2 = true ↔ c1 = c2 := by
  cases c1 with
  | finite a =>
    cases c2 with
    | finite b =>
      simp only [costBeq]
      constructor
      · intro h; exact congrArg Cost.finite (Nat.eq_of_beq_eq_true h)
      · intro h; rw [Cost.finite.inj h]; exact Nat.beq_refl b
    | inf => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | inf =>
    cases c2 with
    | finite _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | inf => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Valid partial extended-cost weighted bisimulation preserving goals `G`,
    action domain (`T s1 a = none ↔ T s2 a = none`), defined-action extended weights
    (`(T s1 a).isSome = true → w s1 a = w s2 a`), and partial transitions `OptionRel R (T s1 a) (T s2 a)`. -/
def IsWeightedBisim {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (R : Fin n → Fin n → Prop) : Prop :=
  ∀ s1 s2 : Fin n, R s1 s2 →
    G s1 = G s2 ∧
    (∀ a : Fin m, (T s1 a).isSome = true → w s1 a = w s2 a) ∧
    (∀ a : Fin m, OptionRel R (T s1 a) (T s2 a))

/-- `k`-step Moore top-down coinductive bisimulation equivalence predicate
    for partial transitions `Option (Fin n)` and extended weights `Cost` guarded by `dom(T)`. -/
def bisimEq {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost) :
    Nat → Fin n → Fin n → Bool
  | 0, s1, s2 =>
    (G s1 == G s2) &&
      (List.finRange m).all (fun a =>
        ((T s1 a).isSome == (T s2 a).isSome) &&
          (!(T s1 a).isSome || costBeq (w s1 a) (w s2 a)))
  | k + 1, s1, s2 =>
    bisimEq T G w k s1 s2 &&
      (List.finRange m).all (fun a => optionBisimEq (bisimEq T G w k) (T s1 a) (T s2 a))

/-- Canonical minimum-index representative of `s` under Boolean equivalence `eq`. -/
private def firstMatchIdx {n : Nat} (eq : Fin n → Fin n → Bool) (s : Fin n) : List (Fin n) → Nat
  | [] => s.val
  | j :: rest => if eq s j then j.val else firstMatchIdx eq s rest

/-- Canonical quotient map induced by `k`-step Moore top-down coinductive refinement. -/
def bisimPart {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) (s : Fin n) : Nat :=
  firstMatchIdx (bisimEq T G w k) s (List.finRange n)

/-- Moore top-down coinductive coarsest weighted bisimulation quotient on `Fin n`
    (runs `n - 1` top-down refinement rounds over partial `T` and extended `Cost` weights). -/
def coinductiveBisim {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (s : Fin n) : Nat :=
  bisimPart T G w (n - 1) s

/-- Partial action-word rollout returning terminal state and accumulated extended cost `Cost`,
    or `none` if any action in the word lies outside `dom(T)`. -/
def execPartialWord {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (w : Fin n → Fin m → Cost) :
    Fin n → List (Fin m) → Option (Fin n × Cost)
  | s, [] => some (s, Cost.finite 0)
  | s, a :: rest =>
    match T s a with
    | none => none
    | some s' =>
      match execPartialWord T w s' rest with
      | none => none
      | some (sEnd, cRest) => some (sEnd, Cost.add (w s a) cRest)

private theorem bool_eq_refl_local (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem optionBisimEq_refl {n : Nat} (eq : Fin n → Fin n → Bool)
    (hRefl : ∀ s, eq s s = true) (o : Option (Fin n)) :
    optionBisimEq eq o o = true := by
  cases o with
  | none => rfl
  | some s => exact hRefl s

private theorem optionBisimEq_symm {n : Nat} (eq : Fin n → Fin n → Bool)
    (hSymm : ∀ {x y}, eq x y = true → eq y x = true)
    {o1 o2 : Option (Fin n)} (h : optionBisimEq eq o1 o2 = true) :
    optionBisimEq eq o2 o1 = true := by
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some _ => cases h
  | some x =>
    cases o2 with
    | none => cases h
    | some y => exact hSymm h

private theorem optionBisimEq_trans {n : Nat} (eq : Fin n → Fin n → Bool)
    (hTrans : ∀ {x y z}, eq x y = true → eq y z = true → eq x z = true)
    {o1 o2 o3 : Option (Fin n)}
    (h12 : optionBisimEq eq o1 o2 = true) (h23 : optionBisimEq eq o2 o3 = true) :
    optionBisimEq eq o1 o3 = true := by
  cases o1 with
  | none =>
    cases o2 with
    | none =>
      cases o3 with
      | none => rfl
      | some _ => cases h23
    | some _ => cases h12
  | some x =>
    cases o2 with
    | none => cases h12
    | some y =>
      cases o3 with
      | none => cases h23
      | some z => exact hTrans h12 h23

private theorem bisimEq_refl {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) (s : Fin n) :
    bisimEq T G w k s s = true := by
  induction k generalizing s with
  | zero =>
    unfold bisimEq
    rw [Bool.and_eq_true_iff]
    refine ⟨bool_eq_refl_local (G s), ?_⟩
    rw [List.all_eq_true]
    intro a _
    rw [Bool.and_eq_true_iff]
    refine ⟨bool_eq_refl_local _, ?_⟩
    rw [(costBeq_iff _ _).mpr rfl]
    exact Bool.or_true _
  | succ j ih =>
    unfold bisimEq
    rw [Bool.and_eq_true_iff]
    refine ⟨ih s, ?_⟩
    rw [List.all_eq_true]
    intro a _
    exact optionBisimEq_refl (bisimEq T G w j) ih (T s a)

private theorem bisimEq_symm {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) {s1 s2 : Fin n} (h : bisimEq T G w k s1 s2 = true) :
    bisimEq T G w k s2 s1 = true := by
  induction k generalizing s1 s2 with
  | zero =>
    unfold bisimEq at h ⊢
    rcases Bool.and_eq_true_iff.mp h with ⟨hG, hW⟩
    rw [Bool.and_eq_true_iff]
    refine ⟨?_, ?_⟩
    · have hEq : G s1 = G s2 := beq_iff_eq.mp hG
      rw [hEq]
      exact bool_eq_refl_local (G s2)
    · rw [List.all_eq_true] at hW ⊢
      intro a ha
      rcases Bool.and_eq_true_iff.mp (hW a ha) with ⟨hDom, hCost⟩
      have hDEq : (T s1 a).isSome = (T s2 a).isSome := beq_iff_eq.mp hDom
      rw [Bool.and_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rw [hDEq]
        exact bool_eq_refl_local _
      · rw [← hDEq]
        cases hIs : (T s1 a).isSome with
        | false => rfl
        | true =>
          rw [hIs] at hCost
          have hEq : w s1 a = w s2 a := (costBeq_iff _ _).mp hCost
          rw [hEq, (costBeq_iff _ _).mpr rfl]
          rfl
  | succ j ih =>
    unfold bisimEq at h ⊢
    rcases Bool.and_eq_true_iff.mp h with ⟨hPrev, hAll⟩
    rw [Bool.and_eq_true_iff]
    refine ⟨ih hPrev, ?_⟩
    rw [List.all_eq_true] at hAll ⊢
    intro a ha
    exact optionBisimEq_symm (bisimEq T G w j) (fun h' => ih h') (hAll a ha)

private theorem bisimEq_trans {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) {s1 s2 s3 : Fin n}
    (h12 : bisimEq T G w k s1 s2 = true) (h23 : bisimEq T G w k s2 s3 = true) :
    bisimEq T G w k s1 s3 = true := by
  induction k generalizing s1 s2 s3 with
  | zero =>
    unfold bisimEq at h12 h23 ⊢
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hG12, hW12⟩
    rcases Bool.and_eq_true_iff.mp h23 with ⟨hG23, hW23⟩
    rw [Bool.and_eq_true_iff]
    refine ⟨?_, ?_⟩
    · have h1 : G s1 = G s2 := beq_iff_eq.mp hG12
      have h2 : G s2 = G s3 := beq_iff_eq.mp hG23
      rw [h1, h2]
      exact bool_eq_refl_local (G s3)
    · rw [List.all_eq_true] at hW12 hW23 ⊢
      intro a ha
      rcases Bool.and_eq_true_iff.mp (hW12 a ha) with ⟨hD12, hC12⟩
      rcases Bool.and_eq_true_iff.mp (hW23 a ha) with ⟨hD23, hC23⟩
      have h1 : (T s1 a).isSome = (T s2 a).isSome := beq_iff_eq.mp hD12
      have h2 : (T s2 a).isSome = (T s3 a).isSome := beq_iff_eq.mp hD23
      rw [Bool.and_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rw [h1, h2]
        exact bool_eq_refl_local _
      · cases hIs : (T s1 a).isSome with
        | false => rfl
        | true =>
          have hIs2 : (T s2 a).isSome = true := h1.symm.trans hIs
          rw [hIs] at hC12
          rw [hIs2] at hC23
          have hc1 : w s1 a = w s2 a := (costBeq_iff _ _).mp hC12
          have hc2 : w s2 a = w s3 a := (costBeq_iff _ _).mp hC23
          rw [hc1, hc2, (costBeq_iff _ _).mpr rfl]
          rfl
  | succ j ih =>
    unfold bisimEq at h12 h23 ⊢
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hP12, hA12⟩
    rcases Bool.and_eq_true_iff.mp h23 with ⟨hP23, hA23⟩
    rw [Bool.and_eq_true_iff]
    refine ⟨ih hP12 hP23, ?_⟩
    rw [List.all_eq_true] at hA12 hA23 ⊢
    intro a ha
    exact optionBisimEq_trans (bisimEq T G w j) (fun h1 h2 => ih h1 h2) (hA12 a ha) (hA23 a ha)

private theorem bisimEq_mono {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) {s1 s2 : Fin n} (h : bisimEq T G w (k + 1) s1 s2 = true) :
    bisimEq T G w k s1 s2 = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem firstMatchIdx_congr {n : Nat} (eq : Fin n → Fin n → Bool)
    (s1 s2 : Fin n) (l : List (Fin n))
    (hSame : ∀ j, j ∈ l → eq s1 j = eq s2 j)
    (hHit : ∃ j, j ∈ l ∧ eq s1 j = true) :
    firstMatchIdx eq s1 l = firstMatchIdx eq s2 l := by
  induction l with
  | nil =>
    rcases hHit with ⟨_, hj, _⟩
    cases hj
  | cons j rest ih =>
    dsimp only [firstMatchIdx]
    have hEqJ := hSame j (List.Mem.head rest)
    rw [hEqJ]
    cases h2 : eq s2 j with
    | true => rfl
    | false =>
      have hHitRest : ∃ j', j' ∈ rest ∧ eq s1 j' = true := by
        rcases hHit with ⟨j', hj'In, hj'T⟩
        cases hj'In with
        | head =>
          rw [hEqJ, h2] at hj'T
          cases hj'T
        | tail _ hIn => exact ⟨j', hIn, hj'T⟩
      exact ih (fun j' hj' => hSame j' (List.Mem.tail j hj')) hHitRest

private theorem firstMatchIdx_mem_match {n : Nat} (eq : Fin n → Fin n → Bool)
    (s : Fin n) (l : List (Fin n)) (hHit : ∃ j, j ∈ l ∧ eq s j = true) :
    ∃ j, j ∈ l ∧ j.val = firstMatchIdx eq s l ∧ eq s j = true := by
  induction l with
  | nil =>
    rcases hHit with ⟨_, hj, _⟩
    cases hj
  | cons j rest ih =>
    dsimp only [firstMatchIdx]
    cases hj : eq s j with
    | true => exact ⟨j, List.Mem.head rest, rfl, hj⟩
    | false =>
      have hHitRest : ∃ j', j' ∈ rest ∧ eq s j' = true := by
        rcases hHit with ⟨j', hj'In, hj'T⟩
        cases hj'In with
        | head =>
          rw [hj] at hj'T
          cases hj'T
        | tail _ hIn => exact ⟨j', hIn, hj'T⟩
      rcases ih hHitRest with ⟨j', hj'In, hj'Val, hj'T⟩
      exact ⟨j', List.Mem.tail j hj'In, hj'Val, hj'T⟩

private theorem bisimPart_eq_iff {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) (s1 s2 : Fin n) :
    bisimPart T G w k s1 = bisimPart T G w k s2 ↔ bisimEq T G w k s1 s2 = true := by
  unfold bisimPart
  constructor
  · intro hPart
    rcases firstMatchIdx_mem_match (bisimEq T G w k) s1 (List.finRange n)
        ⟨s1, List.mem_finRange s1, bisimEq_refl T G w k s1⟩ with ⟨j1, _, hj1Val, hj1Eq⟩
    rcases firstMatchIdx_mem_match (bisimEq T G w k) s2 (List.finRange n)
        ⟨s2, List.mem_finRange s2, bisimEq_refl T G w k s2⟩ with ⟨j2, _, hj2Val, hj2Eq⟩
    have hValEq : j1.val = j2.val := hj1Val.trans (hPart.trans hj2Val.symm)
    have hjEq : j1 = j2 := Fin.ext hValEq
    subst hjEq
    exact bisimEq_trans T G w k hj1Eq (bisimEq_symm T G w k hj2Eq)
  · intro hEq
    apply firstMatchIdx_congr (bisimEq T G w k) s1 s2 (List.finRange n)
    · intro j _
      cases h1 : bisimEq T G w k s1 j with
      | true =>
        exact (bisimEq_trans T G w k (bisimEq_symm T G w k hEq) h1).symm
      | false =>
        cases h2 : bisimEq T G w k s2 j with
        | false => rfl
        | true =>
          have hT := bisimEq_trans T G w k hEq h2
          rw [h1] at hT
          cases hT
    · exact ⟨s1, List.mem_finRange s1, bisimEq_refl T G w k s1⟩

private def eraseOpt {α : Type} [DecidableEq α] (target : Option α) : List (Option α) → List (Option α)
  | [] => []
  | y :: ys => if y = target then ys else y :: eraseOpt target ys

private theorem mem_eraseOpt_of_ne {α : Type} [DecidableEq α]
    {y t : Option α} {l : List (Option α)} (hne : y ≠ t) (hy : y ∈ l) :
    y ∈ eraseOpt t l := by
  induction l with
  | nil => cases hy
  | cons z zs ihz =>
    dsimp only [eraseOpt]
    by_cases hzt : z = t
    · simp only [hzt, ↓reduceIte]
      cases hy with
      | head => exact False.elim (hne hzt)
      | tail _ hRest => exact hRest
    · simp only [hzt, ↓reduceIte]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hRest => exact List.Mem.tail z (ihz hRest)

private theorem length_eraseOpt_of_mem {α : Type} [DecidableEq α]
    {t : Option α} {l : List (Option α)} (ht : t ∈ l) :
    (eraseOpt t l).length + 1 = l.length := by
  induction l with
  | nil => cases ht
  | cons z zs ihz =>
    dsimp only [eraseOpt]
    by_cases hzt : z = t
    · simp only [hzt, ↓reduceIte]
      rfl
    · simp only [hzt, ↓reduceIte]
      cases ht with
      | head => exact False.elim (hzt rfl)
      | tail _ hRest =>
        show (eraseOpt t zs).length + 1 + 1 = zs.length + 1
        exact congrArg Nat.succ (ihz hRest)

private theorem classCount_le_of_refines {n : Nat} {α β : Type} [DecidableEq α] [DecidableEq β]
    (φFine : Fin n → β) (φCoarse : Fin n → α)
    (hRef : ∀ s1 s2 : Fin n, φFine s1 = φFine s2 → φCoarse s1 = φCoarse s2) :
    classCount φCoarse ≤ classCount φFine := by
  let findPre : β → List (Fin n) → Option α := fun b l =>
    match l.find? (fun s => decide (φFine s = b)) with
    | some s => some (φCoarse s)
    | none => none
  have hSub : ∀ a, a ∈ dedup ((List.finRange n).map φCoarse) →
      ∃ b, b ∈ dedup ((List.finRange n).map φFine) ∧ findPre b (List.finRange n) = some a := by
    intro a ha
    have hInMap : a ∈ (List.finRange n).map φCoarse := by
      have hMem : ∀ l : List α, a ∈ dedup l → a ∈ l := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h
          dsimp only [dedup] at h
          by_cases hIn : x ∈ dedup xs
          · simp only [hIn, ↓reduceIte] at h
            exact List.Mem.tail x (ih h)
          · simp only [hIn, ↓reduceIte] at h
            cases h with
            | head => exact List.Mem.head xs
            | tail _ hRest => exact List.Mem.tail x (ih hRest)
      exact hMem _ ha
    rcases List.mem_map.mp hInMap with ⟨s, _, rfl⟩
    have hMemDedup : ∀ {γ : Type} [DecidableEq γ] (x : γ) (l : List γ), x ∈ l → x ∈ dedup l := by
      intro γ _ x l
      induction l with
      | nil => intro h; cases h
      | cons y ys ih =>
        intro h
        dsimp only [dedup]
        by_cases hIn : y ∈ dedup ys
        · simp only [hIn, ↓reduceIte]
          cases h with
          | head => exact hIn
          | tail _ hRest => exact ih hRest
        · simp only [hIn, ↓reduceIte]
          cases h with
          | head => exact List.Mem.head _
          | tail _ hRest => exact List.Mem.tail y (ih hRest)
    refine ⟨φFine s, hMemDedup (φFine s) _ (List.mem_map_of_mem (List.mem_finRange s)), ?_⟩
    dsimp only [findPre]
    cases hFind : (List.finRange n).find? (fun s' => decide (φFine s' = φFine s)) with
    | none =>
      have hF := List.find?_eq_none.mp hFind s (List.mem_finRange s)
      have hDec : decide (φFine s = φFine s) = true := decide_eq_true rfl
      rw [hDec] at hF
      exact False.elim (hF rfl)
    | some s' =>
      have hSome := List.find?_some (p := fun s' => decide (φFine s' = φFine s)) hFind
      have hEq : φFine s' = φFine s := of_decide_eq_true hSome
      exact congrArg some (hRef s' s hEq)
  let uCoarse := dedup ((List.finRange n).map φCoarse)
  let uFine := dedup ((List.finRange n).map φFine)
  let mapped := uFine.map (fun b => findPre b (List.finRange n))
  have hSubsetOpt : ∀ a, a ∈ uCoarse → some a ∈ mapped := by
    intro a ha
    rcases hSub a ha with ⟨b, hbIn, hbEq⟩
    exact List.mem_map.mpr ⟨b, hbIn, hbEq⟩
  have hErase : ∀ (l1 : List α) (l2 : List (Option α)),
      l1.Nodup → (∀ x, x ∈ l1 → some x ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro l2 hnd hIn
      have hPair := List.nodup_cons.mp hnd
      have hxIn : some x ∈ l2 := hIn x (List.Mem.head xs)
      have hSubRest : ∀ y, y ∈ xs → some y ∈ eraseOpt (some x) l2 := by
        intro y hy
        have hne : some y ≠ some x := fun hEq => hPair.1 ((Option.some.inj hEq) ▸ hy)
        exact mem_eraseOpt_of_ne hne (hIn y (List.Mem.tail x hy))
      have hLe := ih (eraseOpt (some x) l2) hPair.2 hSubRest
      rw [← length_eraseOpt_of_mem hxIn]
      exact Nat.succ_le_succ hLe
  have hNodupDedup : ∀ l : List α, (dedup l).Nodup := by
    intro l
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      dsimp only [dedup]
      by_cases hIn : x ∈ dedup xs
      · simp only [hIn, ↓reduceIte]
        exact ih
      · simp only [hIn, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨hIn, ih⟩
  have hRes := hErase uCoarse mapped (hNodupDedup _) hSubsetOpt
  rw [List.length_map] at hRes
  exact hRes

private theorem bisimPart_strict_count_of_split {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) (s1 s2 : Fin n)
    (hAlias : bisimEq T G w k s1 s2 = true)
    (hSplit : bisimEq T G w (k + 1) s1 s2 = false) :
    classCount (bisimPart T G w k) < classCount (bisimPart T G w (k + 1)) := by
  let c : Fin n → Bool := fun s => bisimEq T G w (k + 1) s1 s
  have hAliasPart : bisimPart T G w k s1 = bisimPart T G w k s2 :=
    (bisimPart_eq_iff T G w k s1 s2).mpr hAlias
  have hc1 : c s1 = true := bisimEq_refl T G w (k + 1) s1
  have hc2 : c s2 = false := hSplit
  have hLt := splitMap_strictly_refines (bisimPart T G w k) c s1 s2 hAliasPart hc1 hc2
  have hRef : ∀ x y : Fin n,
      bisimPart T G w (k + 1) x = bisimPart T G w (k + 1) y →
      splitMap (bisimPart T G w k) c x = splitMap (bisimPart T G w k) c y := by
    intro x y hxy
    have hEqNext : bisimEq T G w (k + 1) x y = true :=
      (bisimPart_eq_iff T G w (k + 1) x y).mp hxy
    have hEqPrev : bisimPart T G w k x = bisimPart T G w k y :=
      (bisimPart_eq_iff T G w k x y).mpr (bisimEq_mono T G w k hEqNext)
    have hC : c x = c y := by
      dsimp only [c]
      cases h1 : bisimEq T G w (k + 1) s1 x with
      | true => exact (bisimEq_trans T G w (k + 1) h1 hEqNext).symm
      | false =>
        cases h2 : bisimEq T G w (k + 1) s1 y with
        | false => rfl
        | true =>
          have hT := bisimEq_trans T G w (k + 1) h2 (bisimEq_symm T G w (k + 1) hEqNext)
          rw [h1] at hT
          cases hT
    exact Prod.ext hEqPrev hC
  exact Nat.lt_of_lt_of_le hLt (classCount_le_of_refines (bisimPart T G w (k + 1)) (splitMap (bisimPart T G w k) c) hRef)

private theorem bisimEq_stable_after_fixpoint {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (k : Nat) (hFix : ∀ s1 s2 : Fin n, bisimEq T G w (k + 1) s1 s2 = bisimEq T G w k s1 s2) :
    ∀ d : Nat, ∀ s1 s2 : Fin n, bisimEq T G w (k + d) s1 s2 = bisimEq T G w k s1 s2 := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro s1 s2
    change bisimEq T G w (k + j + 1) s1 s2 = bisimEq T G w k s1 s2
    have hUnfold : bisimEq T G w (k + j + 1) s1 s2 =
        (bisimEq T G w (k + j) s1 s2 &&
          (List.finRange m).all (fun a => optionBisimEq (bisimEq T G w (k + j)) (T s1 a) (T s2 a))) := rfl
    rw [hUnfold]
    have h1 : bisimEq T G w (k + j) s1 s2 = bisimEq T G w k s1 s2 := ih s1 s2
    have hAll : (List.finRange m).all (fun a => optionBisimEq (bisimEq T G w (k + j)) (T s1 a) (T s2 a)) =
        (List.finRange m).all (fun a => optionBisimEq (bisimEq T G w k) (T s1 a) (T s2 a)) := by
      have hFun : (fun a => optionBisimEq (bisimEq T G w (k + j)) (T s1 a) (T s2 a)) =
          (fun a => optionBisimEq (bisimEq T G w k) (T s1 a) (T s2 a)) := by
        funext a
        cases h1a : T s1 a with
        | none => cases h2a : T s2 a <;> rfl
        | some t1 =>
          cases h2a : T s2 a with
          | none => rfl
          | some t2 => exact ih t1 t2
      rw [hFun]
    rw [h1, hAll]
    exact hFix s1 s2

private theorem bisimEq_has_split_or_fixpoint {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost) (k : Nat) :
    (∀ s1 s2 : Fin n, bisimEq T G w (k + 1) s1 s2 = bisimEq T G w k s1 s2) ∨
    (∃ s1 s2 : Fin n, bisimEq T G w k s1 s2 = true ∧ bisimEq T G w (k + 1) s1 s2 = false) := by
  let pairs := (List.finRange n).flatMap fun s1 => (List.finRange n).map fun s2 => (s1, s2)
  cases hFind : pairs.find? (fun p => bisimEq T G w k p.1 p.2 && !(bisimEq T G w (k + 1) p.1 p.2)) with
  | some p =>
    right
    rcases p with ⟨s1, s2⟩
    have hProp := List.find?_some hFind
    rcases Bool.and_eq_true_iff.mp hProp with ⟨h1, h2⟩
    refine ⟨s1, s2, h1, ?_⟩
    cases hNext : bisimEq T G w (k + 1) s1 s2 with
    | false => rfl
    | true =>
      rw [hNext] at h2
      cases h2
  | none =>
    left
    intro s1 s2
    have hIn : (s1, s2) ∈ pairs :=
      List.mem_flatMap.mpr ⟨s1, List.mem_finRange s1, List.mem_map.mpr ⟨s2, List.mem_finRange s2, rfl⟩⟩
    have hF := List.find?_eq_none.mp hFind (s1, s2) hIn
    cases hPrev : bisimEq T G w k s1 s2 with
    | false =>
      cases hNext : bisimEq T G w (k + 1) s1 s2 with
      | false => rfl
      | true =>
        have hBad := bisimEq_mono T G w k hNext
        rw [hPrev] at hBad
        cases hBad
    | true =>
      cases hNext : bisimEq T G w (k + 1) s1 s2 with
      | true => rfl
      | false =>
        rw [hPrev, hNext] at hF
        exact False.elim (hF rfl)

private theorem bisimEq_reaches_fixpoint {n m : Nat} (hn : 0 < n)
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost) :
    ∀ s1 s2 : Fin n, bisimEq T G w n s1 s2 = bisimEq T G w (n - 1) s1 s2 := by
  have hStepOrFix : ∀ k : Nat,
      (∀ s1 s2 : Fin n, bisimEq T G w (k + 1) s1 s2 = bisimEq T G w k s1 s2) ∨
      classCount (bisimPart T G w 0) + (k + 1) ≤ classCount (bisimPart T G w (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rcases bisimEq_has_split_or_fixpoint T G w 0 with hFix | ⟨s1, s2, h1, h2⟩
      · exact Or.inl hFix
      · exact Or.inr (bisimPart_strict_count_of_split T G w 0 s1 s2 h1 h2)
    | succ j ih =>
      rcases ih with hFixJ | hCountJ
      · left
        intro s1 s2
        have hStab1 := bisimEq_stable_after_fixpoint T G w j hFixJ 2 s1 s2
        have hStab2 := bisimEq_stable_after_fixpoint T G w j hFixJ 1 s1 s2
        exact hStab1.trans hStab2.symm
      · rcases bisimEq_has_split_or_fixpoint T G w (j + 1) with hFix | ⟨s1, s2, h1, h2⟩
        · exact Or.inl hFix
        · right
          have hLt := bisimPart_strict_count_of_split T G w (j + 1) s1 s2 h1 h2
          omega
  rcases hStepOrFix (n - 1) with hFix | hTooBig
  · have hEqN : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hEqN] at hFix
    exact hFix
  · have hPos : 1 ≤ classCount (bisimPart T G w 0) := by
      unfold classCount
      have hMem : bisimPart T G w 0 ⟨0, hn⟩ ∈ dedup ((List.finRange n).map (bisimPart T G w 0)) := by
        have hM : ∀ {γ : Type} [DecidableEq γ] (x : γ) (l : List γ), x ∈ l → x ∈ dedup l := by
          intro γ _ x l
          induction l with
          | nil => intro h; cases h
          | cons y ys ih =>
            intro h
            dsimp only [dedup]
            by_cases hIn : y ∈ dedup ys
            · simp only [hIn, ↓reduceIte]
              cases h with
              | head => exact hIn
              | tail _ hRest => exact ih hRest
            · simp only [hIn, ↓reduceIte]
              cases h with
              | head => exact List.Mem.head _
              | tail _ hRest => exact List.Mem.tail y (ih hRest)
        exact hM _ _ (List.mem_map_of_mem (List.mem_finRange ⟨0, hn⟩))
      exact List.length_pos_of_mem hMem
    have hMax : classCount (bisimPart T G w ((n - 1) + 1)) ≤ n := classCount_le_card _
    omega

private theorem bisim_contained_in_bisimEq {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (R : Fin n → Fin n → Prop) (hBisim : IsWeightedBisim T G w R) :
    ∀ (k : Nat) (s1 s2 : Fin n), R s1 s2 → bisimEq T G w k s1 s2 = true := by
  intro k
  induction k with
  | zero =>
    intro s1 s2 hR
    rcases hBisim s1 s2 hR with ⟨hG, hW, hT⟩
    unfold bisimEq
    rw [Bool.and_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rw [hG]
      exact bool_eq_refl_local (G s2)
    · rw [List.all_eq_true]
      intro a _
      rw [Bool.and_eq_true_iff]
      have hOpt := hT a
      cases h1 : T s1 a with
      | none =>
        cases h2 : T s2 a with
        | none => exact ⟨rfl, rfl⟩
        | some _ => rw [h1, h2] at hOpt; exact False.elim hOpt
      | some _ =>
        cases h2 : T s2 a with
        | none => rw [h1, h2] at hOpt; exact False.elim hOpt
        | some _ =>
          have hWEq : w s1 a = w s2 a := hW a (by rw [h1]; rfl)
          refine ⟨rfl, ?_⟩
          rw [(costBeq_iff _ _).mpr hWEq]
          rfl
  | succ j ih =>
    intro s1 s2 hR
    rcases hBisim s1 s2 hR with ⟨_, _, hT⟩
    unfold bisimEq
    rw [Bool.and_eq_true_iff]
    refine ⟨ih s1 s2 hR, ?_⟩
    rw [List.all_eq_true]
    intro a _
    have hOpt := hT a
    cases h1 : T s1 a with
    | none =>
      cases h2 : T s2 a with
      | none => rfl
      | some _ => rw [h1, h2] at hOpt; exact False.elim hOpt
    | some t1 =>
      cases h2 : T s2 a with
      | none => rw [h1, h2] at hOpt; exact False.elim hOpt
      | some t2 =>
        rw [h1, h2] at hOpt
        exact ih t1 t2 hOpt

private theorem weightedBisim_preserves_execPartialWord {n m : Nat}
    (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost)
    (R : Fin n → Fin n → Prop) (hBisim : IsWeightedBisim T G w R) :
    ∀ (word : List (Fin m)) (s1 s2 : Fin n), R s1 s2 →
      OptionRel (fun p1 p2 => R p1.1 p2.1 ∧ G p1.1 = G p2.1 ∧ p1.2 = p2.2)
        (execPartialWord T w s1 word) (execPartialWord T w s2 word) := by
  intro word
  induction word with
  | nil =>
    intro s1 s2 hR
    exact ⟨hR, (hBisim s1 s2 hR).1, rfl⟩
  | cons a rest ih =>
    intro s1 s2 hR
    rcases hBisim s1 s2 hR with ⟨_, hW, hT⟩
    have hOpt := hT a
    dsimp only [execPartialWord]
    cases h1 : T s1 a with
    | none =>
      cases h2 : T s2 a with
      | none => trivial
      | some _ => rw [h1, h2] at hOpt; exact False.elim hOpt
    | some t1 =>
      cases h2 : T s2 a with
      | none => rw [h1, h2] at hOpt; exact False.elim hOpt
      | some t2 =>
        rw [h1, h2] at hOpt
        dsimp only
        have hRest := ih t1 t2 hOpt
        cases hr1 : execPartialWord T w t1 rest with
        | none =>
          cases hr2 : execPartialWord T w t2 rest with
          | none => trivial
          | some _ => rw [hr1, hr2] at hRest; exact False.elim hRest
        | some p1 =>
          cases hr2 : execPartialWord T w t2 rest with
          | none => rw [hr1, hr2] at hRest; exact False.elim hRest
          | some p2 =>
            rw [hr1, hr2] at hRest
            rcases hRest with ⟨hREnd, hGEnd, hCEnd⟩
            refine ⟨hREnd, hGEnd, ?_⟩
            dsimp only
            rw [hW a (by rw [h1]; rfl), hCEnd]

/-- 4-State Paired 2-Cycle Partial Transition System (`0 ↔ 1`, `2 ↔ 3`, single defined action `Fin 1`). -/
def pairedCycleT (s : Fin 4) (_ : Fin 1) : Option (Fin 4) :=
  match s.val with
  | 0 => some ⟨1, by decide⟩
  | 1 => some ⟨0, by decide⟩
  | 2 => some ⟨3, by decide⟩
  | _ => some ⟨2, by decide⟩

/-- Goal predicate on the 4-state paired 2-cycle (`G 0 = G 2 = false`, `G 1 = G 3 = true`). -/
def pairedCycleG (s : Fin 4) : Bool :=
  s.val == 1 || s.val == 3

/-- Unit extended action costs `Cost.finite 1` on the 4-state paired 2-cycle. -/
def pairedCycleW (_ : Fin 4) (_ : Fin 1) : Cost := Cost.finite 1

/-- 2-state undefined-action witness (`T _ 0 = none`, `G ≡ true`, distinct dummy weights `w 0 0 = 1 ≠ 2 = w 1 0`). -/
def undefActionT (_ : Fin 2) (_ : Fin 1) : Option (Fin 2) := none

/-- Goal predicate for the 2-state undefined-action witness (`G 0 = G 1 = true`). -/
def undefActionG (_ : Fin 2) : Bool := true

/-- Distinct dummy weights outside `dom(T)` (`w 0 0 = 1`, `w 1 0 = 2`). -/
def undefActionW (s : Fin 2) (_ : Fin 1) : Cost :=
  if s.val = 0 then Cost.finite 1 else Cost.finite 2

/-- Moore Top-Down Coinductive Coarsest Bisimulation & 4-State Paired 2-Cycle Separation Theorem:
1. Soundness over partial `Option (Fin n)` and extended `Cost`: for every nonempty finite partial weighted system `(T, G, w)`, `coinductiveBisim T G w` induces a valid `IsWeightedBisim` preserving goals `G`, action domains `dom(T)`, defined-action extended costs `w : Cost` (guarded by `(T s1 a).isSome = true`), and partial transitions.
2. Maximality (Greatest Fixed Point): EVERY valid partial extended-cost bisimulation `R` is contained in `coinductiveBisim T G w` (`R s1 s2 → coinductiveBisim s1 = coinductiveBisim s2`).
3. Exact Distance & Goal Preservation: any two bisimilar states (`coinductiveBisim s1 = coinductiveBisim s2`) have identical domain validity, identical terminal goal status, and identical accumulated extended cost `Cost` across EVERY action word `word : List (Fin m)`.
4. 4-State Paired 2-Cycle Witness: local pairwise 1-step merge on the singleton partition `id : Fin 4 → Fin 4` fails for EVERY distinct pair `(s1, s2)` (stalling at `4` classes), whereas Moore top-down coinductive partition refinement (`coinductiveBisim`) collapses to the exact minimal `2` classes (`2 < 4`).
5. Undefined-Action Weight Guard Witness: 2 states with `T _ 0 = none` and distinct dummy weights `w 0 0 = 1 ≠ 2 = w 1 0` collapse to `1` equivalence class because weights outside `dom(T)` do not split bisimilar states. -/
theorem coinductive_moore_coarsest_bisimulation :
    (∀ {n m : Nat}, 0 < n →
      ∀ (T : Fin n → Fin m → Option (Fin n)) (G : Fin n → Bool) (w : Fin n → Fin m → Cost),
      IsWeightedBisim T G w (fun s1 s2 => coinductiveBisim T G w s1 = coinductiveBisim T G w s2) ∧
      (∀ R : Fin n → Fin n → Prop, IsWeightedBisim T G w R →
        ∀ s1 s2 : Fin n, R s1 s2 → coinductiveBisim T G w s1 = coinductiveBisim T G w s2) ∧
      (∀ (word : List (Fin m)) (s1 s2 : Fin n),
        coinductiveBisim T G w s1 = coinductiveBisim T G w s2 →
        OptionRel (fun p1 p2 =>
            coinductiveBisim T G w p1.1 = coinductiveBisim T G w p2.1 ∧
            G p1.1 = G p2.1 ∧ p1.2 = p2.2)
          (execPartialWord T w s1 word) (execPartialWord T w s2 word))) ∧
    (∀ s1 s2 : Fin 4, s1 ≠ s2 →
      ¬ (pairedCycleG s1 = pairedCycleG s2 ∧
         Option.map (mergeClass s1 s2) (pairedCycleT s1 ⟨0, by decide⟩) =
           Option.map (mergeClass s1 s2) (pairedCycleT s2 ⟨0, by decide⟩))) ∧
    classCount (id : Fin 4 → Fin 4) = 4 ∧
    classCount (coinductiveBisim pairedCycleT pairedCycleG pairedCycleW) = 2 ∧
    classCount (coinductiveBisim pairedCycleT pairedCycleG pairedCycleW) < classCount (id : Fin 4 → Fin 4) ∧
    (undefActionW ⟨0, by decide⟩ ⟨0, by decide⟩ = Cost.finite 1 ∧
     undefActionW ⟨1, by decide⟩ ⟨0, by decide⟩ = Cost.finite 2 ∧
     undefActionW ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ undefActionW ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
     (∀ s : Fin 2, undefActionT s ⟨0, by decide⟩ = none) ∧
     coinductiveBisim undefActionT undefActionG undefActionW ⟨0, by decide⟩ =
       coinductiveBisim undefActionT undefActionG undefActionW ⟨1, by decide⟩ ∧
     classCount (coinductiveBisim undefActionT undefActionG undefActionW) = 1) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_⟩
  · intro n m hn T G w
    have hSound : IsWeightedBisim T G w (fun s1 s2 => coinductiveBisim T G w s1 = coinductiveBisim T G w s2) := by
      intro s1 s2 hEq
      have hB : bisimEq T G w (n - 1) s1 s2 = true :=
        (bisimPart_eq_iff T G w (n - 1) s1 s2).mp hEq
      have hBNext : bisimEq T G w n s1 s2 = true := by
        rw [bisimEq_reaches_fixpoint hn T G w s1 s2]
        exact hB
      have hBase : ∀ k : Nat, bisimEq T G w k s1 s2 = true → bisimEq T G w 0 s1 s2 = true := by
        intro k
        induction k with
        | zero => exact id
        | succ j ih => intro h; exact ih (bisimEq_mono T G w j h)
      have h0 := hBase (n - 1) hB
      unfold bisimEq at h0
      rcases Bool.and_eq_true_iff.mp h0 with ⟨hG, hW⟩
      have hTrans : ∀ a : Fin m, optionBisimEq (bisimEq T G w (n - 1)) (T s1 a) (T s2 a) = true := by
        have hEqK : bisimEq T G w ((n - 1) + 1) s1 s2 = true := by
          have hCong := congrArg (fun k => bisimEq T G w k s1 s2) (Nat.sub_add_cancel hn)
          exact hCong.trans hBNext
        have hAll := (Bool.and_eq_true_iff.mp hEqK).2
        intro a
        exact List.all_eq_true.mp hAll a (List.mem_finRange a)
      refine ⟨beq_iff_eq.mp hG, ?_, ?_⟩
      · intro a hSome
        have hPair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hW a (List.mem_finRange a))
        have hCost := hPair.2
        rw [hSome] at hCost
        exact (costBeq_iff _ _).mp hCost
      · intro a
        have hTa := hTrans a
        cases h1 : T s1 a with
        | none =>
          cases h2 : T s2 a with
          | none => trivial
          | some _ => rw [h1, h2] at hTa; cases hTa
        | some t1 =>
          cases h2 : T s2 a with
          | none => rw [h1, h2] at hTa; cases hTa
          | some t2 =>
            rw [h1, h2] at hTa
            exact (bisimPart_eq_iff T G w (n - 1) t1 t2).mpr hTa
    refine ⟨hSound, ?_, weightedBisim_preserves_execPartialWord T G w _ hSound⟩
    intro R hBisim s1 s2 hR
    exact (bisimPart_eq_iff T G w (n - 1) s1 s2).mpr
      (bisim_contained_in_bisimEq T G w R hBisim (n - 1) s1 s2 hR)
  · intro s1 s2 hne hBad
    match s1, s2 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hne rfl
    | ⟨0, _⟩, ⟨1, _⟩ => cases hBad.1
    | ⟨0, _⟩, ⟨2, _⟩ => exact (by decide : ¬ (Option.map (mergeClass (⟨0, by decide⟩ : Fin 4) ⟨2, by decide⟩) (pairedCycleT ⟨0, by decide⟩ ⟨0, by decide⟩) = Option.map (mergeClass ⟨0, by decide⟩ ⟨2, by decide⟩) (pairedCycleT ⟨2, by decide⟩ ⟨0, by decide⟩))) hBad.2
    | ⟨0, _⟩, ⟨3, _⟩ => cases hBad.1
    | ⟨1, _⟩, ⟨0, _⟩ => cases hBad.1
    | ⟨1, _⟩, ⟨1, _⟩ => exact hne rfl
    | ⟨1, _⟩, ⟨2, _⟩ => cases hBad.1
    | ⟨1, _⟩, ⟨3, _⟩ => exact (by decide : ¬ (Option.map (mergeClass (⟨1, by decide⟩ : Fin 4) ⟨3, by decide⟩) (pairedCycleT ⟨1, by decide⟩ ⟨0, by decide⟩) = Option.map (mergeClass ⟨1, by decide⟩ ⟨3, by decide⟩) (pairedCycleT ⟨3, by decide⟩ ⟨0, by decide⟩))) hBad.2
    | ⟨2, _⟩, ⟨0, _⟩ => exact (by decide : ¬ (Option.map (mergeClass (⟨2, by decide⟩ : Fin 4) ⟨0, by decide⟩) (pairedCycleT ⟨2, by decide⟩ ⟨0, by decide⟩) = Option.map (mergeClass ⟨2, by decide⟩ ⟨0, by decide⟩) (pairedCycleT ⟨0, by decide⟩ ⟨0, by decide⟩))) hBad.2
    | ⟨2, _⟩, ⟨1, _⟩ => cases hBad.1
    | ⟨2, _⟩, ⟨2, _⟩ => exact hne rfl
    | ⟨2, _⟩, ⟨3, _⟩ => cases hBad.1
    | ⟨3, _⟩, ⟨0, _⟩ => cases hBad.1
    | ⟨3, _⟩, ⟨1, _⟩ => exact (by decide : ¬ (Option.map (mergeClass (⟨3, by decide⟩ : Fin 4) ⟨1, by decide⟩) (pairedCycleT ⟨3, by decide⟩ ⟨0, by decide⟩) = Option.map (mergeClass ⟨3, by decide⟩ ⟨1, by decide⟩) (pairedCycleT ⟨1, by decide⟩ ⟨0, by decide⟩))) hBad.2
    | ⟨3, _⟩, ⟨2, _⟩ => cases hBad.1
    | ⟨3, _⟩, ⟨3, _⟩ => exact hne rfl
  · refine ⟨rfl, rfl, by decide, ?_, rfl, by decide⟩
    intro s
    rfl

/-!
## 2. Exact-Integer E-Graph Congruence Closure and Minimum-Cost Extraction Soundness
-/

/-- Exact integer arithmetic AST (zero floating-point operations). -/
inductive IntExpr where
  | var (id : Nat) : IntExpr
  | const (v : Int) : IntExpr
  | neg (a : IntExpr) : IntExpr
  | add (a b : IntExpr) : IntExpr
  | mul (a b : IntExpr) : IntExpr
  deriving DecidableEq, Repr

/-- Exact integer semantics of `IntExpr` under environment `env : Nat → Int`. -/
def IntExpr.eval (env : Nat → Int) : IntExpr → Int
  | .var id => env id
  | .const v => v
  | .neg a => -(a.eval env)
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

/-- Syntactic execution cost of an `IntExpr` AST. -/
def IntExpr.cost : IntExpr → Nat
  | .var _ => 1
  | .const _ => 1
  | .neg a => 1 + a.cost
  | .add a b => 1 + a.cost + b.cost
  | .mul a b => 2 + a.cost + b.cost

/-- Exact integer ring rewrite rules (100% sound over `ℤ`). -/
inductive IntAlgRule : IntExpr → IntExpr → Prop where
  | add_zero_right (a : IntExpr) : IntAlgRule (.add a (.const 0)) a
  | add_zero_left (a : IntExpr) : IntAlgRule (.add (.const 0) a) a
  | mul_one_right (a : IntExpr) : IntAlgRule (.mul a (.const 1)) a
  | mul_one_left (a : IntExpr) : IntAlgRule (.mul (.const 1) a) a
  | mul_zero_right (a : IntExpr) : IntAlgRule (.mul a (.const 0)) (.const 0)
  | mul_zero_left (a : IntExpr) : IntAlgRule (.mul (.const 0) a) (.const 0)
  | add_comm (a b : IntExpr) : IntAlgRule (.add a b) (.add b a)
  | mul_comm (a b : IntExpr) : IntAlgRule (.mul a b) (.mul b a)
  | add_neg_self (a : IntExpr) : IntAlgRule (.add a (.neg a)) (.const 0)
  | neg_neg (a : IntExpr) : IntAlgRule (.neg (.neg a)) a
  | mul_add_distrib (a b c : IntExpr) :
      IntAlgRule (.mul a (.add b c)) (.add (.mul a b) (.mul a c))

/-- Inductive E-Graph equivalence and congruence closure generated by base rewrite relation `R`. -/
inductive EGraphEq (R : IntExpr → IntExpr → Prop) : IntExpr → IntExpr → Prop where
  | base {e1 e2 : IntExpr} (h : R e1 e2) : EGraphEq R e1 e2
  | refl (e : IntExpr) : EGraphEq R e e
  | symm {e1 e2 : IntExpr} (h : EGraphEq R e1 e2) : EGraphEq R e2 e1
  | trans {e1 e2 e3 : IntExpr} (h1 : EGraphEq R e1 e2) (h2 : EGraphEq R e2 e3) : EGraphEq R e1 e3
  | congNeg {a1 a2 : IntExpr} (h : EGraphEq R a1 a2) : EGraphEq R (.neg a1) (.neg a2)
  | congAdd {a1 a2 b1 b2 : IntExpr}
      (ha : EGraphEq R a1 a2) (hb : EGraphEq R b1 b2) : EGraphEq R (.add a1 b1) (.add a2 b2)
  | congMul {a1 a2 b1 b2 : IntExpr}
      (ha : EGraphEq R a1 a2) (hb : EGraphEq R b1 b2) : EGraphEq R (.mul a1 b1) (.mul a2 b2)

/-- Deterministic minimum-cost expression extractor over a finite e-class list. -/
def extractMinExpr : List IntExpr → Option IntExpr
  | [] => none
  | e :: rest =>
    match extractMinExpr rest with
    | none => some e
    | some best => if e.cost ≤ best.cost then some e else some best

private theorem intAlgRule_sound {e1 e2 : IntExpr} (h : IntAlgRule e1 e2) (env : Nat → Int) :
    e1.eval env = e2.eval env := by
  cases h with
  | add_zero_right => exact Int.add_zero _
  | add_zero_left => exact Int.zero_add _
  | mul_one_right => exact Int.mul_one _
  | mul_one_left => exact Int.one_mul _
  | mul_zero_right => exact Int.mul_zero _
  | mul_zero_left => exact Int.zero_mul _
  | add_comm => exact Int.add_comm _ _
  | mul_comm => exact Int.mul_comm _ _
  | add_neg_self => exact Int.add_right_neg _
  | neg_neg => exact Int.neg_neg _
  | mul_add_distrib => exact Int.mul_add _ _ _

private theorem egraphEq_sound {R : IntExpr → IntExpr → Prop}
    (hSound : ∀ a b, R a b → ∀ env, a.eval env = b.eval env)
    {e1 e2 : IntExpr} (h : EGraphEq R e1 e2) (env : Nat → Int) :
    e1.eval env = e2.eval env := by
  induction h with
  | base hr => exact hSound _ _ hr env
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congNeg _ ih => exact congrArg Neg.neg ih
  | congAdd _ _ iha ihb =>
    show IntExpr.eval env _ + IntExpr.eval env _ = IntExpr.eval env _ + IntExpr.eval env _
    rw [iha, ihb]
  | congMul _ _ iha ihb =>
    show IntExpr.eval env _ * IntExpr.eval env _ = IntExpr.eval env _ * IntExpr.eval env _
    rw [iha, ihb]

private theorem extractMinExpr_spec (cands : List IntExpr) (hne : cands ≠ []) :
    ∃ best, extractMinExpr cands = some best ∧
      best ∈ cands ∧
      (∀ e, e ∈ cands → best.cost ≤ e.cost) := by
  induction cands with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, rfl, List.Mem.head [], ?_⟩
      intro e he
      cases he with
      | head => exact Nat.le_refl x.cost
      | tail _ hNil => cases hNil
    | cons y ys =>
      rcases ih (by intro h; cases h) with ⟨b, hbEq, hbIn, hbMin⟩
      have hStep : extractMinExpr (x :: y :: ys) =
          match extractMinExpr (y :: ys) with
          | none => some x
          | some best => if x.cost ≤ best.cost then some x else some best := rfl
      rw [hStep, hbEq]
      by_cases hLe : x.cost ≤ b.cost
      · simp only [hLe, ↓reduceIte]
        refine ⟨x, rfl, List.Mem.head (y :: ys), ?_⟩
        intro e he
        cases he with
        | head => exact Nat.le_refl x.cost
        | tail _ hIn => exact Nat.le_trans hLe (hbMin e hIn)
      · simp only [hLe, ↓reduceIte]
        refine ⟨b, rfl, List.Mem.tail x hbIn, ?_⟩
        intro e he
        cases he with
        | head => exact Nat.le_of_lt (Nat.lt_of_not_ge hLe)
        | tail _ hIn => exact hbMin e hIn

/-- Exact-Integer E-Graph Congruence Closure & Extraction Soundness Theorem:
1. Every rewrite in `IntAlgRule` and its full congruence closure `EGraphEq R` preserves exact integer evaluation `eval env` for every environment `env : Nat → Int`.
2. Minimum-cost extraction `extractMinExpr` over any non-empty e-class containing `e0` returns a semantically identical expression `best` with `best.cost ≤ e0.cost` and globally minimum cost across the e-class.
3. Explicit strict shortcut witness reducing `mul (add (var 0) (const 0)) (const 0)` (cost `6`) to `const 0` (cost `1 < 6`). -/
theorem egraph_congruence_and_extraction_soundness :
    (∀ (R : IntExpr → IntExpr → Prop),
      (∀ a b, R a b → ∀ env, a.eval env = b.eval env) →
      ∀ e1 e2, EGraphEq R e1 e2 → ∀ env, e1.eval env = e2.eval env) ∧
    (∀ (R : IntExpr → IntExpr → Prop),
      (∀ a b, R a b → ∀ env, a.eval env = b.eval env) →
      ∀ (e0 : IntExpr) (eclass : List IntExpr),
        e0 ∈ eclass →
        (∀ e, e ∈ eclass → EGraphEq R e0 e) →
        ∃ best, extractMinExpr eclass = some best ∧
          best ∈ eclass ∧
          (∀ env, best.eval env = e0.eval env) ∧
          best.cost ≤ e0.cost ∧
          (∀ e, e ∈ eclass → best.cost ≤ e.cost)) ∧
    (let eStart : IntExpr := .mul (.add (.var 0) (.const 0)) (.const 0)
     let eEnd : IntExpr := .const 0
     EGraphEq IntAlgRule eStart eEnd ∧
     (∀ env, eStart.eval env = eEnd.eval env) ∧
     eEnd.cost = 1 ∧
     eStart.cost = 6 ∧
     eEnd.cost < eStart.cost) := by
  refine ⟨fun _ hS _ _ hEq env => egraphEq_sound hS hEq env, ?_, ?_⟩
  · intro R hSound e0 eclass he0 hAll
    have hne : eclass ≠ [] := by
      intro hNil
      rw [hNil] at he0
      cases he0
    rcases extractMinExpr_spec eclass hne with ⟨best, hbEq, hbIn, hbMin⟩
    refine ⟨best, hbEq, hbIn, ?_, hbMin e0 he0, hbMin⟩
    intro env
    exact (egraphEq_sound hSound (hAll best hbIn) env).symm
  · dsimp only
    have hEq : EGraphEq IntAlgRule (.mul (.add (.var 0) (.const 0)) (.const 0)) (.const 0) :=
      .trans
        (.congMul (.base (.add_zero_right (.var 0))) (.refl (.const 0)))
        (.base (.mul_zero_right (.var 0)))
    exact ⟨hEq, fun env => egraphEq_sound (fun _ _ h => intAlgRule_sound h) hEq env,
      rfl, rfl, by decide⟩

/-!
## 3. Adaptive Query Decision-Tree No-Free-Lunch Conservation
-/

/-- Length-indexed Boolean bitstring representing an arbitrary target function `Fin n → Bool`. -/
inductive BitString : Nat → Type where
  | nil : BitString 0
  | cons {n : Nat} (b : Bool) (rest : BitString n) : BitString (n + 1)

/-- Query coordinate `i : Fin n` of a `BitString n`. -/
def BitString.get : {n : Nat} → BitString n → Fin n → Bool
  | 0, .nil, i => nomatch i
  | _ + 1, .cons b _, ⟨0, _⟩ => b
  | _ + 1, .cons _ rest, ⟨k + 1, hk⟩ => rest.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Exact enumeration of all `2^n` Boolean functions in `BitString n`. -/
def allBitStrings : (n : Nat) → List (BitString n)
  | 0 => [.nil]
  | n + 1 =>
    (allBitStrings n).map (BitString.cons false) ++
    (allBitStrings n).map (BitString.cons true)

/-- Adaptive deterministic query decision tree: adaptively queries any coordinate `coord`, branches on the observed bit `f(coord) ∈ {false, true}`, and outputs an off-training-set prediction `(target, guess)` at every leaf. -/
inductive AdaptiveQueryTree (n : Nat) where
  | predict (target : Fin n) (guess : Bool) : AdaptiveQueryTree n
  | query (coord : Fin n) (onFalse onTrue : AdaptiveQueryTree n) : AdaptiveQueryTree n

/-- Execute an adaptive query tree against oracle bitstring `s : BitString n`, returning `true` iff the leaf prediction matches `s.get target`. -/
def evalAdaptiveTree {n : Nat} : AdaptiveQueryTree n → BitString n → Bool
  | .predict target guess, s => s.get target == guess
  | .query coord onFalse onTrue, s =>
    if s.get coord then evalAdaptiveTree onTrue s else evalAdaptiveTree onFalse s

/-- Off-training-set well-formedness: every query is fresh and every leaf predicts an unqueried coordinate `target ∉ seen`. -/
def WellFormedTree {n : Nat} (seen : List (Fin n)) : AdaptiveQueryTree n → Prop
  | .predict target _ => target ∉ seen
  | .query coord onFalse onTrue =>
    coord ∉ seen ∧
    WellFormedTree (coord :: seen) onFalse ∧
    WellFormedTree (coord :: seen) onTrue

/-- Total off-training-set correct predictions of an adaptive query tree summed over all `2^n` Boolean target functions. -/
def totalAdaptiveHits {n : Nat} (T : AdaptiveQueryTree n) : Nat :=
  ((allBitStrings n).filter (evalAdaptiveTree T)).length

/-- Whether bitstring `s` agrees with every prior adaptive query-answer pair in `obs`. -/
private def matchesObs {n : Nat} (obs : List (Fin n × Bool)) (s : BitString n) : Bool :=
  obs.all (fun p => s.get p.1 == p.2)

private theorem allBitStrings_length (n : Nat) : (allBitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [allBitStrings]
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

private theorem filter_cons_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
    · exact ih
    · exact congrArg Nat.succ ih

private theorem filter_split_bool {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x && q x)).length + (l.filter (fun x => p x && !(q x))).length =
      (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hpx : p x <;> cases hqx : q x <;> simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    · exact ih
    · exact ih
    · omega
    · omega

/-- Filter and shift a list of observations from `Fin (n + 1)` down to `Fin n` given fixed head bit `b`. -/
private def restrictObs {n : Nat} (b : Bool) : List (Fin (n + 1) × Bool) → Option (List (Fin n × Bool))
  | [] => some []
  | (⟨0, _⟩, v) :: rest =>
    if b == v then restrictObs b rest else none
  | (⟨k + 1, hk⟩, v) :: rest =>
    match restrictObs b rest with
    | none => none
    | some r => some ((⟨k, Nat.lt_of_succ_lt_succ hk⟩, v) :: r)

private theorem matchesObs_cons {n : Nat} (obs : List (Fin (n + 1) × Bool)) (b : Bool) (s : BitString n) :
    matchesObs obs (BitString.cons b s) =
      match restrictObs b obs with
      | none => false
      | some obs' => matchesObs obs' s := by
  induction obs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨⟨idx, hidx⟩, v⟩
    cases idx with
    | zero =>
      have hL : matchesObs ((⟨0, hidx⟩, v) :: rest) (BitString.cons b s) =
          ((b == v) && matchesObs rest (BitString.cons b s)) := rfl
      have hR : restrictObs b ((⟨0, hidx⟩, v) :: rest) =
          if b == v then restrictObs b rest else none := rfl
      rw [hL, hR]
      cases hbv : (b == v) with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        exact ih
    | succ k =>
      have hL : matchesObs ((⟨k + 1, hidx⟩, v) :: rest) (BitString.cons b s) =
          ((s.get ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ == v) && matchesObs rest (BitString.cons b s)) := rfl
      have hR : restrictObs b ((⟨k + 1, hidx⟩, v) :: rest) =
          match restrictObs b rest with
          | none => none
          | some r => some ((⟨k, Nat.lt_of_succ_lt_succ hidx⟩, v) :: r) := rfl
      rw [hL, hR, ih]
      cases restrictObs b rest with
      | none => exact Bool.and_false _
      | some r => rfl

private theorem restrictObs_preserves_unseen {n : Nat} (b : Bool)
    (obs : List (Fin (n + 1) × Bool)) (obs' : List (Fin n × Bool))
    (hRes : restrictObs b obs = some obs')
    (k : Nat) (hk : k + 1 < n + 1)
    (hNotIn : (⟨k + 1, hk⟩ : Fin (n + 1)) ∉ obs.map Prod.fst) :
    (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) ∉ obs'.map Prod.fst := by
  induction obs generalizing obs' with
  | nil =>
    cases hRes
    intro h
    cases h
  | cons p rest ih =>
    rcases p with ⟨⟨idx, hidx⟩, v⟩
    have hNotRest : (⟨k + 1, hk⟩ : Fin (n + 1)) ∉ rest.map Prod.fst :=
      fun h => hNotIn (List.Mem.tail _ h)
    cases idx with
    | zero =>
      dsimp only [restrictObs] at hRes
      cases hbv : (b == v) with
      | false =>
        rw [hbv] at hRes
        cases hRes
      | true =>
        rw [hbv] at hRes
        exact ih obs' hRes hNotRest
    | succ j =>
      dsimp only [restrictObs] at hRes
      cases hTail : restrictObs b rest with
      | none =>
        rw [hTail] at hRes
        cases hRes
      | some r =>
        rw [hTail] at hRes
        cases hRes
        intro hMem
        rcases List.mem_cons.mp hMem with hEqHead | hInR
        · have hVal : k = j := congrArg Fin.val hEqHead
          have hFinEq : (⟨k + 1, hk⟩ : Fin (n + 1)) = ⟨j + 1, hidx⟩ := Fin.ext (congrArg Nat.succ hVal)
          exact hNotIn (hFinEq ▸ List.Mem.head _)
        · exact ih r hTail hNotRest hInR

private theorem restrictObs_zero_unseen {n : Nat}
    (obs : List (Fin (n + 1) × Bool)) (hNotZero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∉ obs.map Prod.fst) :
    ∃ obs' : List (Fin n × Bool),
      restrictObs false obs = some obs' ∧ restrictObs true obs = some obs' := by
  induction obs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨⟨idx, hidx⟩, v⟩
    have hNotRest : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∉ rest.map Prod.fst :=
      fun h => hNotZero (List.Mem.tail _ h)
    cases idx with
    | zero =>
      exact False.elim (hNotZero (List.Mem.head _))
    | succ j =>
      rcases ih hNotRest with ⟨r, hF, hT⟩
      refine ⟨(⟨j, Nat.lt_of_succ_lt_succ hidx⟩, v) :: r, ?_, ?_⟩
      · dsimp only [restrictObs]
        rw [hF]
      · dsimp only [restrictObs]
        rw [hT]

private theorem filter_false_eq_nil {α : Type} (l : List α) :
    l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons _ xs ih => exact ih

private theorem leaf_balanced_under_obs :
    ∀ (n : Nat) (obs : List (Fin n × Bool)) (target : Fin n) (guess : Bool),
      target ∉ obs.map Prod.fst →
      2 * ((allBitStrings n).filter (fun s => matchesObs obs s && (s.get target == guess))).length =
        ((allBitStrings n).filter (matchesObs obs)).length := by
  intro n
  induction n with
  | zero =>
    intro _ target _ _
    exact nomatch target
  | succ m ih =>
    intro obs target guess hNotIn
    have hFilterEq : ∀ (f : BitString (m + 1) → Bool),
        ((allBitStrings (m + 1)).filter f).length =
        ((allBitStrings m).filter (fun s => f (BitString.cons false s))).length +
        ((allBitStrings m).filter (fun s => f (BitString.cons true s))).length := by
      intro f
      dsimp only [allBitStrings]
      rw [List.filter_append, List.length_append, filter_cons_map, filter_cons_map]
    rcases target with ⟨tIdx, htLt⟩
    cases tIdx with
    | zero =>
      rcases restrictObs_zero_unseen obs hNotIn with ⟨obs', hRF, hRT⟩
      rw [hFilterEq (fun s => matchesObs obs s && (s.get ⟨0, htLt⟩ == guess))]
      rw [hFilterEq (matchesObs obs)]
      have hLeft : (allBitStrings m).filter (fun s => matchesObs obs (BitString.cons false s)) =
          (allBitStrings m).filter (matchesObs obs') := by
        have hF : (fun s => matchesObs obs (BitString.cons false s)) = matchesObs obs' := by
          funext s
          rw [matchesObs_cons, hRF]
        rw [hF]
      have hRight : (allBitStrings m).filter (fun s => matchesObs obs (BitString.cons true s)) =
          (allBitStrings m).filter (matchesObs obs') := by
        have hF : (fun s => matchesObs obs (BitString.cons true s)) = matchesObs obs' := by
          funext s
          rw [matchesObs_cons, hRT]
        rw [hF]
      have hHitF : (allBitStrings m).filter (fun s => matchesObs obs (BitString.cons false s) && (false == guess)) =
          if guess then [] else (allBitStrings m).filter (matchesObs obs') := by
        cases guess
        · have hF : (fun s => matchesObs obs (BitString.cons false s) && (false == false)) = matchesObs obs' := by
            funext s
            rw [matchesObs_cons, hRF]
            exact Bool.and_true _
          rw [hF]
          rfl
        · have hF : (fun s => matchesObs obs (BitString.cons false s) && (false == true)) = (fun _ => false) := by
            funext s
            exact Bool.and_false _
          rw [hF, filter_false_eq_nil]
          rfl
      have hHitT : (allBitStrings m).filter (fun s => matchesObs obs (BitString.cons true s) && (true == guess)) =
          if guess then (allBitStrings m).filter (matchesObs obs') else [] := by
        cases guess
        · have hF : (fun s => matchesObs obs (BitString.cons true s) && (true == false)) = (fun _ => false) := by
            funext s
            exact Bool.and_false _
          rw [hF, filter_false_eq_nil]
          rfl
        · have hF : (fun s => matchesObs obs (BitString.cons true s) && (true == true)) = matchesObs obs' := by
            funext s
            rw [matchesObs_cons, hRT]
            exact Bool.and_true _
          rw [hF]
          rfl
      change 2 * (((allBitStrings m).filter (fun s => matchesObs obs (BitString.cons false s) && (false == guess))).length +
        ((allBitStrings m).filter (fun s => matchesObs obs (BitString.cons true s) && (true == guess))).length) = _
      rw [hLeft, hRight, hHitF, hHitT]
      cases guess
      · change 2 * (((allBitStrings m).filter (matchesObs obs')).length + 0) =
            ((allBitStrings m).filter (matchesObs obs')).length + ((allBitStrings m).filter (matchesObs obs')).length
        omega
      · change 2 * (0 + ((allBitStrings m).filter (matchesObs obs')).length) =
            ((allBitStrings m).filter (matchesObs obs')).length + ((allBitStrings m).filter (matchesObs obs')).length
        omega
    | succ k =>
      rw [hFilterEq (fun s => matchesObs obs s && (s.get ⟨k + 1, htLt⟩ == guess))]
      rw [hFilterEq (matchesObs obs)]
      have hHalf : ∀ b : Bool,
          2 * ((allBitStrings m).filter (fun s => matchesObs obs (BitString.cons b s) &&
                ((BitString.cons b s).get ⟨k + 1, htLt⟩ == guess))).length =
            ((allBitStrings m).filter (fun s => matchesObs obs (BitString.cons b s))).length := by
        intro b
        cases hRes : restrictObs b obs with
        | none =>
          have hZ1 : (fun s => matchesObs obs (BitString.cons b s) &&
              ((BitString.cons b s).get ⟨k + 1, htLt⟩ == guess)) = (fun _ => false) := by
            funext s
            rw [matchesObs_cons, hRes]
            rfl
          have hZ2 : (fun s => matchesObs obs (BitString.cons b s)) = (fun _ => false) := by
            funext s
            rw [matchesObs_cons, hRes]
          rw [hZ1, hZ2]
          have hZero : ∀ l : List (BitString m), (l.filter (fun _ => false)).length = 0 := by
            intro l
            induction l with
            | nil => rfl
            | cons _ xs ihx => exact ihx
          rw [hZero (allBitStrings m)]
        | some obs' =>
          have hUnseen := restrictObs_preserves_unseen b obs obs' hRes k htLt hNotIn
          have hEq1 : (fun s => matchesObs obs (BitString.cons b s) &&
              ((BitString.cons b s).get ⟨k + 1, htLt⟩ == guess)) =
              (fun s => matchesObs obs' s && (s.get ⟨k, Nat.lt_of_succ_lt_succ htLt⟩ == guess)) := by
            funext s
            rw [matchesObs_cons, hRes]
            rfl
          have hEq2 : (fun s => matchesObs obs (BitString.cons b s)) = matchesObs obs' := by
            funext s
            rw [matchesObs_cons, hRes]
          rw [hEq1, hEq2]
          exact ih obs' ⟨k, Nat.lt_of_succ_lt_succ htLt⟩ guess hUnseen
      have hF := hHalf false
      have hT := hHalf true
      omega

private theorem adaptive_tree_balanced_under_obs {n : Nat}
    (T : AdaptiveQueryTree n) :
    ∀ (obs : List (Fin n × Bool)),
      WellFormedTree (obs.map Prod.fst) T →
      2 * ((allBitStrings n).filter (fun s => matchesObs obs s && evalAdaptiveTree T s)).length =
        ((allBitStrings n).filter (matchesObs obs)).length := by
  induction T with
  | predict target guess =>
    intro obs hWF
    exact leaf_balanced_under_obs n obs target guess hWF
  | query coord onFalse onTrue ihF ihT =>
    intro obs hWF
    rcases hWF with ⟨_, hWFF, hWFT⟩
    have hSplitHits := filter_split_bool (allBitStrings n)
      (fun s => matchesObs obs s && evalAdaptiveTree (.query coord onFalse onTrue) s)
      (fun s => s.get coord)
    have hSplitCount := filter_split_bool (allBitStrings n)
      (matchesObs obs)
      (fun s => s.get coord)
    have hTrueBranch :
        (allBitStrings n).filter
          (fun s => (matchesObs obs s && evalAdaptiveTree (.query coord onFalse onTrue) s) && s.get coord) =
        (allBitStrings n).filter
          (fun s => matchesObs ((coord, true) :: obs) s && evalAdaptiveTree onTrue s) := by
      have hFun : (fun s : BitString n =>
          (matchesObs obs s && evalAdaptiveTree (.query coord onFalse onTrue) s) && s.get coord) =
          (fun s : BitString n => matchesObs ((coord, true) :: obs) s && evalAdaptiveTree onTrue s) := by
        funext s
        dsimp only [evalAdaptiveTree, matchesObs, List.all_cons]
        cases hs : s.get coord <;> cases obs.all (fun p => s.get p.1 == p.2) <;>
          cases evalAdaptiveTree onTrue s <;> cases evalAdaptiveTree onFalse s <;> rfl
      rw [hFun]
    have hFalseBranch :
        (allBitStrings n).filter
          (fun s => (matchesObs obs s && evalAdaptiveTree (.query coord onFalse onTrue) s) && !(s.get coord)) =
        (allBitStrings n).filter
          (fun s => matchesObs ((coord, false) :: obs) s && evalAdaptiveTree onFalse s) := by
      have hFun : (fun s : BitString n =>
          (matchesObs obs s && evalAdaptiveTree (.query coord onFalse onTrue) s) && !(s.get coord)) =
          (fun s : BitString n => matchesObs ((coord, false) :: obs) s && evalAdaptiveTree onFalse s) := by
        funext s
        dsimp only [evalAdaptiveTree, matchesObs, List.all_cons]
        cases hs : s.get coord <;> cases obs.all (fun p => s.get p.1 == p.2) <;>
          cases evalAdaptiveTree onTrue s <;> cases evalAdaptiveTree onFalse s <;> rfl
      rw [hFun]
    have hCountTrue :
        (allBitStrings n).filter (fun s => matchesObs obs s && s.get coord) =
        (allBitStrings n).filter (matchesObs ((coord, true) :: obs)) := by
      have hFun : (fun s : BitString n => matchesObs obs s && s.get coord) =
          matchesObs ((coord, true) :: obs) := by
        funext s
        dsimp only [matchesObs, List.all_cons]
        cases hs : s.get coord <;> cases obs.all (fun p => s.get p.1 == p.2) <;> rfl
      rw [hFun]
    have hCountFalse :
        (allBitStrings n).filter (fun s => matchesObs obs s && !(s.get coord)) =
        (allBitStrings n).filter (matchesObs ((coord, false) :: obs)) := by
      have hFun : (fun s : BitString n => matchesObs obs s && !(s.get coord)) =
          matchesObs ((coord, false) :: obs) := by
        funext s
        dsimp only [matchesObs, List.all_cons]
        cases hs : s.get coord <;> cases obs.all (fun p => s.get p.1 == p.2) <;> rfl
      rw [hFun]
    rw [hTrueBranch, hFalseBranch] at hSplitHits
    rw [hCountTrue, hCountFalse] at hSplitCount
    have hBalT := ihT ((coord, true) :: obs) hWFT
    have hBalF := ihF ((coord, false) :: obs) hWFF
    omega

/-- Adaptive Query Decision-Tree No-Free-Lunch Conservation Theorem: for EVERY `n` and ANY well-formed off-training-set adaptive deterministic query decision tree `T` (of arbitrary depth and branching logic), `2 * totalAdaptiveHits T = 2^n` across all `2^n` Boolean functions, so ANY two adaptive query trees `T1` and `T2` achieve identical total off-training-set accuracy. -/
theorem adaptive_query_tree_nfl_conservation {n : Nat}
    (T1 T2 : AdaptiveQueryTree n)
    (hWF1 : WellFormedTree [] T1) (hWF2 : WellFormedTree [] T2) :
    2 * totalAdaptiveHits T1 = 2 ^ n ∧
    2 * totalAdaptiveHits T2 = 2 ^ n ∧
    totalAdaptiveHits T1 = totalAdaptiveHits T2 := by
  have hOne : ∀ T : AdaptiveQueryTree n, WellFormedTree [] T → 2 * totalAdaptiveHits T = 2 ^ n := by
    intro T hWF
    have hBal := adaptive_tree_balanced_under_obs T [] hWF
    have hMatchAll : (allBitStrings n).filter (matchesObs []) = allBitStrings n := by
      have hTrue : ∀ l : List (BitString n), l.filter (fun _ => true) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filter_cons]
          exact congrArg (List.cons x) ih
      exact hTrue (allBitStrings n)
    have hHitEq : (allBitStrings n).filter (fun s => matchesObs [] s && evalAdaptiveTree T s) =
        (allBitStrings n).filter (evalAdaptiveTree T) := by
      have hFun : (fun s : BitString n => matchesObs [] s && evalAdaptiveTree T s) = evalAdaptiveTree T := by
        funext s
        exact Bool.true_and _
      rw [hFun]
    rw [hMatchAll, hHitEq, allBitStrings_length] at hBal
    exact hBal
  have h1 := hOne T1 hWF1
  have h2 := hOne T2 hWF2
  exact ⟨h1, h2, by omega⟩

/-!
## 4. Deterministic 2-Competitive Online Ski-Rental Theorem
-/

/-- Deterministic online ski-rental threshold policy: rent for `k - 1` days and buy on day `k` at cost `C`. -/
def detSkiThresholdCost (C k n : Nat) : Nat :=
  if n < k then n else (k - 1) + C

/-- Optimal deterministic online ski-rental policy (`k = C`): rent up to day `C - 1`, buy on day `C`. -/
def skiOnlineCost (C n : Nat) : Nat :=
  detSkiThresholdCost C C n

/-- Offline hindsight-optimal ski-rental cost `min(n, C)` for horizon `n` and buy cost `C`. -/
def skiOptCost (C n : Nat) : Nat :=
  Nat.min n C

/-- Deterministic 2-Competitive Online Ski-Rental Theorem (Upper Bound and Tight Deterministic Lower Bound):
1. For every buy cost `C ≥ 1` and EVERY unknown horizon `n : Nat`, `skiOnlineCost C n ≤ 2 * skiOptCost C n` and strictly `C * skiOnlineCost C n ≤ (2 * C - 1) * skiOptCost C n`.
2. Exact deterministic tightness: for EVERY deterministic buy threshold `k ≥ 1`, there exists a worst-case horizon `nAdv` where `(2 * C - 1) * skiOptCost C nAdv ≤ C * detSkiThresholdCost C k nAdv` (and for never-buying, at `nAdv = 2 * C`, `2 * skiOptCost C nAdv ≤ nAdv`). -/
theorem deterministic_ski_rental_two_competitive (C : Nat) (hC : 1 ≤ C) :
    (∀ n : Nat, skiOnlineCost C n ≤ 2 * skiOptCost C n) ∧
    (∀ n : Nat, C * skiOnlineCost C n ≤ (2 * C - 1) * skiOptCost C n) ∧
    (∀ k : Nat, 1 ≤ k →
      ∃ nAdv : Nat, (2 * C - 1) * skiOptCost C nAdv ≤ C * detSkiThresholdCost C k nAdv) ∧
    (∃ nAdv : Nat, 2 * skiOptCost C nAdv ≤ nAdv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    unfold skiOnlineCost detSkiThresholdCost skiOptCost
    by_cases hLt : n < C
    · simp only [hLt, ↓reduceIte]
      have hMin : Nat.min n C = n := Nat.min_eq_left (Nat.le_of_lt hLt)
      rw [hMin]
      omega
    · simp only [hLt, ↓reduceIte]
      have hMin : Nat.min n C = C := Nat.min_eq_right (Nat.le_of_not_lt hLt)
      rw [hMin]
      omega
  · intro n
    unfold skiOnlineCost detSkiThresholdCost skiOptCost
    by_cases hLt : n < C
    · simp only [hLt, ↓reduceIte]
      have hMin : Nat.min n C = n := Nat.min_eq_left (Nat.le_of_lt hLt)
      rw [hMin]
      have hLe : C ≤ 2 * C - 1 := by omega
      exact Nat.mul_le_mul_right n hLe
    · simp only [hLt, ↓reduceIte]
      have hMin : Nat.min n C = C := Nat.min_eq_right (Nat.le_of_not_lt hLt)
      rw [hMin, Nat.mul_comm (2 * C - 1) C]
      have hEq : C - 1 + C = 2 * C - 1 := by omega
      rw [hEq]
      exact Nat.le_refl _
  · intro k hk
    refine ⟨k, ?_⟩
    unfold detSkiThresholdCost skiOptCost
    have hNotLt : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hNotLt, ↓reduceIte]
    by_cases hkLe : k ≤ C
    · have hMin : Nat.min k C = k := Nat.min_eq_left hkLe
      rw [hMin]
      -- Need `(2 * C - 1) * k ≤ C * (k - 1 + C)`
      have hExpand1 : (2 * C - 1) * k = (C + (C - 1)) * k := by
        have hEq : 2 * C - 1 = C + (C - 1) := by omega
        rw [hEq]
      have hExpand2 : C * (k - 1 + C) = C * k + (C - 1) * C := by
        have h1 : k - 1 + C = k + (C - 1) := by omega
        rw [h1, Nat.mul_add, Nat.mul_comm C (C - 1)]
      rw [hExpand1, Nat.add_mul, hExpand2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (C - 1) hkLe) (C * k)
    · have hMin : Nat.min k C = C := Nat.min_eq_right (Nat.le_of_not_le hkLe)
      rw [hMin, Nat.mul_comm (2 * C - 1) C]
      have hLe : 2 * C - 1 ≤ k - 1 + C := by omega
      exact Nat.mul_le_mul_left C hLe
  · refine ⟨2 * C, ?_⟩
    unfold skiOptCost
    have hMin : Nat.min (2 * C) C = C := Nat.min_eq_right (by omega)
    rw [hMin]
    exact Nat.le_refl _

end Link
