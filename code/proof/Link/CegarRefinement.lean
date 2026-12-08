set_option autoImplicit false

namespace Link

/-- Deterministic deduplication preserving membership. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
    let rest := dedup as
    if a ∈ rest then rest else a :: rest

/-- Constructive first-occurrence erasure using `DecidableEq`. -/
private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

private theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil =>
    exact Iff.rfl
  | cons a as ih =>
    dsimp only [dedup]
    by_cases hIn : a ∈ dedup as
    · simp only [hIn, ↓reduceIte]
      constructor
      · intro hx
        exact List.Mem.tail a (ih.mp hx)
      · intro hx
        cases hx with
        | head => exact hIn
        | tail _ hRest => exact ih.mpr hRest
    · simp only [hIn, ↓reduceIte]
      constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head as
        | tail _ hRest => exact List.Mem.tail a (ih.mp hRest)
      · intro hx
        cases hx with
        | head => exact List.Mem.head (dedup as)
        | tail _ hRest => exact List.Mem.tail a (ih.mpr hRest)

/-- Constructive duplicate-free predicate without classical choice. -/
private inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {as : List α} (hNotIn : a ∉ as) (hRest : NoDup as) : NoDup (a :: as)

private theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) :
    NoDup (dedup l) := by
  induction l with
  | nil =>
    exact NoDup.nil
  | cons a as ih =>
    dsimp only [dedup]
    by_cases hIn : a ∈ dedup as
    · simp only [hIn, ↓reduceIte]
      exact ih
    · simp only [hIn, ↓reduceIte]
      exact NoDup.cons hIn ih

private theorem dedup_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).length ≤ l.length := by
  induction l with
  | nil =>
    exact Nat.le_refl 0
  | cons a as ih =>
    dsimp only [dedup]
    by_cases hIn : a ∈ dedup as
    · simp only [hIn, ↓reduceIte]
      exact Nat.le_succ_of_le ih
    · simp only [hIn, ↓reduceIte]
      exact Nat.succ_le_succ ih

private theorem dedup_map_length_lt {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : β → α) (u : List β) (hnd : NoDup u)
    (x y : β) (hx : x ∈ u) (hy : y ∈ u) (hne : x ≠ y) (heq : g x = g y) :
    (dedup (u.map g)).length < u.length := by
  induction hnd with
  | nil =>
    cases hx
  | @cons a rest hNotIn hndRest ih =>
    rcases List.mem_cons.mp hx with rfl | hxRest
    · rcases List.mem_cons.mp hy with hEqxy | hyRest
      · exact False.elim (hne hEqxy.symm)
      · have hMemMap : g x ∈ rest.map g := by
          rw [heq]
          exact List.mem_map_of_mem hyRest
        have hMemDedup : g x ∈ dedup (rest.map g) := mem_dedup.mpr hMemMap
        have hEqDedup : dedup ((x :: rest).map g) = dedup (rest.map g) := by
          show (if g x ∈ dedup (rest.map g) then dedup (rest.map g) else g x :: dedup (rest.map g)) = dedup (rest.map g)
          simp only [hMemDedup, ↓reduceIte]
        rw [hEqDedup]
        have hLe := dedup_length_le (rest.map g)
        rw [List.length_map] at hLe
        exact Nat.lt_succ_of_le hLe
    · rcases List.mem_cons.mp hy with rfl | hyRest
      · have hMemMap : g y ∈ rest.map g := by
          rw [← heq]
          exact List.mem_map_of_mem hxRest
        have hMemDedup : g y ∈ dedup (rest.map g) := mem_dedup.mpr hMemMap
        have hEqDedup : dedup ((y :: rest).map g) = dedup (rest.map g) := by
          show (if g y ∈ dedup (rest.map g) then dedup (rest.map g) else g y :: dedup (rest.map g)) = dedup (rest.map g)
          simp only [hMemDedup, ↓reduceIte]
        rw [hEqDedup]
        have hLe := dedup_length_le (rest.map g)
        rw [List.length_map] at hLe
        exact Nat.lt_succ_of_le hLe
      · have hLtRest := ih hxRest hyRest
        show (if g a ∈ dedup (rest.map g) then dedup (rest.map g) else g a :: dedup (rest.map g)).length < rest.length + 1
        by_cases hIn : g a ∈ dedup (rest.map g)
        · simp only [hIn, ↓reduceIte]
          exact Nat.lt_succ_of_lt hLtRest
        · simp only [hIn, ↓reduceIte]
          exact Nat.succ_lt_succ hLtRest

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α]
    {x a : α} {l : List α} (hne : x ≠ a) (hx : x ∈ l) :
    x ∈ eraseFirst a l := by
  induction l with
  | nil =>
    cases hx
  | cons y ys ih =>
    dsimp only [eraseFirst]
    cases decEq y a with
    | isTrue hya =>
      simp only [hya, ↓reduceIte]
      cases hx with
      | head => exact False.elim (hne hya)
      | tail _ hxs => exact hxs
    | isFalse hya =>
      simp only [hya, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxs => exact List.Mem.tail y (ih hxs)

private theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α]
    {a : α} {l : List α} (ha : a ∈ l) :
    (eraseFirst a l).length + 1 = l.length := by
  induction l with
  | nil =>
    cases ha
  | cons y ys ih =>
    dsimp only [eraseFirst]
    cases decEq y a with
    | isTrue hya =>
      simp only [hya, ↓reduceIte]
      rfl
    | isFalse hya =>
      simp only [hya, ↓reduceIte]
      cases ha with
      | head => exact False.elim (hya rfl)
      | tail _ hIn =>
        show (eraseFirst a ys).length + 1 + 1 = ys.length + 1
        exact congrArg Nat.succ (ih hIn)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd : NoDup l1) (hsub : ∀ x, x ∈ l1 → x ∈ l2) :
    l1.length ≤ l2.length := by
  induction hnd generalizing l2 with
  | nil =>
    exact Nat.zero_le _
  | @cons a rest hNotIn _ ih =>
    have haIn : a ∈ l2 := hsub a (List.Mem.head rest)
    have hSubErase : ∀ x, x ∈ rest → x ∈ eraseFirst a l2 := by
      intro x hx
      have hne : x ≠ a := fun hEq => hNotIn (hEq ▸ hx)
      exact mem_eraseFirst_of_ne hne (hsub x (List.Mem.tail a hx))
    have hLe := ih hSubErase
    have hLen := length_eraseFirst_of_mem haIn
    rw [← hLen]
    exact Nat.succ_le_succ hLe

private theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α]
    {l1 l2 : List α} (h1 : NoDup l1) (h2 : NoDup l2) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx))

/-- Number of realized equivalence classes of abstraction `φ` over `Fin n`. -/
def classCount {n : Nat} {α : Type} [DecidableEq α] (φ : Fin n → α) : Nat :=
  (dedup ((List.finRange n).map φ)).length

/-- Failure-driven CEGAR Split operator `φ'(s) = (φ(s), c(s))`. -/
def splitMap {α β : Type} (φ : α → β) (c : α → Bool) (s : α) : β × Bool :=
  (φ s, c s)

/-- On finite `Fin n`, realized equivalence class count never exceeds `n`. -/
theorem classCount_le_card {n : Nat} {α : Type} [DecidableEq α] (φ : Fin n → α) :
    classCount φ ≤ n := by
  unfold classCount
  have hLe := dedup_length_le ((List.finRange n).map φ)
  rw [List.length_map, List.length_finRange] at hLe
  exact hLe

/-- A valid CEGAR Split on aliased states strictly increases the number of equivalence classes (pure constructive, zero `Classical.choice`). -/
theorem splitMap_strictly_refines {n : Nat} {α : Type} [DecidableEq α]
    (φ : Fin n → α) (c : Fin n → Bool) (s1 s2 : Fin n)
    (hAlias : φ s1 = φ s2) (hc1 : c s1 = true) (hc2 : c s2 = false) :
    classCount φ < classCount (splitMap φ c) := by
  let u := dedup ((List.finRange n).map (splitMap φ c))
  have hndU : NoDup u := nodup_dedup _
  have hx : splitMap φ c s1 ∈ u :=
    mem_dedup.mpr (List.mem_map_of_mem (List.mem_finRange s1))
  have hy : splitMap φ c s2 ∈ u :=
    mem_dedup.mpr (List.mem_map_of_mem (List.mem_finRange s2))
  have hne : splitMap φ c s1 ≠ splitMap φ c s2 := by
    intro hEq
    have hSnd := congrArg Prod.snd hEq
    dsimp only [splitMap] at hSnd
    rw [hc1, hc2] at hSnd
    cases hSnd
  have hFst : (splitMap φ c s1).1 = (splitMap φ c s2).1 := hAlias
  have hLt := dedup_map_length_lt Prod.fst u hndU (splitMap φ c s1) (splitMap φ c s2) hx hy hne hFst
  have hSame : (dedup ((List.finRange n).map φ)).length = (dedup (u.map Prod.fst)).length := by
    apply nodup_length_eq_of_iff (nodup_dedup _) (nodup_dedup _)
    intro z
    rw [mem_dedup, mem_dedup]
    constructor
    · intro hz
      rcases List.mem_map.mp hz with ⟨s, hs, rfl⟩
      refine List.mem_map.mpr ⟨splitMap φ c s, ?_, rfl⟩
      exact mem_dedup.mpr (List.mem_map_of_mem hs)
    · intro hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      have hpMap := mem_dedup.mp hp
      rcases List.mem_map.mp hpMap with ⟨s, hs, rfl⟩
      exact List.mem_map_of_mem hs
  unfold classCount
  rw [hSame]
  exact hLt

private theorem classCount_pos_of_pos {n : Nat} {α : Type} [DecidableEq α]
    (hn : 0 < n) (φ : Fin n → α) : 1 ≤ classCount φ := by
  unfold classCount
  have hMem : φ ⟨0, hn⟩ ∈ dedup ((List.finRange n).map φ) :=
    mem_dedup.mpr (List.mem_map_of_mem (List.mem_finRange ⟨0, hn⟩))
  exact List.length_pos_of_mem hMem

/-!
## Real Counterexample-Guided Refinement Loop (`TransitionConsistent ∧ GoalConsistent ∧ CostConsistent`)
-/

/-- An abstraction `φ` is transition-consistent if aliased states agree on abstract successor classes. -/
def TransitionConsistent {S A Z : Type} (T : S → A → S) (φ : S → Z) : Prop :=
  ∀ s1 s2 a, φ s1 = φ s2 → φ (T s1 a) = φ (T s2 a)

/-- An abstraction `φ` is goal-consistent if aliased states share the exact same goal status. -/
def GoalConsistent {S Z : Type} (G : S → Bool) (φ : S → Z) : Prop :=
  ∀ s1 s2, φ s1 = φ s2 → G s1 = G s2

/-- An abstraction `φ` is cost-consistent if aliased states share identical per-action edge costs. -/
def CostConsistent {S A Z : Type} (w : S → A → Nat) (φ : S → Z) : Prop :=
  ∀ s1 s2 a, φ s1 = φ s2 → w s1 a = w s2 a

/-- `φFine` refines `φCoarse` if equal fine classes imply equal coarse classes. -/
def Refines {S Z1 Z2 : Type} (φFine : S → Z2) (φCoarse : S → Z1) : Prop :=
  ∀ s1 s2, φFine s1 = φFine s2 → φCoarse s1 = φCoarse s2

/-- Constructive injective pairing of `(Nat, Bool)` into `Nat`. -/
def encodeSplit {S : Type} (φ : S → Nat) (c : S → Bool) (s : S) : Nat :=
  2 * φ s + if c s then 1 else 0

private def encodePair (p : Nat × Bool) : Nat :=
  2 * p.1 + if p.2 then 1 else 0

private def decodePair (k : Nat) : Nat × Bool :=
  (k / 2, k % 2 == 1)

private theorem decodePair_encodePair (p : Nat × Bool) : decodePair (encodePair p) = p := by
  rcases p with ⟨a, b⟩
  cases b
  · apply Prod.ext
    · change (2 * a + 0) / 2 = a
      rw [Nat.add_zero]
      exact Nat.mul_div_cancel_left a (Nat.succ_pos 1)
    · change ((2 * a + 0) % 2 == 1) = false
      rw [Nat.add_zero, Nat.mul_mod_right]
      rfl
  · apply Prod.ext
    · change (2 * a + 1) / 2 = a
      rw [Nat.mul_add_div (Nat.succ_pos 1)]
      rfl
    · change ((2 * a + 1) % 2 == 1) = true
      rw [Nat.mul_add_mod]
      rfl

private theorem dedup_map_inj_length {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) (hfg : ∀ x, g (f x) = x) (l : List α) :
    (dedup (l.map f)).length = (dedup l).length := by
  have hInv : ∀ y, y ∈ dedup (l.map f) ↔ ∃ x, x ∈ dedup l ∧ f x = y := by
    intro y
    rw [mem_dedup, List.mem_map]
    constructor
    · intro ⟨x, hx, hfx⟩
      exact ⟨x, mem_dedup.mpr hx, hfx⟩
    · intro ⟨x, hx, hfx⟩
      exact ⟨x, mem_dedup.mp hx, hfx⟩
  have hBi : ∀ x, x ∈ dedup l ↔ x ∈ dedup ((dedup (l.map f)).map g) := by
    intro x
    rw [mem_dedup (l := (dedup (l.map f)).map g), List.mem_map]
    constructor
    · intro hx
      exact ⟨f x, (hInv (f x)).mpr ⟨x, hx, rfl⟩, hfg x⟩
    · intro ⟨y, hy, hgy⟩
      rcases (hInv y).mp hy with ⟨x', hx', rfl⟩
      rw [hfg x'] at hgy
      subst hgy
      exact hx'
  have hLe1 : (dedup l).length ≤ (dedup (l.map f)).length := by
    have hEq := nodup_length_eq_of_iff (nodup_dedup l) (nodup_dedup _) hBi
    rw [hEq]
    have hD := dedup_length_le ((dedup (l.map f)).map g)
    rw [List.length_map] at hD
    exact hD
  have hLe2 : (dedup (l.map f)).length ≤ (dedup l).length := by
    have hBi2 : ∀ y, y ∈ dedup (l.map f) ↔ y ∈ dedup ((dedup l).map f) := by
      intro y
      rw [mem_dedup (l := (dedup l).map f), List.mem_map]
      exact hInv y
    have hEq := nodup_length_eq_of_iff (nodup_dedup _) (nodup_dedup _) hBi2
    rw [hEq]
    have hD := dedup_length_le ((dedup l).map f)
    rw [List.length_map] at hD
    exact hD
  exact Nat.le_antisymm hLe2 hLe1

private theorem classCount_encodeSplit {n : Nat} (φ : Fin n → Nat) (c : Fin n → Bool) :
    classCount (encodeSplit φ c) = classCount (splitMap φ c) := by
  unfold classCount
  have hMap : (List.finRange n).map (encodeSplit φ c) =
      ((List.finRange n).map (splitMap φ c)).map encodePair := by
    rw [List.map_map]
    rfl
  rw [hMap]
  exact dedup_map_inj_length encodePair decodePair decodePair_encodePair _

private theorem encodeSplit_refines {S : Type} (φ : S → Nat) (c : S → Bool) :
    Refines (encodeSplit φ c) φ := by
  intro s1 s2 hEq
  have hPair : encodePair (splitMap φ c s1) = encodePair (splitMap φ c s2) := hEq
  have hDec := congrArg decodePair hPair
  rw [decodePair_encodePair, decodePair_encodePair] at hDec
  exact congrArg Prod.fst hDec

/-- Deterministic linear witness search returning the first element satisfying `p`. -/
private def findFirst {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else findFirst p xs

private theorem findFirst_none {α : Type} {p : α → Bool} {l : List α}
    (h : findFirst p l = none) : ∀ x, x ∈ l → p x = false := by
  induction l with
  | nil =>
    intro _ hx
    cases hx
  | cons y ys ih =>
    dsimp only [findFirst] at h
    cases hpy : p y with
    | true =>
      simp only [hpy, ↓reduceIte] at h
      cases h
    | false =>
      simp only [hpy, Bool.false_eq_true, ↓reduceIte] at h
      intro x hx
      cases hx with
      | head => exact hpy
      | tail _ hxs => exact ih h x hxs

private theorem findFirst_some {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : findFirst p l = some x) : x ∈ l ∧ p x = true := by
  induction l with
  | nil =>
    cases h
  | cons y ys ih =>
    dsimp only [findFirst] at h
    cases hpy : p y with
    | true =>
      simp only [hpy, ↓reduceIte] at h
      cases h
      exact ⟨List.Mem.head ys, hpy⟩
    | false =>
      simp only [hpy, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hxIn, hpx⟩
      exact ⟨List.Mem.tail y hxIn, hpx⟩

/-- All ordered pairs `(s1, s2)` of states in `Fin n`. -/
private def allStatePairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun s1 =>
    (List.finRange n).map fun s2 => (s1, s2)

/-- All ordered triples `(s1, s2, a)` in `Fin n × Fin n × Fin m`. -/
private def allStateActionTriples (n m : Nat) : List (Fin n × Fin n × Fin m) :=
  (List.finRange n).flatMap fun s1 =>
    (List.finRange n).flatMap fun s2 =>
      (List.finRange m).map fun a => (s1, s2, a)

private theorem mem_allStatePairs {n : Nat} (s1 s2 : Fin n) :
    (s1, s2) ∈ allStatePairs n := by
  unfold allStatePairs
  exact List.mem_flatMap.mpr ⟨s1, List.mem_finRange s1,
    List.mem_map.mpr ⟨s2, List.mem_finRange s2, rfl⟩⟩

private theorem mem_allStateActionTriples {n m : Nat} (s1 s2 : Fin n) (a : Fin m) :
    (s1, s2, a) ∈ allStateActionTriples n m := by
  unfold allStateActionTriples
  exact List.mem_flatMap.mpr ⟨s1, List.mem_finRange s1,
    List.mem_flatMap.mpr ⟨s2, List.mem_finRange s2,
      List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩⟩

/-- Constructive CEGAR counterexample detector checking Goal, Cost, and Transition consistency in priority order. -/
def findCegarSplit {n m : Nat}
    (T : Fin n → Fin m → Fin n) (G : Fin n → Bool) (w : Fin n → Fin m → Nat)
    (φ : Fin n → Nat) : Option (Fin n → Bool) :=
  match findFirst (fun p => (φ p.1 == φ p.2) && (G p.1 != G p.2)) (allStatePairs n) with
  | some (s1, _) => some (fun s => G s == G s1)
  | none =>
    match findFirst (fun t => (φ t.1 == φ t.2.1) && (w t.1 t.2.2 != w t.2.1 t.2.2)) (allStateActionTriples n m) with
    | some (s1, _, a) => some (fun s => w s a == w s1 a)
    | none =>
      match findFirst (fun t => (φ t.1 == φ t.2.1) && (φ (T t.1 t.2.2) != φ (T t.2.1 t.2.2))) (allStateActionTriples n m) with
      | some (s1, _, a) => some (fun s => φ (T s a) == φ (T s1 a))
      | none => none

private theorem findCegarSplit_none_consistent {n m : Nat}
    (T : Fin n → Fin m → Fin n) (G : Fin n → Bool) (w : Fin n → Fin m → Nat)
    (φ : Fin n → Nat) (hNone : findCegarSplit T G w φ = none) :
    TransitionConsistent T φ ∧ GoalConsistent G φ ∧ CostConsistent w φ := by
  unfold findCegarSplit at hNone
  cases hG : findFirst (fun p => (φ p.1 == φ p.2) && (G p.1 != G p.2)) (allStatePairs n) with
  | some p =>
    rw [hG] at hNone
    cases hNone
  | none =>
    rw [hG] at hNone
    cases hW : findFirst (fun t => (φ t.1 == φ t.2.1) && (w t.1 t.2.2 != w t.2.1 t.2.2)) (allStateActionTriples n m) with
    | some t =>
      rw [hW] at hNone
      cases hNone
    | none =>
      rw [hW] at hNone
      cases hT : findFirst (fun t => (φ t.1 == φ t.2.1) && (φ (T t.1 t.2.2) != φ (T t.2.1 t.2.2))) (allStateActionTriples n m) with
      | some t =>
        rw [hT] at hNone
        cases hNone
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro s1 s2 a hPhi
          have hF := findFirst_none hT (s1, s2, a) (mem_allStateActionTriples s1 s2 a)
          have hBeq : (φ s1 == φ s2) = true := beq_iff_eq.mpr hPhi
          rw [hBeq, Bool.true_and] at hF
          apply beq_iff_eq.mp
          cases h : (φ (T s1 a) == φ (T s2 a)) with
          | true => rfl
          | false =>
            dsimp only [bne] at hF
            rw [h] at hF
            cases hF
        · intro s1 s2 hPhi
          have hF := findFirst_none hG (s1, s2) (mem_allStatePairs s1 s2)
          have hBeq : (φ s1 == φ s2) = true := beq_iff_eq.mpr hPhi
          rw [hBeq, Bool.true_and] at hF
          apply beq_iff_eq.mp
          cases h : (G s1 == G s2) with
          | true => rfl
          | false =>
            dsimp only [bne] at hF
            rw [h] at hF
            cases hF
        · intro s1 s2 a hPhi
          have hF := findFirst_none hW (s1, s2, a) (mem_allStateActionTriples s1 s2 a)
          have hBeq : (φ s1 == φ s2) = true := beq_iff_eq.mpr hPhi
          rw [hBeq, Bool.true_and] at hF
          apply beq_iff_eq.mp
          cases h : (w s1 a == w s2 a) with
          | true => rfl
          | false =>
            dsimp only [bne] at hF
            rw [h] at hF
            cases hF

private theorem bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem nat_beq_refl (a : Nat) : (a == a) = true :=
  Nat.beq_refl a

private theorem findCegarSplit_some_separates {n m : Nat}
    (T : Fin n → Fin m → Fin n) (G : Fin n → Bool) (w : Fin n → Fin m → Nat)
    (φ : Fin n → Nat) (c : Fin n → Bool) (hSome : findCegarSplit T G w φ = some c) :
    ∃ s1 s2 : Fin n, φ s1 = φ s2 ∧ c s1 = true ∧ c s2 = false := by
  unfold findCegarSplit at hSome
  cases hG : findFirst (fun p => (φ p.1 == φ p.2) && (G p.1 != G p.2)) (allStatePairs n) with
  | some p =>
    rw [hG] at hSome
    cases hSome
    rcases p with ⟨s1, s2⟩
    have hProp := (findFirst_some hG).2
    rcases Bool.and_eq_true_iff.mp hProp with ⟨hPhi, hDiff⟩
    refine ⟨s1, s2, Nat.eq_of_beq_eq_true hPhi, bool_beq_refl (G s1), ?_⟩
    cases hEq : (G s2 == G s1) with
    | false => exact hEq
    | true =>
      have hGeq : G s2 = G s1 := beq_iff_eq.mp hEq
      dsimp only [bne] at hDiff
      rw [hGeq, bool_beq_refl] at hDiff
      cases hDiff
  | none =>
    rw [hG] at hSome
    cases hW : findFirst (fun t => (φ t.1 == φ t.2.1) && (w t.1 t.2.2 != w t.2.1 t.2.2)) (allStateActionTriples n m) with
    | some t =>
      rw [hW] at hSome
      cases hSome
      rcases t with ⟨s1, s2, a⟩
      have hProp := (findFirst_some hW).2
      rcases Bool.and_eq_true_iff.mp hProp with ⟨hPhi, hDiff⟩
      refine ⟨s1, s2, Nat.eq_of_beq_eq_true hPhi, nat_beq_refl (w s1 a), ?_⟩
      cases hEq : (w s2 a == w s1 a) with
      | false => exact hEq
      | true =>
        have hWeq : w s2 a = w s1 a := Nat.eq_of_beq_eq_true hEq
        dsimp only [bne] at hDiff
        rw [hWeq, nat_beq_refl] at hDiff
        cases hDiff
    | none =>
      rw [hW] at hSome
      cases hT : findFirst (fun t => (φ t.1 == φ t.2.1) && (φ (T t.1 t.2.2) != φ (T t.2.1 t.2.2))) (allStateActionTriples n m) with
      | none =>
        rw [hT] at hSome
        cases hSome
      | some t =>
        rw [hT] at hSome
        cases hSome
        rcases t with ⟨s1, s2, a⟩
        have hProp := (findFirst_some hT).2
        rcases Bool.and_eq_true_iff.mp hProp with ⟨hPhi, hDiff⟩
        refine ⟨s1, s2, Nat.eq_of_beq_eq_true hPhi, nat_beq_refl (φ (T s1 a)), ?_⟩
        cases hEq : (φ (T s2 a) == φ (T s1 a)) with
        | false => exact hEq
        | true =>
          have hTeq : φ (T s2 a) = φ (T s1 a) := Nat.eq_of_beq_eq_true hEq
          dsimp only [bne] at hDiff
          rw [hTeq, nat_beq_refl] at hDiff
          cases hDiff

/-- Constructive executable CEGAR refinement loop returning `(φFinal, splitCount)`. -/
def cegarLoop {n m : Nat}
    (T : Fin n → Fin m → Fin n) (G : Fin n → Bool) (w : Fin n → Fin m → Nat) :
    Nat → (Fin n → Nat) → (Fin n → Nat) × Nat
  | 0, φ => (φ, 0)
  | fuel + 1, φ =>
    match findCegarSplit T G w φ with
    | none => (φ, 0)
    | some c =>
      let res := cegarLoop T G w fuel (encodeSplit φ c)
      (res.1, res.2 + 1)

private theorem cegarLoop_sound {n m : Nat}
    (T : Fin n → Fin m → Fin n) (G : Fin n → Bool) (w : Fin n → Fin m → Nat)
    (fuel : Nat) (φ : Fin n → Nat)
    (hFuel : n - classCount φ ≤ fuel) :
    let res := cegarLoop T G w fuel φ
    TransitionConsistent T res.1 ∧
    GoalConsistent G res.1 ∧
    CostConsistent w res.1 ∧
    Refines res.1 φ ∧
    res.2 ≤ fuel ∧
    classCount φ + res.2 ≤ classCount res.1 := by
  induction fuel generalizing φ with
  | zero =>
    dsimp only [cegarLoop]
    cases hFind : findCegarSplit T G w φ with
    | none =>
      rcases findCegarSplit_none_consistent T G w φ hFind with ⟨hT, hG, hW⟩
      exact ⟨hT, hG, hW, fun _ _ h => h, Nat.le_refl 0, Nat.le_refl _⟩
    | some c =>
      rcases findCegarSplit_some_separates T G w φ c hFind with ⟨s1, s2, hAlias, hc1, hc2⟩
      have hLt : classCount φ < classCount (encodeSplit φ c) := by
        rw [classCount_encodeSplit]
        exact splitMap_strictly_refines φ c s1 s2 hAlias hc1 hc2
      have hMax : classCount (encodeSplit φ c) ≤ n := classCount_le_card _
      have hEq : n ≤ classCount φ := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
      exact False.elim (Nat.not_lt_of_ge hMax (Nat.lt_of_le_of_lt hEq hLt))
  | succ k ih =>
    dsimp only [cegarLoop]
    cases hFind : findCegarSplit T G w φ with
    | none =>
      rcases findCegarSplit_none_consistent T G w φ hFind with ⟨hT, hG, hW⟩
      exact ⟨hT, hG, hW, fun _ _ h => h, Nat.zero_le _, Nat.le_refl _⟩
    | some c =>
      rcases findCegarSplit_some_separates T G w φ c hFind with ⟨s1, s2, hAlias, hc1, hc2⟩
      have hLt : classCount φ < classCount (encodeSplit φ c) := by
        rw [classCount_encodeSplit]
        exact splitMap_strictly_refines φ c s1 s2 hAlias hc1 hc2
      have hFuel' : n - classCount (encodeSplit φ c) ≤ k := by
        have hSucc : classCount φ + 1 ≤ classCount (encodeSplit φ c) := hLt
        have hSub1 : n - classCount (encodeSplit φ c) ≤ n - (classCount φ + 1) :=
          Nat.sub_le_sub_left hSucc n
        have hSub2 : n - (classCount φ + 1) = (n - classCount φ) - 1 := Nat.sub_sub n (classCount φ) 1
        have hSub3 : (n - classCount φ) - 1 ≤ k := Nat.sub_le_of_le_add (by
          rw [Nat.add_comm] at hFuel ⊢
          exact hFuel)
        exact Nat.le_trans hSub1 (hSub2 ▸ hSub3)
      rcases ih (encodeSplit φ c) hFuel' with ⟨hT, hG, hW, hRef, hSteps, hCount⟩
      refine ⟨hT, hG, hW, ?_, Nat.succ_le_succ hSteps, ?_⟩
      · intro s1 s2 hEq
        exact encodeSplit_refines φ c s1 s2 (hRef s1 s2 hEq)
      · have hStep1 : classCount φ + 1 ≤ classCount (encodeSplit φ c) := hLt
        have hStep2 : classCount φ + 1 + (cegarLoop T G w k (encodeSplit φ c)).2 ≤
            classCount (encodeSplit φ c) + (cegarLoop T G w k (encodeSplit φ c)).2 :=
          Nat.add_le_add_right hStep1 _
        rw [Nat.add_right_comm] at hStep2
        exact Nat.le_trans hStep2 hCount

/-- Full executable CEGAR termination and post-condition theorem: on any nonempty finite transition system `(T, G, w)` over `Fin n` with actions `Fin m`, the constructive counterexample-guided refinement loop `cegarLoop` terminates in at most `n - 1` splits at a quotient `φ*` that refines `φ0` and simultaneously guarantees `TransitionConsistent T φ*`, `GoalConsistent G φ*`, and `CostConsistent w φ*`. -/
theorem cegar_split_terminates {n m : Nat} (hn : 0 < n)
    (T : Fin n → Fin m → Fin n) (G : Fin n → Bool) (w : Fin n → Fin m → Nat)
    (φ0 : Fin n → Nat) :
    let res := cegarLoop T G w (n - 1) φ0
    TransitionConsistent T res.1 ∧
    GoalConsistent G res.1 ∧
    CostConsistent w res.1 ∧
    Refines res.1 φ0 ∧
    res.2 ≤ n - 1 ∧
    classCount φ0 + res.2 ≤ classCount res.1 ∧
    classCount res.1 ≤ n := by
  have hPos : 1 ≤ classCount φ0 := classCount_pos_of_pos hn φ0
  have hFuel : n - classCount φ0 ≤ n - 1 := Nat.sub_le_sub_left hPos n
  rcases cegarLoop_sound T G w (n - 1) φ0 hFuel with ⟨hT, hG, hW, hRef, hSteps, hCount⟩
  exact ⟨hT, hG, hW, hRef, hSteps, hCount, classCount_le_card _⟩

/-- Behavioral-equivalence Merge collapses class `z2` into class `z1`. -/
def mergeClass {Z : Type} [DecidableEq Z] (z1 z2 z : Z) : Z :=
  if z = z2 then z1 else z

/-- Merging two behaviorally equivalent abstract classes that agree on goals, edge costs, and merged transitions preserves all three invariants: `TransitionConsistent`, `GoalConsistent`, and `CostConsistent`. -/
theorem behavioral_merge_preserves_transitions {S A Z : Type} [DecidableEq Z]
    (T : S → A → S) (G : S → Bool) (w : S → A → Nat) (φ : S → Z) (z1 z2 : Z)
    (hConsT : TransitionConsistent T φ)
    (hConsG : GoalConsistent G φ)
    (hConsW : CostConsistent w φ)
    (hGoalEquiv : ∀ s1 s2, φ s1 = z1 → φ s2 = z2 → G s1 = G s2)
    (hCostEquiv : ∀ s1 s2 a, φ s1 = z1 → φ s2 = z2 → w s1 a = w s2 a)
    (hTransEquiv : ∀ s1 s2 a, φ s1 = z1 → φ s2 = z2 →
      mergeClass z1 z2 (φ (T s1 a)) = mergeClass z1 z2 (φ (T s2 a))) :
    TransitionConsistent T (fun s => mergeClass z1 z2 (φ s)) ∧
    GoalConsistent G (fun s => mergeClass z1 z2 (φ s)) ∧
    CostConsistent w (fun s => mergeClass z1 z2 (φ s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 s2 a hMerged
    dsimp only at hMerged ⊢
    by_cases h1 : φ s1 = z2
    · by_cases h2 : φ s2 = z2
      · have hEq : φ s1 = φ s2 := h1.trans h2.symm
        rw [hConsT s1 s2 a hEq]
      · have hEqZ1 : φ s2 = z1 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged.symm
        exact (hTransEquiv s2 s1 a hEqZ1 h1).symm
    · by_cases h2 : φ s2 = z2
      · have hEqZ1 : φ s1 = z1 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged
        exact hTransEquiv s1 s2 a hEqZ1 h2
      · have hEq : φ s1 = φ s2 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged
        rw [hConsT s1 s2 a hEq]
  · intro s1 s2 hMerged
    dsimp only at hMerged
    by_cases h1 : φ s1 = z2
    · by_cases h2 : φ s2 = z2
      · exact hConsG s1 s2 (h1.trans h2.symm)
      · have hEqZ1 : φ s2 = z1 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged.symm
        exact (hGoalEquiv s2 s1 hEqZ1 h1).symm
    · by_cases h2 : φ s2 = z2
      · have hEqZ1 : φ s1 = z1 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged
        exact hGoalEquiv s1 s2 hEqZ1 h2
      · have hEq : φ s1 = φ s2 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged
        exact hConsG s1 s2 hEq
  · intro s1 s2 a hMerged
    dsimp only at hMerged
    by_cases h1 : φ s1 = z2
    · by_cases h2 : φ s2 = z2
      · exact hConsW s1 s2 a (h1.trans h2.symm)
      · have hEqZ1 : φ s2 = z1 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged.symm
        exact (hCostEquiv s2 s1 a hEqZ1 h1).symm
    · by_cases h2 : φ s2 = z2
      · have hEqZ1 : φ s1 = z1 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged
        exact hCostEquiv s1 s2 a hEqZ1 h2
      · have hEq : φ s1 = φ s2 := by
          simp [mergeClass, h1, h2] at hMerged
          exact hMerged
        exact hConsW s1 s2 a hEq

end Link
