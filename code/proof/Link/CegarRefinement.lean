set_option autoImplicit false

namespace Link

/-- Deterministic deduplication preserving membership. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
    let rest := dedup as
    if a ∈ rest then rest else a :: rest

private theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil =>
    simp [dedup]
  | cons a as ih =>
    dsimp [dedup]
    split
    · rename_i hIn
      rw [ih]
      constructor
      · intro h
        exact List.mem_cons_of_mem a h
      · intro h
        rcases List.mem_cons.mp h with rfl | hRest
        · exact ih.mp hIn
        · exact hRest
    · simp [ih]

private theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).Nodup := by
  induction l with
  | nil =>
    simp [dedup]
  | cons a as ih =>
    dsimp [dedup]
    split
    · exact ih
    · rename_i hNotIn
      exact List.nodup_cons.mpr ⟨hNotIn, ih⟩

private theorem dedup_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).length ≤ l.length := by
  induction l with
  | nil =>
    simp [dedup]
  | cons a as ih =>
    have hConsLen : (a :: as).length = as.length + 1 := rfl
    dsimp only [dedup]
    split
    · omega
    · simp only [List.length_cons]
      omega

private theorem dedup_map_length_lt {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : β → α) (u : List β) (hnd : u.Nodup)
    (x y : β) (hx : x ∈ u) (hy : y ∈ u) (hne : x ≠ y) (heq : g x = g y) :
    (dedup (u.map g)).length < u.length := by
  induction u with
  | nil =>
    cases hx
  | cons a rest ih =>
    have hndPair := List.nodup_cons.mp hnd
    have hndRest : rest.Nodup := hndPair.2
    rcases List.mem_cons.mp hx with hEqxa | hxRest
    · rcases List.mem_cons.mp hy with hEqya | hyRest
      · exact absurd (hEqxa.trans hEqya.symm) hne
      · have hMemMap : g a ∈ rest.map g := by
          rw [← hEqxa, heq]
          exact List.mem_map_of_mem hyRest
        have hMemDedup : g a ∈ dedup (rest.map g) := mem_dedup.mpr hMemMap
        have hEqDedup : dedup ((a :: rest).map g) = dedup (rest.map g) := by
          simp [dedup, hMemDedup]
        rw [hEqDedup]
        have hLe := dedup_length_le (rest.map g)
        rw [List.length_map] at hLe
        simp only [List.length_cons]
        omega
    · rcases List.mem_cons.mp hy with hEqya | hyRest
      · have hMemMap : g a ∈ rest.map g := by
          rw [← hEqya, ← heq]
          exact List.mem_map_of_mem hxRest
        have hMemDedup : g a ∈ dedup (rest.map g) := mem_dedup.mpr hMemMap
        have hEqDedup : dedup ((a :: rest).map g) = dedup (rest.map g) := by
          simp [dedup, hMemDedup]
        rw [hEqDedup]
        have hLe := dedup_length_le (rest.map g)
        rw [List.length_map] at hLe
        simp only [List.length_cons]
        omega
      · have hLtRest := ih hndRest hxRest hyRest
        have hConsLen : (a :: rest).length = rest.length + 1 := rfl
        dsimp only [List.map, dedup]
        split
        · omega
        · simp only [List.length_cons]
          omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil =>
    exact Nat.zero_le _
  | cons a rest ih =>
    have hndPair := List.nodup_cons.mp hnd
    have haIn : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hSubErase : ∀ x, x ∈ rest → x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun hEq => hndPair.1 (hEq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hLe := ih hndPair.2 hSubErase
    have hLenErase : (l2.erase a).length + 1 = l2.length := by
      have hLen := List.length_erase_of_mem haIn
      have hPos : 0 < l2.length := List.length_pos_of_mem haIn
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α]
    {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length := by
  have hLe1 := nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx)
  have hLe2 := nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx)
  omega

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

/-- A valid CEGAR Split on aliased states strictly increases the number of equivalence classes. -/
theorem splitMap_strictly_refines {n : Nat} {α : Type} [DecidableEq α]
    (φ : Fin n → α) (c : Fin n → Bool) (s1 s2 : Fin n)
    (hAlias : φ s1 = φ s2) (hc1 : c s1 = true) (hc2 : c s2 = false) :
    classCount φ < classCount (splitMap φ c) := by
  let u := dedup ((List.finRange n).map (splitMap φ c))
  have hndU : u.Nodup := nodup_dedup _
  have hx : splitMap φ c s1 ∈ u :=
    mem_dedup.mpr (List.mem_map_of_mem (List.mem_finRange s1))
  have hy : splitMap φ c s2 ∈ u :=
    mem_dedup.mpr (List.mem_map_of_mem (List.mem_finRange s2))
  have hne : splitMap φ c s1 ≠ splitMap φ c s2 := by
    intro hEq
    have hSnd := congrArg Prod.snd hEq
    dsimp [splitMap] at hSnd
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

/-- Every strictly refining sequence of CEGAR splits on nonempty `Fin n` terminates in at most `n - 1` steps. -/
theorem cegar_split_terminates {n k : Nat} (hn : 0 < n)
    (seq : Nat → Fin n → Nat)
    (hStrict : ∀ t, t < k → classCount (seq t) < classCount (seq (t + 1))) :
    k ≤ n - 1 := by
  have hMono : ∀ t, t ≤ k → classCount (seq 0) + t ≤ classCount (seq t) := by
    intro t
    induction t with
    | zero =>
      intro _
      omega
    | succ t ih =>
      intro ht
      have hPrev := ih (by omega)
      have hStep := hStrict t (by omega)
      omega
  have hAtK := hMono k (Nat.le_refl k)
  have hPos := classCount_pos_of_pos hn (seq 0)
  have hMax := classCount_le_card (seq k)
  omega

/-- An abstraction `φ` is transition-consistent if aliased states agree on abstract successor classes. -/
def TransitionConsistent {S A Z : Type} (T : S → A → S) (φ : S → Z) : Prop :=
  ∀ s1 s2 a, φ s1 = φ s2 → φ (T s1 a) = φ (T s2 a)

/-- Behavioral-equivalence Merge collapses class `z2` into class `z1`. -/
def mergeClass {Z : Type} [DecidableEq Z] (z1 z2 z : Z) : Z :=
  if z = z2 then z1 else z

/-- Merging two behaviorally transition-equivalent abstract classes preserves transition consistency. -/
theorem behavioral_merge_preserves_transitions {S A Z : Type} [DecidableEq Z]
    (T : S → A → S) (φ : S → Z) (z1 z2 : Z)
    (hCons : TransitionConsistent T φ)
    (hEquiv : ∀ s1 s2 a, φ s1 = z1 → φ s2 = z2 →
      mergeClass z1 z2 (φ (T s1 a)) = mergeClass z1 z2 (φ (T s2 a))) :
    TransitionConsistent T (fun s => mergeClass z1 z2 (φ s)) := by
  intro s1 s2 a hMerged
  dsimp only at hMerged ⊢
  by_cases h1 : φ s1 = z2
  · by_cases h2 : φ s2 = z2
    · have hEq : φ s1 = φ s2 := by rw [h1, h2]
      rw [hCons s1 s2 a hEq]
    · have hEqZ1 : φ s2 = z1 := by
        simp [mergeClass, h1, h2] at hMerged
        exact hMerged.symm
      exact (hEquiv s2 s1 a hEqZ1 h1).symm
  · by_cases h2 : φ s2 = z2
    · have hEqZ1 : φ s1 = z1 := by
        simp [mergeClass, h1, h2] at hMerged
        exact hMerged
      exact hEquiv s1 s2 a hEqZ1 h2
    · have hEq : φ s1 = φ s2 := by
        simp [mergeClass, h1, h2] at hMerged
        exact hMerged
      rw [hCons s1 s2 a hEq]

end Link
