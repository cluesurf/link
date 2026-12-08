set_option autoImplicit false

namespace Link

/-!
## 1. Discrete DPO State/Graph Rewrite Rules and Local Church-Rosser Commutation
-/

/-- Explicit static read footprint over a finite indexed vertex/attribute map `Fin n`. -/
abbrev ReadSet (n : Nat) := Fin n → Bool

/-- Explicit static write footprint (creations, updates, and deletions) over `Fin n`. -/
abbrev WriteSet (n : Nat) := Fin n → Bool

/-- Explicit static deletion footprint over `Fin n` (must be contained in `WriteSet`). -/
abbrev DeleteSet (n : Nat) := Fin n → Bool

/-- Discrete DPO-style rewrite rule over a finite vertex/attribute map `Fin n → Option V`,
    where `none` denotes an absent/deleted vertex or attribute and `some v` denotes a present value.
    Both the match guard and the written values depend strictly on `readSet`, and all deletions
    belong to `writeSet`. -/
structure DpoRule (n : Nat) (V : Type) where
  readSet : ReadSet n
  writeSet : WriteSet n
  deleteSet : DeleteSet n
  delete_sub_write : ∀ i : Fin n, deleteSet i = true → writeSet i = true
  guard : (Fin n → Option V) → Bool
  guard_local : ∀ g1 g2 : Fin n → Option V,
    (∀ i : Fin n, readSet i = true → g1 i = g2 i) → guard g1 = guard g2
  writeVal : (Fin n → Option V) → Fin n → Option V
  writeVal_local : ∀ g1 g2 : Fin n → Option V,
    (∀ i : Fin n, readSet i = true → g1 i = g2 i) → ∀ i : Fin n, writeVal g1 i = writeVal g2 i

/-- Apply a discrete DPO rewrite rule `r` to host state `g`. When `r.guard g = true`, every slot in
    `deleteSet` is deleted (`none`), every remaining slot in `writeSet` receives `writeVal g i`,
    and every slot outside `writeSet` is preserved untouched. -/
def applyRule {n : Nat} {V : Type} (r : DpoRule n V) (g : Fin n → Option V) :
    Fin n → Option V :=
  if r.guard g then
    fun i =>
      if r.deleteSet i then none
      else if r.writeSet i then r.writeVal g i
      else g i
  else
    g

/-- Static parallel independence of two discrete DPO rewrite rules:
    disjoint write footprints, `read1 ∩ write2 = ∅`, and `read2 ∩ write1 = ∅`. -/
def ParallelIndependent {n : Nat} {V : Type} (r1 r2 : DpoRule n V) : Prop :=
  (∀ i : Fin n, ¬ (r1.writeSet i = true ∧ r2.writeSet i = true)) ∧
  (∀ i : Fin n, ¬ (r1.readSet i = true ∧ r2.writeSet i = true)) ∧
  (∀ i : Fin n, ¬ (r2.readSet i = true ∧ r1.writeSet i = true))

/-- Naive dynamic write footprint on a host state `g`, which drops static same-value writes
    where `applyRule r g i = g i`. -/
def dynamicWriteSet {n : Nat} {V : Type} [DecidableEq V]
    (r : DpoRule n V) (g : Fin n → Option V) : WriteSet n :=
  fun i => decide (applyRule r g i ≠ g i)

/-- Naive dynamic independence check obtained by substituting `dynamicWriteSet` for static `writeSet`. -/
def DynamicParallelIndependent {n : Nat} {V : Type} [DecidableEq V]
    (r1 r2 : DpoRule n V) (g : Fin n → Option V) : Prop :=
  (∀ i : Fin n, ¬ (dynamicWriteSet r1 g i = true ∧ dynamicWriteSet r2 g i = true)) ∧
  (∀ i : Fin n, ¬ (r1.readSet i = true ∧ dynamicWriteSet r2 g i = true)) ∧
  (∀ i : Fin n, ¬ (r2.readSet i = true ∧ dynamicWriteSet r1 g i = true))

private theorem delete_false_of_write_false {n : Nat} {V : Type} (r : DpoRule n V)
    {i : Fin n} (hw : r.writeSet i = false) : r.deleteSet i = false := by
  cases hd : r.deleteSet i with
  | false => rfl
  | true =>
    have hwt := r.delete_sub_write i hd
    rw [hw] at hwt
    cases hwt

private theorem applyRule_unchanged_outside_write {n : Nat} {V : Type}
    (r : DpoRule n V) (g : Fin n → Option V) {i : Fin n} (hw : r.writeSet i = false) :
    applyRule r g i = g i := by
  have hd : r.deleteSet i = false := delete_false_of_write_false r hw
  unfold applyRule
  cases r.guard g with
  | false => rfl
  | true => simp [hd, hw]

private theorem parallelIndependent_preserves_read_right {n : Nat} {V : Type}
    {r1 r2 : DpoRule n V} (hInd : ParallelIndependent r1 r2) (g : Fin n → Option V) :
    ∀ i : Fin n, r2.readSet i = true → applyRule r1 g i = g i := by
  intro i hr2
  cases hw1 : r1.writeSet i with
  | false => exact applyRule_unchanged_outside_write r1 g hw1
  | true => exact False.elim (hInd.2.2 i ⟨hr2, hw1⟩)

private theorem parallelIndependent_preserves_read_left {n : Nat} {V : Type}
    {r1 r2 : DpoRule n V} (hInd : ParallelIndependent r1 r2) (g : Fin n → Option V) :
    ∀ i : Fin n, r1.readSet i = true → applyRule r2 g i = g i := by
  intro i hr1
  cases hw2 : r2.writeSet i with
  | false => exact applyRule_unchanged_outside_write r2 g hw2
  | true => exact False.elim (hInd.2.1 i ⟨hr1, hw2⟩)

private theorem applyRule_of_guard_false {n : Nat} {V : Type}
    (r : DpoRule n V) (g : Fin n → Option V) (hg : r.guard g = false) :
    applyRule r g = g := by
  unfold applyRule
  simp [hg]

private theorem applyRule_of_guard_true {n : Nat} {V : Type}
    (r : DpoRule n V) (g : Fin n → Option V) (hg : r.guard g = true) (i : Fin n) :
    applyRule r g i =
      (if r.deleteSet i then none
       else if r.writeSet i then r.writeVal g i
       else g i) := by
  unfold applyRule
  simp [hg]

private theorem applyRule_commute_of_parallelIndependent {n : Nat} {V : Type}
    (r1 r2 : DpoRule n V) (g : Fin n → Option V) (hInd : ParallelIndependent r1 r2) :
    applyRule r2 (applyRule r1 g) = applyRule r1 (applyRule r2 g) := by
  have hRead2 := parallelIndependent_preserves_read_right hInd g
  have hRead1 := parallelIndependent_preserves_read_left hInd g
  have hGuard2 : r2.guard (applyRule r1 g) = r2.guard g :=
    r2.guard_local (applyRule r1 g) g hRead2
  have hGuard1 : r1.guard (applyRule r2 g) = r1.guard g :=
    r1.guard_local (applyRule r2 g) g hRead1
  have hVal2 : ∀ i, r2.writeVal (applyRule r1 g) i = r2.writeVal g i :=
    r2.writeVal_local (applyRule r1 g) g hRead2
  have hVal1 : ∀ i, r1.writeVal (applyRule r2 g) i = r1.writeVal g i :=
    r1.writeVal_local (applyRule r2 g) g hRead1
  cases hg1 : r1.guard g with
  | false =>
    rw [applyRule_of_guard_false r1 g hg1]
    rw [applyRule_of_guard_false r1 (applyRule r2 g) (hGuard1.trans hg1)]
  | true =>
    cases hg2 : r2.guard g with
    | false =>
      rw [applyRule_of_guard_false r2 g hg2]
      rw [applyRule_of_guard_false r2 (applyRule r1 g) (hGuard2.trans hg2)]
    | true =>
      funext i
      rw [applyRule_of_guard_true r2 (applyRule r1 g) (hGuard2.trans hg2) i]
      rw [applyRule_of_guard_true r1 (applyRule r2 g) (hGuard1.trans hg1) i]
      rw [applyRule_of_guard_true r1 g hg1 i]
      rw [applyRule_of_guard_true r2 g hg2 i]
      rw [hVal1 i, hVal2 i]
      cases hw1 : r1.writeSet i with
      | false =>
        have hd1 := delete_false_of_write_false r1 hw1
        simp [hd1]
      | true =>
        cases hw2 : r2.writeSet i with
        | false =>
          have hd2 := delete_false_of_write_false r2 hw2
          simp [hd2]
        | true =>
          exact False.elim (hInd.1 i ⟨hw1, hw2⟩)

/-- Concrete rule performing a static write of `some 0` to slot `0`. On host state `fun _ => some 0`,
    this is a static same-value write whose dynamic diff is empty. -/
def dpoWitnessSameValueRule : DpoRule 1 Nat where
  readSet := fun _ => false
  writeSet := fun _ => true
  deleteSet := fun _ => false
  delete_sub_write := fun _ h => False.elim (by cases h)
  guard := fun _ => true
  guard_local := fun _ _ _ => rfl
  writeVal := fun _ _ => some 0
  writeVal_local := fun _ _ _ _ => rfl

/-- Concrete competing rule performing a static write of `some 1` to slot `0`. -/
def dpoWitnessOverwriteRule : DpoRule 1 Nat where
  readSet := fun _ => false
  writeSet := fun _ => true
  deleteSet := fun _ => false
  delete_sub_write := fun _ h => False.elim (by cases h)
  guard := fun _ => true
  guard_local := fun _ _ _ => rfl
  writeVal := fun _ _ => some 1
  writeVal_local := fun _ _ _ _ => rfl

/-- Concrete host state with slot `0` initialized to `some 0`. -/
def dpoWitnessHost : Fin 1 → Option Nat :=
  fun _ => some 0

/-- Local Church-Rosser commutation for parallel-independent discrete DPO rewrite rules, paired with
    a concrete witness proving that omitting a static same-value write from the write footprint
    breaks commutation. -/
theorem dpo_independent_commutation :
    (∀ {n : Nat} {V : Type} (r1 r2 : DpoRule n V) (g : Fin n → Option V),
      ParallelIndependent r1 r2 →
      applyRule r2 (applyRule r1 g) = applyRule r1 (applyRule r2 g)) ∧
    (applyRule dpoWitnessSameValueRule dpoWitnessHost = dpoWitnessHost ∧
      DynamicParallelIndependent dpoWitnessSameValueRule dpoWitnessOverwriteRule dpoWitnessHost ∧
      ¬ ParallelIndependent dpoWitnessSameValueRule dpoWitnessOverwriteRule ∧
      applyRule dpoWitnessOverwriteRule (applyRule dpoWitnessSameValueRule dpoWitnessHost) ≠
        applyRule dpoWitnessSameValueRule (applyRule dpoWitnessOverwriteRule dpoWitnessHost)) := by
  refine ⟨fun r1 r2 g hInd => applyRule_commute_of_parallelIndependent r1 r2 g hInd, ?_⟩
  have hSame : applyRule dpoWitnessSameValueRule dpoWitnessHost = dpoWitnessHost := by
    funext i
    rfl
  have hDynEmpty : ∀ i : Fin 1,
      dynamicWriteSet dpoWitnessSameValueRule dpoWitnessHost i = false := by
    intro i
    simp [dynamicWriteSet, hSame]
  have hDynInd : DynamicParallelIndependent dpoWitnessSameValueRule dpoWitnessOverwriteRule
      dpoWitnessHost := by
    refine ⟨?_, ?_, ?_⟩
    · intro i h
      have hf := hDynEmpty i
      rw [hf] at h
      cases h.1
    · intro i h
      cases h.1
    · intro i h
      cases h.1
  have hNotStatic : ¬ ParallelIndependent dpoWitnessSameValueRule dpoWitnessOverwriteRule := by
    intro h
    exact h.1 ⟨0, by decide⟩ ⟨rfl, rfl⟩
  have hNotComm :
      applyRule dpoWitnessOverwriteRule (applyRule dpoWitnessSameValueRule dpoWitnessHost) ≠
        applyRule dpoWitnessSameValueRule (applyRule dpoWitnessOverwriteRule dpoWitnessHost) := by
    intro hEq
    have h0 := congrFun hEq ⟨0, by decide⟩
    simp [applyRule, dpoWitnessSameValueRule, dpoWitnessOverwriteRule] at h0
  exact ⟨hSame, hDynInd, hNotStatic, hNotComm⟩

/-!
## 2. Acyclic Partial-Order Plans: Critical-Path Depth vs Sequential Work
-/

/-- Topological acyclicity invariant for a dependency relation on `Fin n`: every dependency edge
    `i → j` points strictly forward (`i.val < j.val`). -/
def IsTopoDag (n : Nat) (dep : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, dep i j = true → i.val < j.val

/-- Maximum computed predecessor depth over indices `m < bound` that satisfy `dep m j = true`. -/
def maxPredDepth (n : Nat) (dep : Fin n → Fin n → Bool) (depthOf : Nat → Nat) (j : Fin n) :
    Nat → Nat
  | 0 => 0
  | m + 1 =>
    let prev := maxPredDepth n dep depthOf j m
    if hm : m < n then
      if dep ⟨m, hm⟩ j then Nat.max prev (depthOf m) else prev
    else
      prev

/-- Constructive dynamic-programming table computing exact longest-chain depth for every vertex
    `x < k` by pure structural recursion on `k`. -/
def depthTable (n : Nat) (dep : Fin n → Fin n → Bool) : Nat → (Nat → Nat)
  | 0 => fun _ => 0
  | k + 1 =>
    let prev := depthTable n dep k
    fun x =>
      if x = k then
        if hk : k < n then
          1 + maxPredDepth n dep prev ⟨k, hk⟩ k
        else
          0
      else
        prev x

/-- Exact critical-path depth ending at task `j : Fin n`. -/
def nodeDepth (n : Nat) (dep : Fin n → Fin n → Bool) (j : Fin n) : Nat :=
  depthTable n dep n j.val

/-- Maximum value of `f` on `[0, k)`. -/
def maxPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.max (maxPrefix f k) (f k)

/-- Critical-path depth `D` of a finite partial-order plan `(Fin n, dep)` with total work `W = n`. -/
def planDepth (n : Nat) (dep : Fin n → Fin n → Bool) : Nat :=
  maxPrefix (depthTable n dep n) n

/-- Witness that there exists a dependency chain of length `len` ending at task `j`. -/
inductive DepChain {n : Nat} (dep : Fin n → Fin n → Bool) : Fin n → Nat → Prop where
  | single (j : Fin n) : DepChain dep j 1
  | step {i j : Fin n} {len : Nat} : DepChain dep i len → dep i j = true → DepChain dep j (len + 1)

private theorem depthTable_eq_of_lt {n : Nat} {dep : Fin n → Fin n → Bool} :
    ∀ {k x : Nat}, x < k → depthTable n dep (k + 1) x = depthTable n dep k x := by
  intro k x hlt
  have hne : x ≠ k := Nat.ne_of_lt hlt
  simp [depthTable, hne]

private theorem depthTable_stable {n : Nat} {dep : Fin n → Fin n → Bool} :
    ∀ {m k x : Nat}, x < k → k ≤ m → depthTable n dep m x = depthTable n dep k x := by
  intro m
  induction m with
  | zero =>
    intro k x hlt hle
    have hkz : k = 0 := Nat.eq_zero_of_le_zero hle
    omega
  | succ m ih =>
    intro k x hlt hle
    cases Nat.eq_or_lt_of_le hle with
    | inl hEq => rw [hEq]
    | inr hLt =>
      have hkm : k ≤ m := Nat.le_of_lt_succ hLt
      have hxm : x < m := Nat.lt_of_lt_of_le hlt hkm
      rw [depthTable_eq_of_lt hxm, ih hlt hkm]

private theorem depthTable_at_self {n : Nat} {dep : Fin n → Fin n → Bool}
    {k : Nat} (hk : k < n) :
    depthTable n dep (k + 1) k = 1 + maxPredDepth n dep (depthTable n dep k) ⟨k, hk⟩ k := by
  simp [depthTable, hk]

private theorem maxPredDepth_congr {n : Nat} {dep : Fin n → Fin n → Bool}
    {f g : Nat → Nat} {j : Fin n} :
    ∀ (b : Nat), (∀ m, m < b → f m = g m) →
      maxPredDepth n dep f j b = maxPredDepth n dep g j b := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro hfg
    have hPrev : maxPredDepth n dep f j b = maxPredDepth n dep g j b :=
      ih (fun m hm => hfg m (Nat.lt_succ_of_lt hm))
    have hb : f b = g b := hfg b (Nat.lt_succ_self b)
    simp only [maxPredDepth, hPrev, hb]

private theorem nodeDepth_eq_succ_maxPred {n : Nat} {dep : Fin n → Fin n → Bool} (j : Fin n) :
    nodeDepth n dep j = 1 + maxPredDepth n dep (depthTable n dep n) j j.val := by
  unfold nodeDepth
  have hStab : depthTable n dep n j.val = depthTable n dep (j.val + 1) j.val :=
    depthTable_stable (Nat.lt_succ_self j.val) (Nat.succ_le_of_lt j.isLt)
  rw [hStab, depthTable_at_self j.isLt]
  have hCongr :
      maxPredDepth n dep (depthTable n dep j.val) j j.val =
      maxPredDepth n dep (depthTable n dep n) j j.val := by
    apply maxPredDepth_congr
    intro m hm
    exact (depthTable_stable hm (Nat.le_of_lt j.isLt)).symm
  rw [hCongr]

private theorem maxPredDepth_le {n : Nat} {dep : Fin n → Fin n → Bool}
    {depthOf : Nat → Nat} {j : Fin n} {B : Nat} :
    ∀ (b : Nat), (∀ m, m < b → depthOf m ≤ B) → maxPredDepth n dep depthOf j b ≤ B := by
  intro b
  induction b with
  | zero => intro _; exact Nat.zero_le B
  | succ b ih =>
    intro hBound
    have hPrev : maxPredDepth n dep depthOf j b ≤ B :=
      ih (fun m hm => hBound m (Nat.lt_succ_of_lt hm))
    simp only [maxPredDepth]
    split
    · split
      · exact Nat.max_le.mpr ⟨hPrev, hBound b (Nat.lt_succ_self b)⟩
      · exact hPrev
    · exact hPrev

private theorem depthTable_le_succ {n : Nat} {dep : Fin n → Fin n → Bool} :
    ∀ (k x : Nat), x < k → depthTable n dep k x ≤ x + 1 := by
  intro k
  induction k with
  | zero => intro x hx; omega
  | succ k ih =>
    intro x hx
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl hEq =>
      subst hEq
      simp only [depthTable, ite_true]
      split
      · have hMax : maxPredDepth n dep (depthTable n dep x) ⟨x, ‹x < n›⟩ x ≤ x := by
          apply maxPredDepth_le
          intro m hm
          exact Nat.le_trans (ih m hm) (Nat.succ_le_of_lt hm)
        omega
      · exact Nat.zero_le _
    | inr hLt =>
      rw [depthTable_eq_of_lt hLt]
      exact ih x hLt

private theorem maxPrefix_le {f : Nat → Nat} {B : Nat} :
    ∀ (k : Nat), (∀ x, x < k → f x ≤ B) → maxPrefix f k ≤ B := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le B
  | succ k ih =>
    intro hB
    simp only [maxPrefix]
    exact Nat.max_le.mpr ⟨ih (fun x hx => hB x (Nat.lt_succ_of_lt hx)), hB k (Nat.lt_succ_self k)⟩

private theorem le_maxPrefix {f : Nat → Nat} :
    ∀ {k x : Nat}, x < k → f x ≤ maxPrefix f k := by
  intro k
  induction k with
  | zero => intro x hx; omega
  | succ k ih =>
    intro x hx
    simp only [maxPrefix]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl hEq =>
      subst hEq
      exact Nat.le_max_right _ _
    | inr hLt =>
      exact Nat.le_trans (ih hLt) (Nat.le_max_left _ _)

private theorem maxPrefix_attained {f : Nat → Nat} :
    ∀ (k : Nat), 0 < k → ∃ x, x < k ∧ f x = maxPrefix f k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      simp [maxPrefix]
    | succ m =>
      rcases ih (Nat.succ_pos m) with ⟨x, hx, hEq⟩
      rw [show maxPrefix f (m + 1 + 1) = Nat.max (maxPrefix f (m + 1)) (f (m + 1)) from rfl]
      by_cases hCmp : maxPrefix f (m + 1) ≤ f (m + 1)
      · refine ⟨m + 1, Nat.lt_succ_self (m + 1), ?_⟩
        exact (Nat.max_eq_right hCmp).symm
      · refine ⟨x, Nat.lt_succ_of_lt hx, ?_⟩
        have hLt : f (m + 1) ≤ maxPrefix f (m + 1) := Nat.le_of_not_ge hCmp
        have hMax : Nat.max (maxPrefix f (m + 1)) (f (m + 1)) = maxPrefix f (m + 1) :=
          Nat.max_eq_left hLt
        rw [hMax, hEq]

private theorem maxPredDepth_ge_of_dep {n : Nat} {dep : Fin n → Fin n → Bool}
    {depthOf : Nat → Nat} {i j : Fin n} (hDep : dep i j = true) :
    ∀ (b : Nat), i.val < b → depthOf i.val ≤ maxPredDepth n dep depthOf j b := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hlt
    simp only [maxPredDepth]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl hEq =>
      have hb : b < n := hEq ▸ i.isLt
      have hDepB : dep ⟨b, hb⟩ j = true := by
        have hFin : (⟨b, hb⟩ : Fin n) = i := Fin.ext hEq.symm
        rw [hFin]
        exact hDep
      simp only [hb, dite_true, hDepB, ite_true]
      rw [hEq]
      exact Nat.le_max_right _ _
    | inr hLt =>
      have hPrev := ih hLt
      split
      · split
        · exact Nat.le_trans hPrev (Nat.le_max_left _ _)
        · exact hPrev
      · exact hPrev

private theorem maxPredDepth_pos_attained {n : Nat} {dep : Fin n → Fin n → Bool}
    {depthOf : Nat → Nat} {j : Fin n} :
    ∀ (b : Nat), 0 < maxPredDepth n dep depthOf j b →
      ∃ i : Fin n, i.val < b ∧ dep i j = true ∧ depthOf i.val = maxPredDepth n dep depthOf j b := by
  intro b
  induction b with
  | zero =>
    intro hPos
    simp [maxPredDepth] at hPos
  | succ b ih =>
    intro hPos
    simp only [maxPredDepth] at hPos ⊢
    by_cases hb : b < n
    · simp only [hb, dite_true] at hPos ⊢
      cases hDep : dep ⟨b, hb⟩ j with
      | false =>
        simp only [hDep, Bool.false_eq_true, ite_false] at hPos ⊢
        rcases ih hPos with ⟨i, hiLt, hiDep, hiEq⟩
        exact ⟨i, Nat.lt_succ_of_lt hiLt, hiDep, hiEq⟩
      | true =>
        simp only [hDep, ite_true] at hPos ⊢
        by_cases hCmp : maxPredDepth n dep depthOf j b ≤ depthOf b
        · refine ⟨⟨b, hb⟩, Nat.lt_succ_self b, hDep, ?_⟩
          exact (Nat.max_eq_right hCmp).symm
        · have hLe : depthOf b ≤ maxPredDepth n dep depthOf j b := Nat.le_of_not_ge hCmp
          have hMax : Nat.max (maxPredDepth n dep depthOf j b) (depthOf b) =
              maxPredDepth n dep depthOf j b := Nat.max_eq_left hLe
          rw [hMax] at hPos ⊢
          rcases ih hPos with ⟨i, hiLt, hiDep, hiEq⟩
          exact ⟨i, Nat.lt_succ_of_lt hiLt, hiDep, hiEq⟩
    · simp only [hb, dite_false] at hPos ⊢
      rcases ih hPos with ⟨i, hiLt, hiDep, hiEq⟩
      exact ⟨i, Nat.lt_succ_of_lt hiLt, hiDep, hiEq⟩

private theorem nodeDepth_edge_step {n : Nat} {dep : Fin n → Fin n → Bool}
    (hDag : IsTopoDag n dep) {i j : Fin n} (hDep : dep i j = true) :
    nodeDepth n dep i + 1 ≤ nodeDepth n dep j := by
  have hlt : i.val < j.val := hDag i j hDep
  rw [nodeDepth_eq_succ_maxPred j]
  have hGe : depthTable n dep n i.val ≤ maxPredDepth n dep (depthTable n dep n) j j.val :=
    maxPredDepth_ge_of_dep hDep j.val hlt
  change depthTable n dep n i.val + 1 ≤ 1 + maxPredDepth n dep (depthTable n dep n) j j.val
  omega

private theorem nodeDepth_pos {n : Nat} {dep : Fin n → Fin n → Bool} (j : Fin n) :
    1 ≤ nodeDepth n dep j := by
  rw [nodeDepth_eq_succ_maxPred j]
  omega

private theorem depChain_le_nodeDepth {n : Nat} {dep : Fin n → Fin n → Bool}
    (hDag : IsTopoDag n dep) {j : Fin n} {len : Nat} (hChain : DepChain dep j len) :
    len ≤ nodeDepth n dep j := by
  induction hChain with
  | single v => exact nodeDepth_pos v
  | step _ hDep ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (nodeDepth_edge_step hDag hDep)

private theorem nodeDepth_chain_attained_aux {n : Nat} {dep : Fin n → Fin n → Bool} :
    ∀ (k : Nat) (j : Fin n), j.val < k → DepChain dep j (nodeDepth n dep j) := by
  intro k
  induction k with
  | zero => intro j hj; exact False.elim (Nat.not_lt_zero j.val hj)
  | succ k ih =>
    intro j hj
    rw [nodeDepth_eq_succ_maxPred j]
    cases hMax : maxPredDepth n dep (depthTable n dep n) j j.val with
    | zero =>
      exact DepChain.single j
    | succ d =>
      have hPos : 0 < maxPredDepth n dep (depthTable n dep n) j j.val := by
        rw [hMax]
        exact Nat.succ_pos d
      rcases maxPredDepth_pos_attained j.val hPos with ⟨i, hiLt, hiDep, hiEq⟩
      have hiK : i.val < k := Nat.lt_of_lt_of_le hiLt (Nat.le_of_lt_succ hj)
      have hChainI : DepChain dep i (nodeDepth n dep i) := ih i hiK
      have hEqI : nodeDepth n dep i = d + 1 := by
        unfold nodeDepth
        rw [hiEq, hMax]
      rw [hEqI] at hChainI
      have hStep := DepChain.step hChainI hiDep
      rw [Nat.add_comm 1 (d + 1)]
      exact hStep

private theorem planDepth_le_work (n : Nat) (dep : Fin n → Fin n → Bool) :
    planDepth n dep ≤ n := by
  unfold planDepth
  apply maxPrefix_le
  intro x hx
  exact Nat.le_trans (depthTable_le_succ n x hx) (Nat.succ_le_of_lt hx)

private theorem maxPredDepth_zero_of_all_false {n : Nat} {dep : Fin n → Fin n → Bool}
    (hAllFalse : ∀ i j : Fin n, dep i j = false) (depthOf : Nat → Nat) (j : Fin n) :
    ∀ (b : Nat), maxPredDepth n dep depthOf j b = 0 := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [maxPredDepth, ih]
    split
    · rw [hAllFalse ⟨b, ‹b < n›⟩ j]
      rfl
    · rfl

private theorem planDepth_independent {n : Nat} {dep : Fin n → Fin n → Bool}
    (hInd : ∀ i j : Fin n, dep i j = false) (hn : 0 < n) :
    planDepth n dep = 1 := by
  have hAllOne : ∀ x, x < n → depthTable n dep n x = 1 := by
    intro x hx
    have hNode := nodeDepth_eq_succ_maxPred (n := n) (dep := dep) ⟨x, hx⟩
    unfold nodeDepth at hNode
    rw [maxPredDepth_zero_of_all_false hInd (depthTable n dep n) ⟨x, hx⟩ x] at hNode
    exact hNode
  have hLe : planDepth n dep ≤ 1 := by
    unfold planDepth
    apply maxPrefix_le
    intro x hx
    rw [hAllOne x hx]
    exact Nat.le_refl 1
  have hGe : 1 ≤ planDepth n dep := by
    have h0 : depthTable n dep n 0 ≤ maxPrefix (depthTable n dep n) n := le_maxPrefix hn
    rw [hAllOne 0 hn] at h0
    exact h0
  exact Nat.le_antisymm hLe hGe

/-- Sequential chain dependency relation on `Fin n`: task `i` immediately precedes task `i + 1`. -/
def seqChainDep (n : Nat) (i j : Fin n) : Bool :=
  i.val + 1 == j.val

private theorem seqChainDep_isTopoDag (n : Nat) : IsTopoDag n (seqChainDep n) := by
  intro i j h
  unfold seqChainDep at h
  have hEq : i.val + 1 = j.val := Nat.eq_of_beq_eq_true h
  omega

private theorem seqChain_maxPred_zero {n : Nat} (depthOf : Nat → Nat) (k : Nat) (hk : k < n) :
    ∀ (b : Nat), b < k → maxPredDepth n (seqChainDep n) depthOf ⟨k, hk⟩ b = 0 := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro hlt
    have hPrev := ih (Nat.lt_of_succ_lt hlt)
    simp only [maxPredDepth, hPrev]
    split
    · have hNe : ¬ (b + 1 = k) := by omega
      have hFalse : seqChainDep n ⟨b, ‹b < n›⟩ ⟨k, hk⟩ = false := by
        unfold seqChainDep
        exact beq_false_of_ne hNe
      rw [hFalse]
      rfl
    · rfl

private theorem seqChain_depthTable_eq {n : Nat} :
    ∀ (k : Nat), k ≤ n → ∀ x, x < k → depthTable n (seqChainDep n) k x = x + 1 := by
  intro k
  induction k with
  | zero => intro _ x hx; omega
  | succ k ih =>
    intro hkLe x hx
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl hEq =>
      subst hEq
      have hxLt : x < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self x) hkLe
      rw [depthTable_at_self hxLt]
      cases x with
      | zero => rfl
      | succ m =>
        have hmLt : m < n := Nat.lt_trans (Nat.lt_succ_self m) hxLt
        simp only [maxPredDepth, hmLt, dite_true]
        have hDepTrue : seqChainDep n ⟨m, hmLt⟩ ⟨m + 1, hxLt⟩ = true := by
          unfold seqChainDep
          exact Nat.beq_refl (m + 1)
        rw [hDepTrue]
        simp only [ite_true]
        have hPrevZero := seqChain_maxPred_zero (depthTable n (seqChainDep n) (m + 1)) (m + 1)
          hxLt m (Nat.lt_succ_self m)
        rw [hPrevZero]
        have hPrevVal := ih (Nat.le_of_lt hkLe) m (Nat.lt_succ_self m)
        rw [hPrevVal]
        simp [Nat.max_eq_right, Nat.add_comm]
    | inr hLt =>
      rw [depthTable_eq_of_lt hLt]
      exact ih (Nat.le_of_lt hkLe) x hLt

private theorem planDepth_seqChain (n : Nat) : planDepth n (seqChainDep n) = n := by
  cases n with
  | zero => rfl
  | succ m =>
    have hLe : planDepth (m + 1) (seqChainDep (m + 1)) ≤ m + 1 :=
      planDepth_le_work (m + 1) (seqChainDep (m + 1))
    have hGe : m + 1 ≤ planDepth (m + 1) (seqChainDep (m + 1)) := by
      have hLast : depthTable (m + 1) (seqChainDep (m + 1)) (m + 1) m ≤
          planDepth (m + 1) (seqChainDep (m + 1)) :=
        le_maxPrefix (Nat.lt_succ_self m)
      rw [seqChain_depthTable_eq (m + 1) (Nat.le_refl _) m (Nat.lt_succ_self m)] at hLast
      exact hLast
    exact Nat.le_antisymm hLe hGe

/-- Fundamental partial-order plan theorem:
    (1) critical-path depth never exceeds sequential work (`D ≤ W`),
    (2) for any topologically acyclic DAG, `planDepth` is the exact longest dependency chain length
        (upper bound on all chains and attained by an explicit critical chain when `n > 0`),
    (3) mutually independent tasks achieve constant depth `D = 1`,
    (4) a sequential chain achieves full sequential depth `D = n`. -/
theorem partial_order_depth_le_work_and_critical_path :
    (∀ (n : Nat) (dep : Fin n → Fin n → Bool), planDepth n dep ≤ n) ∧
    (∀ (n : Nat) (dep : Fin n → Fin n → Bool), IsTopoDag n dep →
      (∀ (j : Fin n) (len : Nat), DepChain dep j len → len ≤ planDepth n dep) ∧
      (0 < n → ∃ j : Fin n, DepChain dep j (planDepth n dep))) ∧
    (∀ (n : Nat) (dep : Fin n → Fin n → Bool),
      (∀ i j : Fin n, dep i j = false) → 0 < n → planDepth n dep = 1) ∧
    (∀ (n : Nat), IsTopoDag n (seqChainDep n) ∧ planDepth n (seqChainDep n) = n) := by
  refine ⟨planDepth_le_work, ?_, fun _ _ hInd hn => planDepth_independent hInd hn,
    fun n => ⟨seqChainDep_isTopoDag n, planDepth_seqChain n⟩⟩
  intro n dep hDag
  constructor
  · intro j len hChain
    have hNode := depChain_le_nodeDepth hDag hChain
    have hPlan : nodeDepth n dep j ≤ planDepth n dep := le_maxPrefix j.isLt
    exact Nat.le_trans hNode hPlan
  · intro hn
    rcases maxPrefix_attained n hn with ⟨x, hx, hEq⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    have hAtt := nodeDepth_chain_attained_aux (dep := dep) n ⟨x, hx⟩ hx
    unfold planDepth
    rw [← hEq]
    exact hAtt

/-!
## 3. Discrete Cospans and Constructive Pushout Composition Associativity
-/

/-- Discrete cospan `I → apex ← O` with explicit left and right boundary legs. -/
structure DiscreteCospan (I O : Type) where
  apex : Type
  left : I → apex
  right : O → apex

/-- Generating gluing relation for the constructive pushout of `A ← B → C`. -/
inductive PushoutRel {A B C : Type} (f : B → A) (g : B → C) : Sum A C → Sum A C → Prop where
  | glue (b : B) : PushoutRel f g (Sum.inl (f b)) (Sum.inr (g b))

/-- Constructive pushout `A +_B C` built directly via `Quot` (uses only `Quot.sound`). -/
def Pushout {A B C : Type} (f : B → A) (g : B → C) : Type :=
  Quot (PushoutRel f g)

/-- Left coprojection into `Pushout f g`. -/
def pushoutInl {A B C : Type} {f : B → A} {g : B → C} (a : A) : Pushout f g :=
  Quot.mk (PushoutRel f g) (Sum.inl a)

/-- Right coprojection into `Pushout f g`. -/
def pushoutInr {A B C : Type} {f : B → A} {g : B → C} (c : C) : Pushout f g :=
  Quot.mk (PushoutRel f g) (Sum.inr c)

private theorem pushout_glue {A B C : Type} {f : B → A} {g : B → C} (b : B) :
    pushoutInl (f := f) (g := g) (f b) = pushoutInr (f := f) (g := g) (g b) :=
  Quot.sound (PushoutRel.glue b)

/-- Universal mediating map out of a constructive pushout. -/
def pushoutLift {A B C D : Type} {f : B → A} {g : B → C}
    (u : A → D) (v : C → D) (h : ∀ b : B, u (f b) = v (g b)) :
    Pushout f g → D :=
  Quot.lift (Sum.elim u v) (by
    intro x y r
    cases r with
    | glue b => exact h b)

/-- Sequential composition `c1 ; c2` of discrete cospans along their shared boundary `M`. -/
def cospanComp {I M O : Type} (c1 : DiscreteCospan I M) (c2 : DiscreteCospan M O) :
    DiscreteCospan I O where
  apex := Pushout c1.right c2.left
  left := fun i => pushoutInl (c1.left i)
  right := fun o => pushoutInr (c2.right o)

/-- Identity discrete cospan on boundary `I`. -/
def idCospan (I : Type) : DiscreteCospan I I where
  apex := I
  left := id
  right := id

/-- Exact boundary-commuting apex bijection between two discrete cospans sharing boundaries `I, O`. -/
structure CospanIso {I O : Type} (c d : DiscreteCospan I O) where
  toFun : c.apex → d.apex
  invFun : d.apex → c.apex
  left_inv : ∀ x : c.apex, invFun (toFun x) = x
  right_inv : ∀ y : d.apex, toFun (invFun y) = y
  comm_left : ∀ i : I, toFun (c.left i) = d.left i
  comm_right : ∀ o : O, toFun (c.right o) = d.right o
  inv_comm_left : ∀ i : I, invFun (d.left i) = c.left i
  inv_comm_right : ∀ o : O, invFun (d.right o) = c.right o

/-- Explicit associator bijection `(c1 ; c2) ; c3 ≅ c1 ; (c2 ; c3)` commuting with both boundaries. -/
def cospanAssocIso {A B C D : Type}
    (c1 : DiscreteCospan A B) (c2 : DiscreteCospan B C) (c3 : DiscreteCospan C D) :
    CospanIso (cospanComp (cospanComp c1 c2) c3) (cospanComp c1 (cospanComp c2 c3)) :=
  let toFun : (cospanComp (cospanComp c1 c2) c3).apex → (cospanComp c1 (cospanComp c2 c3)).apex :=
    pushoutLift
      (pushoutLift
        (fun m1 => pushoutInl m1)
        (fun m2 => pushoutInr (pushoutInl m2))
        (fun b => pushout_glue b))
      (fun m3 => pushoutInr (pushoutInr m3))
      (fun c => congrArg pushoutInr (pushout_glue c))
  let invFun : (cospanComp c1 (cospanComp c2 c3)).apex → (cospanComp (cospanComp c1 c2) c3).apex :=
    pushoutLift
      (fun m1 => pushoutInl (pushoutInl m1))
      (pushoutLift
        (fun m2 => pushoutInl (pushoutInr m2))
        (fun m3 => pushoutInr m3)
        (fun c => pushout_glue c))
      (fun b => congrArg pushoutInl (pushout_glue b))
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro x
      induction x using Quot.ind with
      | _ s =>
        cases s with
        | inl p12 =>
          induction p12 using Quot.ind with
          | _ s12 =>
            cases s12 with
            | inl m1 => rfl
            | inr m2 => rfl
        | inr m3 => rfl
    right_inv := by
      intro y
      induction y using Quot.ind with
      | _ s =>
        cases s with
        | inl m1 => rfl
        | inr p23 =>
          induction p23 using Quot.ind with
          | _ s23 =>
            cases s23 with
            | inl m2 => rfl
            | inr m3 => rfl
    comm_left := fun _ => rfl
    comm_right := fun _ => rfl
    inv_comm_left := fun _ => rfl
    inv_comm_right := fun _ => rfl }

/-- Explicit left-unitor bijection `idCospan A ; c ≅ c`. -/
def cospanLeftUnitIso {A B : Type} (c : DiscreteCospan A B) :
    CospanIso (cospanComp (idCospan A) c) c :=
  let toFun : (cospanComp (idCospan A) c).apex → c.apex :=
    pushoutLift c.left id (fun _ => rfl)
  let invFun : c.apex → (cospanComp (idCospan A) c).apex :=
    pushoutInr
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro x
      induction x using Quot.ind with
      | _ s =>
        cases s with
        | inl a => exact (pushout_glue a).symm
        | inr m => rfl
    right_inv := fun _ => rfl
    comm_left := fun _ => rfl
    comm_right := fun _ => rfl
    inv_comm_left := fun a => (pushout_glue a).symm
    inv_comm_right := fun _ => rfl }

/-- Explicit right-unitor bijection `c ; idCospan B ≅ c`. -/
def cospanRightUnitIso {A B : Type} (c : DiscreteCospan A B) :
    CospanIso (cospanComp c (idCospan B)) c :=
  let toFun : (cospanComp c (idCospan B)).apex → c.apex :=
    pushoutLift id c.right (fun _ => rfl)
  let invFun : c.apex → (cospanComp c (idCospan B)).apex :=
    pushoutInl
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro x
      induction x using Quot.ind with
      | _ s =>
        cases s with
        | inl m => rfl
        | inr b => exact pushout_glue b
    right_inv := fun _ => rfl
    comm_left := fun _ => rfl
    comm_right := fun _ => rfl
    inv_comm_left := fun _ => rfl
    inv_comm_right := fun b => pushout_glue b }

/-- Cospan composition via constructive pushouts is associative and unital up to exact
    boundary-commuting apex bijection `(c1 ; c2) ; c3 ≅ c1 ; (c2 ; c3)`. -/
theorem cospan_composition_associative :
    (∀ {A B C D : Type}
      (c1 : DiscreteCospan A B) (c2 : DiscreteCospan B C) (c3 : DiscreteCospan C D),
      Nonempty (CospanIso (cospanComp (cospanComp c1 c2) c3)
        (cospanComp c1 (cospanComp c2 c3)))) ∧
    (∀ {A B : Type} (c : DiscreteCospan A B),
      Nonempty (CospanIso (cospanComp (idCospan A) c) c) ∧
      Nonempty (CospanIso (cospanComp c (idCospan B)) c)) := by
  exact ⟨fun c1 c2 c3 => ⟨cospanAssocIso c1 c2 c3⟩,
    fun c => ⟨⟨cospanLeftUnitIso c⟩, ⟨cospanRightUnitIso c⟩⟩⟩

/-!
## 4. Finite Boolean-Provenance / Witness-Set Quantale and Lawvere Residuation
-/

/-- Constructive finite Boolean provenance / witness set over `n` atomic witnesses. -/
abbrev Provenance (n : Nat) := Fin n → Bool

/-- Pointwise inclusion order `a ≤ b` on finite witness sets (`a ⊆ b`). -/
def provLe {n : Nat} (a b : Provenance n) : Prop :=
  ∀ i : Fin n, a i = true → b i = true

/-- Empty provenance (bottom element `⊥`). -/
def provBot (n : Nat) : Provenance n :=
  fun _ => false

/-- Full provenance (monoidal unit `1` / top element `⊤`). -/
def provOne (n : Nat) : Provenance n :=
  fun _ => true

/-- Quantale join `a ⊕ b` (pointwise disjunction / union of witness sets). -/
def provJoin {n : Nat} (a b : Provenance n) : Provenance n :=
  fun i => a i || b i

/-- Finite supremum join `⨁ xs` over an arbitrary list of provenance sets. -/
def provJoinList {n : Nat} : List (Provenance n) → Provenance n
  | [] => provBot n
  | x :: xs => provJoin x (provJoinList xs)

/-- Quantale tensor `a ⊗ b` (pointwise conjunction / intersection of witness sets). -/
def provTensor {n : Nat} (a b : Provenance n) : Provenance n :=
  fun i => a i && b i

/-- Lawvere / Heyting residuation `a ⊸ c` (`¬a ∨ c`) adjoint to `provTensor`. -/
def provResid {n : Nat} (a c : Provenance n) : Provenance n :=
  fun i => (!a i) || c i

private theorem provTensor_joinList {n : Nat} (a : Provenance n) (xs : List (Provenance n)) :
    provTensor a (provJoinList xs) = provJoinList (xs.map (provTensor a)) := by
  induction xs with
  | nil =>
    funext i
    simp [provTensor, provJoinList, provBot]
  | cons x xs ih =>
    funext i
    have hTail := congrFun ih i
    simp only [provJoinList, List.map, provJoin, provTensor] at hTail ⊢
    rw [← hTail]
    cases a i <;> cases x i <;> cases provJoinList xs i <;> rfl

/-- Finite Boolean provenance / witness sets `(Provenance n, provLe, provJoin, provTensor, provOne, provResid)`
    form an exact commutative unital quantale with finite-supremum distributivity and Lawvere
    residuation `provLe (provTensor a b) c ↔ provLe b (provResid a c)`. -/
theorem provenance_quantale_residuation :
    ∀ {n : Nat} (a b c : Provenance n) (xs : List (Provenance n)),
      (provLe a a ∧
       (provLe a b → provLe b c → provLe a c) ∧
       (provLe a b → provLe b a → a = b)) ∧
      (provTensor (provTensor a b) c = provTensor a (provTensor b c) ∧
       provTensor a b = provTensor b a ∧
       provTensor (provOne n) a = a ∧
       provTensor a (provOne n) = a) ∧
      (provTensor a (provJoin b c) = provJoin (provTensor a b) (provTensor a c) ∧
       provTensor (provJoin a b) c = provJoin (provTensor a c) (provTensor b c) ∧
       provTensor a (provBot n) = provBot n ∧
       provTensor a (provJoinList xs) = provJoinList (xs.map (provTensor a))) ∧
      (provLe (provJoin a b) c ↔ provLe a c ∧ provLe b c) ∧
      (provLe (provTensor a b) c ↔ provLe b (provResid a c)) := by
  intro n a b c xs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ h => h, fun hab hbc i ha => hbc i (hab i ha), ?_⟩
    intro hab hba
    funext i
    cases ha : a i with
    | false =>
      cases hb : b i with
      | false => rfl
      | true =>
        have h := hba i hb
        rw [ha] at h
        cases h
    | true =>
      exact (hab i ha).symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; dsimp only [provTensor]; cases a i <;> cases b i <;> cases c i <;> rfl
    · funext i; dsimp only [provTensor]; cases a i <;> cases b i <;> rfl
    · funext i; dsimp only [provTensor, provOne]; cases a i <;> rfl
    · funext i; dsimp only [provTensor, provOne]; cases a i <;> rfl
  · refine ⟨?_, ?_, ?_, provTensor_joinList a xs⟩
    · funext i; dsimp only [provTensor, provJoin]; cases a i <;> cases b i <;> cases c i <;> rfl
    · funext i; dsimp only [provTensor, provJoin]; cases a i <;> cases b i <;> cases c i <;> rfl
    · funext i; dsimp only [provTensor, provBot]; cases a i <;> rfl
  · constructor
    · intro h
      refine ⟨fun i ha => h i ?_, fun i hb => h i ?_⟩
      · simp [provJoin, ha]
      · simp [provJoin, hb]
    · intro ⟨hac, hbc⟩ i hab
      simp only [provJoin] at hab
      cases ha : a i with
      | true => exact hac i ha
      | false =>
        rw [ha] at hab
        exact hbc i hab
  · constructor
    · intro h i hb
      simp only [provResid]
      cases ha : a i with
      | false => rfl
      | true =>
        have hc : c i = true := h i (by simp [provTensor, ha, hb])
        simp [hc]
    · intro h i hab
      simp only [provTensor] at hab
      cases ha : a i with
      | false =>
        rw [ha] at hab
        cases hab
      | true =>
        rw [ha] at hab
        have hr := h i hab
        simp only [provResid, ha] at hr
        exact hr

end Link
