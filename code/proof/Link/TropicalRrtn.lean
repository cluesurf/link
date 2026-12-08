import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Exact Integer Tropical Max-Plus and Min-Plus Affine `1`-Lipschitz Stability
-/

/-- Exact maximum over a nonempty `Fin (n + 1)`-indexed integer vector. -/
def tropFinMax : {n : Nat} → (Fin (n + 1) → Int) → Int
  | 0, g => g ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, g =>
    max (tropFinMax (fun j : Fin (n + 1) => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
        (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)

/-- Exact minimum over a nonempty `Fin (n + 1)`-indexed integer vector. -/
def tropFinMin : {n : Nat} → (Fin (n + 1) → Int) → Int
  | 0, g => g ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, g =>
    min (tropFinMin (fun j : Fin (n + 1) => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
        (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)

/-- Exact integer tropical max-plus affine operator `(W ⊗ x) ⊕ b` on nonempty `Fin (n + 1)` input. -/
def tropMaxAffine {m n : Nat}
    (W : Fin m → Fin (n + 1) → Int) (b : Fin m → Int)
    (x : Fin (n + 1) → Int) (i : Fin m) : Int :=
  max (b i) (tropFinMax (fun j => W i j + x j))

/-- Exact integer tropical min-plus affine operator `(W ⊗' x) ⊕' b` on nonempty `Fin (n + 1)` input. -/
def tropMinAffine {m n : Nat}
    (W : Fin m → Fin (n + 1) → Int) (b : Fin m → Int)
    (x : Fin (n + 1) → Int) (i : Fin m) : Int :=
  min (b i) (tropFinMin (fun j => W i j + x j))

/-- Exact integer directed Lawvere `L_∞` bound: `∀ k, y k - x k ≤ D`. -/
def intDirectedLe {n : Nat} (x y : Fin n → Int) (D : Int) : Prop :=
  ∀ k : Fin n, y k - x k ≤ D

/-- Exact integer symmetric `L_∞` distance bound: `∀ k, -D ≤ y k - x k ∧ y k - x k ≤ D`. -/
def intLInfLe {n : Nat} (x y : Fin n → Int) (D : Int) : Prop :=
  ∀ k : Fin n, -D ≤ y k - x k ∧ y k - x k ≤ D

private theorem le_tropFinMax : {n : Nat} → (g : Fin (n + 1) → Int) → (j : Fin (n + 1)) →
    g j ≤ tropFinMax g
  | 0, g, j => by
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext
      have := j.isLt
      omega
    rw [hj]
    exact Int.le_refl _
  | n + 1, g, j => by
    dsimp only [tropFinMax]
    by_cases hLt : j.val < n + 1
    · have hRec := le_tropFinMax
        (fun k : Fin (n + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        ⟨j.val, hLt⟩
      have hEq : g ⟨j.val, Nat.lt_succ_of_lt hLt⟩ = g j := by
        congr 1
      rw [hEq] at hRec
      omega
    · have hj : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        dsimp only
        have := j.isLt
        omega
      rw [hj]
      omega

private theorem tropFinMax_le : {n : Nat} → (g : Fin (n + 1) → Int) → (B : Int) →
    (∀ j : Fin (n + 1), g j ≤ B) → tropFinMax g ≤ B
  | 0, g, B, h => h ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, g, B, h => by
    dsimp only [tropFinMax]
    have hLeft := tropFinMax_le
      (fun k : Fin (n + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      B
      (fun k => h ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    have hRight := h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    omega

private theorem tropFinMin_le : {n : Nat} → (g : Fin (n + 1) → Int) → (j : Fin (n + 1)) →
    tropFinMin g ≤ g j
  | 0, g, j => by
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext
      have := j.isLt
      omega
    rw [hj]
    exact Int.le_refl _
  | n + 1, g, j => by
    dsimp only [tropFinMin]
    by_cases hLt : j.val < n + 1
    · have hRec := tropFinMin_le
        (fun k : Fin (n + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        ⟨j.val, hLt⟩
      have hEq : g ⟨j.val, Nat.lt_succ_of_lt hLt⟩ = g j := by
        congr 1
      rw [hEq] at hRec
      omega
    · have hj : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        dsimp only
        have := j.isLt
        omega
      rw [hj]
      omega

private theorem le_tropFinMin : {n : Nat} → (g : Fin (n + 1) → Int) → (B : Int) →
    (∀ j : Fin (n + 1), B ≤ g j) → B ≤ tropFinMin g
  | 0, g, B, h => h ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, g, B, h => by
    dsimp only [tropFinMin]
    have hLeft := le_tropFinMin
      (fun k : Fin (n + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      B
      (fun k => h ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    have hRight := h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    omega

private theorem tropMaxAffine_directed {m n : Nat}
    (W : Fin m → Fin (n + 1) → Int) (b : Fin m → Int)
    (x y : Fin (n + 1) → Int) (D : Int) (hD : 0 ≤ D)
    (hBound : intDirectedLe x y D) :
    intDirectedLe (tropMaxAffine W b x) (tropMaxAffine W b y) D := by
  intro i
  unfold tropMaxAffine
  have hMaxBound :
      tropFinMax (fun j => W i j + y j) ≤ max (b i) (tropFinMax (fun j => W i j + x j)) + D := by
    apply tropFinMax_le
    intro j
    have hj := hBound j
    have hLe := le_tropFinMax (fun k => W i k + x k) j
    omega
  omega

private theorem tropMinAffine_directed {m n : Nat}
    (W : Fin m → Fin (n + 1) → Int) (b : Fin m → Int)
    (x y : Fin (n + 1) → Int) (D : Int) (hD : 0 ≤ D)
    (hBound : intDirectedLe x y D) :
    intDirectedLe (tropMinAffine W b x) (tropMinAffine W b y) D := by
  intro i
  unfold tropMinAffine
  have hMinBound :
      min (b i) (tropFinMin (fun j => W i j + y j)) - D ≤ tropFinMin (fun j => W i j + x j) := by
    apply le_tropFinMin
    intro j
    have hj := hBound j
    have hLe := tropFinMin_le (fun k => W i k + y k) j
    omega
  omega

/-- Exact Integer Tropical Affine `1`-Lipschitz Theorem:
Both `tropMaxAffine` and `tropMinAffine` are universally:
1. Order-preserving (`(∀ j, x j ≤ y j) → ∀ i, f x i ≤ f y i`).
2. Directed Lawvere `1`-Lipschitz (`0 ≤ D → (∀ j, y j - x j ≤ D) → ∀ i, f y i - f x i ≤ D`).
3. Symmetric `L_∞` `1`-Lipschitz (`(∀ j, -D ≤ y j - x j ∧ y j - x j ≤ D) → ∀ i, -D ≤ f y i - f x i ∧ f y i - f x i ≤ D`). -/
theorem tropical_affine_one_lipschitz {m n : Nat}
    (W : Fin m → Fin (n + 1) → Int) (b : Fin m → Int) :
    (∀ x y : Fin (n + 1) → Int,
      (∀ j, x j ≤ y j) → ∀ i, tropMaxAffine W b x i ≤ tropMaxAffine W b y i) ∧
    (∀ (x y : Fin (n + 1) → Int) (D : Int), 0 ≤ D →
      intDirectedLe x y D → intDirectedLe (tropMaxAffine W b x) (tropMaxAffine W b y) D) ∧
    (∀ (x y : Fin (n + 1) → Int) (D : Int),
      intLInfLe x y D → intLInfLe (tropMaxAffine W b x) (tropMaxAffine W b y) D) ∧
    (∀ x y : Fin (n + 1) → Int,
      (∀ j, x j ≤ y j) → ∀ i, tropMinAffine W b x i ≤ tropMinAffine W b y i) ∧
    (∀ (x y : Fin (n + 1) → Int) (D : Int), 0 ≤ D →
      intDirectedLe x y D → intDirectedLe (tropMinAffine W b x) (tropMinAffine W b y) D) ∧
    (∀ (x y : Fin (n + 1) → Int) (D : Int),
      intLInfLe x y D → intLInfLe (tropMinAffine W b x) (tropMinAffine W b y) D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hLe i
    have hDir : intDirectedLe y x 0 := by
      intro j
      have := hLe j
      omega
    have hOut := tropMaxAffine_directed W b y x 0 (Int.le_refl 0) hDir i
    omega
  · intro x y D hD hBound
    exact tropMaxAffine_directed W b x y D hD hBound
  · intro x y D hBound
    have hD : 0 ≤ D := by
      have h0 := hBound ⟨0, Nat.zero_lt_succ n⟩
      omega
    have hFwd := tropMaxAffine_directed W b x y D hD (fun j => (hBound j).2)
    have hRev := tropMaxAffine_directed W b y x D hD (fun j => by have := (hBound j).1; omega)
    intro i
    have hf := hFwd i
    have hr := hRev i
    exact ⟨by omega, by omega⟩
  · intro x y hLe i
    have hDir : intDirectedLe y x 0 := by
      intro j
      have := hLe j
      omega
    have hOut := tropMinAffine_directed W b y x 0 (Int.le_refl 0) hDir i
    omega
  · intro x y D hD hBound
    exact tropMinAffine_directed W b x y D hD hBound
  · intro x y D hBound
    have hD : 0 ≤ D := by
      have h0 := hBound ⟨0, Nat.zero_lt_succ n⟩
      omega
    have hFwd := tropMinAffine_directed W b x y D hD (fun j => (hBound j).2)
    have hRev := tropMinAffine_directed W b y x D hD (fun j => by have := (hBound j).1; omega)
    intro i
    have hf := hFwd i
    have hr := hRev i
    exact ⟨by omega, by omega⟩

/-!
## 2. Arbitrary-Depth Recurrent Tropical Block Stability and Adaptive Fixed-Point Halt
-/

/-- Directed Lawvere `1`-Lipschitz property for a recurrent block `F : (Fin n → Int) → (Fin n → Int)`. -/
def IsDirectedOneLip {n : Nat} (F : (Fin n → Int) → (Fin n → Int)) : Prop :=
  ∀ (x y : Fin n → Int) (D : Int), 0 ≤ D → intDirectedLe x y D → intDirectedLe (F x) (F y) D

/-- Symmetric `L_∞` `1`-Lipschitz property for a recurrent block `F : (Fin n → Int) → (Fin n → Int)`. -/
def IsLInfOneLip {n : Nat} (F : (Fin n → Int) → (Fin n → Int)) : Prop :=
  ∀ (x y : Fin n → Int) (D : Int), 0 ≤ D → intLInfLe x y D → intLInfLe (F x) (F y) D

private theorem repeat_succ_apply {α : Type} (F : α → α) (T : Nat) (x : α) :
    Nat.repeat F (T + 1) x = F (Nat.repeat F T x) :=
  rfl

private theorem repeat_fixed_point_add {α : Type} (F : α → α) (T : Nat) (x : α)
    (hFix : F (Nat.repeat F T x) = Nat.repeat F T x) :
    ∀ m : Nat, Nat.repeat F (T + m) x = Nat.repeat F T x
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, repeat_succ_apply, repeat_fixed_point_add F T x hFix m, hFix]

/-- Arbitrary-Depth RRTN `1`-Lipschitz and Adaptive Fixed-Point Halt Theorem:
For ANY recurrent block `F : (Fin n → Int) → (Fin n → Int)` satisfying directed Lawvere
`1`-Lipschitzness (which also implies symmetric `L_∞` `1`-Lipschitzness):
1. For EVERY recursion depth `T : Nat`, `Nat.repeat F T` is directed Lawvere `1`-Lipschitz.
2. For EVERY recursion depth `T : Nat`, `Nat.repeat F T` is symmetric `L_∞` `1`-Lipschitz.
3. Whenever adaptive halting detects a fixed point `F (Nat.repeat F T x) = Nat.repeat F T x`,
   every deeper iteration `k ≥ T` produces the exact identical state `Nat.repeat F k x = Nat.repeat F T x`. -/
theorem tropical_rrtn_arbitrary_depth_one_lipschitz {n : Nat}
    (F : (Fin n → Int) → (Fin n → Int))
    (hDir : IsDirectedOneLip F) :
    (∀ T : Nat, IsDirectedOneLip (Nat.repeat F T)) ∧
    (∀ T : Nat, IsLInfOneLip (Nat.repeat F T)) ∧
    (∀ (T : Nat) (x : Fin n → Int),
      F (Nat.repeat F T x) = Nat.repeat F T x →
      ∀ k : Nat, T ≤ k → Nat.repeat F k x = Nat.repeat F T x) := by
  have hRepDir : ∀ T : Nat, IsDirectedOneLip (Nat.repeat F T) := by
    intro T
    induction T with
    | zero =>
      intro x y D _ hBound
      exact hBound
    | succ t ih =>
      intro x y D hD hBound
      rw [repeat_succ_apply, repeat_succ_apply]
      exact hDir (Nat.repeat F t x) (Nat.repeat F t y) D hD (ih x y D hD hBound)
  refine ⟨hRepDir, ?_, ?_⟩
  · intro T x y D hD hBound
    have hFwd := hRepDir T x y D hD (fun j => (hBound j).2)
    have hRev := hRepDir T y x D hD (fun j => by have := (hBound j).1; omega)
    intro i
    have hf := hFwd i
    have hr := hRev i
    exact ⟨by omega, by omega⟩
  · intro T x hFix k hk
    have hEq : T + (k - T) = k := Nat.add_sub_of_le hk
    rw [← hEq]
    exact repeat_fixed_point_add F T x hFix (k - T)

/-!
## 3. Exact Integer Residue-Class Floor-Division Admissibility
-/

/-- Exact Integer Residue-Class Floor-Division Admissibility Theorem:
1. For any positive denominator `d > 0`, non-negative shift `k ≥ 0`, and bound `k ≤ c * d`,
   Euclidean floor division preserves admissibility uniformly across EVERY residue class `a ∈ ℤ`:
   `Int.ediv (a + k) d - Int.ediv a d ≤ c`.
2. Sharpness / residue-class counterexample witness for `d = 2, k = 3, c = 1`:
   at residue `a = 0`, `Int.ediv (0 + 3) 2 - Int.ediv 0 2 = 1 ≤ 1` passes, whereas
   at residue `a = 1`, `Int.ediv (1 + 3) 2 - Int.ediv 1 2 = 2 > 1` violates admissibility. -/
theorem tropical_scale_floor_residue_admissibility :
    (∀ (a k c d : Int), 0 < d → 0 ≤ k → k ≤ c * d →
      Int.ediv (a + k) d - Int.ediv a d ≤ c) ∧
    (Int.ediv (0 + 3) 2 - Int.ediv 0 2 = 1 ∧
      Int.ediv (0 + 3) 2 - Int.ediv 0 2 ≤ 1 ∧
      Int.ediv (1 + 3) 2 - Int.ediv 1 2 = 2 ∧
      (1 : Int) < Int.ediv (1 + 3) 2 - Int.ediv 1 2) := by
  constructor
  · intro a k c d hd _ hk
    have hNe : d ≠ 0 := by omega
    have hEq1 : d * Int.ediv (a + k) d + Int.emod (a + k) d = a + k := by
      have h : Int.emod (a + k) d + d * Int.ediv (a + k) d = a + k := Int.emod_add_mul_ediv (a + k) d
      omega
    have hEq0 : d * Int.ediv a d + Int.emod a d = a := by
      have h : Int.emod a d + d * Int.ediv a d = a := Int.emod_add_mul_ediv a d
      omega
    have hMod1Lo : 0 ≤ Int.emod (a + k) d := Int.emod_nonneg (a + k) hNe
    have hMod0Hi : Int.emod a d < d := Int.emod_lt_of_pos a hd
    have hProd : d * (Int.ediv (a + k) d - (Int.ediv a d + c)) < d := by
      have hDist :
          d * (Int.ediv (a + k) d - (Int.ediv a d + c)) =
          d * Int.ediv (a + k) d - d * Int.ediv a d - d * c := by
        rw [Int.mul_sub, Int.mul_add]
        omega
      have hComm : c * d = d * c := Int.mul_comm c d
      omega
    by_cases hLe : Int.ediv (a + k) d - Int.ediv a d ≤ c
    · exact hLe
    · have hGeOne : 1 ≤ Int.ediv (a + k) d - (Int.ediv a d + c) := by omega
      have hMulGe : d * 1 ≤ d * (Int.ediv (a + k) d - (Int.ediv a d + c)) :=
        Int.mul_le_mul_of_nonneg_left hGeOne (by omega)
      omega
  · refine ⟨by decide, by decide, by decide, by decide⟩

/-!
## 4. Asymmetric Vantage-Point Pruning Soundness for `TropicalSkillIndex`
-/

/-- Asymmetric Vantage-Point Pruning Soundness Theorem:
For any Lawvere extended asymmetric quasimetric space `(S, d)`, any vantage point `v : S`,
any subtree member `x : S` satisfying `d(x, v) ≤ maxRev` and `minFwd ≤ d(v, x)`, and any
query `q : S`:
1. Reverse vantage lower bound: `d(q, v) ∸ maxRev ≤ d(q, x)`.
2. Forward vantage lower bound: `minFwd ∸ d(v, q) ≤ d(q, x)`.
3. Combined `max` pruning lower bound:
   `max (d(q, v) ∸ maxRev) (minFwd ∸ d(v, q)) ≤ d(q, x)`.
4. Exact recall certification: whenever the pruning lower bound is not `≤ budget`,
   the true directed distance `d(q, x)` is likewise not `≤ budget`. -/
theorem tropical_skill_index_asymmetric_pruning_sound {S : Type}
    (M : LawvereSpace S) (v x q : S) (maxRev minFwd : Cost)
    (hRev : Cost.le (M.dist x v) maxRev)
    (hFwd : Cost.le minFwd (M.dist v x)) :
    Cost.le (Cost.monus (M.dist q v) maxRev) (M.dist q x) ∧
    Cost.le (Cost.monus minFwd (M.dist v q)) (M.dist q x) ∧
    Cost.le
      (Cost.max (Cost.monus (M.dist q v) maxRev) (Cost.monus minFwd (M.dist v q)))
      (M.dist q x) ∧
    (∀ budget : Cost,
      ¬ Cost.le
          (Cost.max (Cost.monus (M.dist q v) maxRev) (Cost.monus minFwd (M.dist v q)))
          budget →
      ¬ Cost.le (M.dist q x) budget) := by
  have hBoundRev : Cost.le (Cost.monus (M.dist q v) maxRev) (M.dist q x) := by
    rw [lawvere_monus_adjunction]
    rw [Cost.add_comm]
    have hStep := Cost.add_le_add (Cost.le_refl (M.dist q x)) hRev
    exact Cost.le_trans (M.triangle q x v) hStep
  have hBoundFwd : Cost.le (Cost.monus minFwd (M.dist v q)) (M.dist q x) := by
    rw [lawvere_monus_adjunction]
    exact Cost.le_trans hFwd (M.triangle v q x)
  have hBoundMax :
      Cost.le
        (Cost.max (Cost.monus (M.dist q v) maxRev) (Cost.monus minFwd (M.dist v q)))
        (M.dist q x) :=
    Cost.max_le hBoundRev hBoundFwd
  refine ⟨hBoundRev, hBoundFwd, hBoundMax, ?_⟩
  intro budget hExceed hIn
  exact hExceed (Cost.le_trans hBoundMax hIn)

end Link
