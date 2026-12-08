import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Directed `n`-Cycle Geometry and `Int` Cycle Telescoping
-/

/-- Positive part `max(0, z)` on exact integers. -/
def intPosPart (z : Int) : Int :=
  if 0 ≤ z then z else 0

/-- Signed `L₁` additive potential quasimetric `∑_k max(0, f_k(y) - f_k(x))` over exact integers. -/
def potDistZ {S : Type} (fs : List (S → Int)) (x y : S) : Int :=
  (fs.map (fun f => intPosPart (f y - f x))).sum

/-- Aggregate scalar potential `Φ(x) = ∑_k f_k(x)` over exact integers. -/
def potSumZ {S : Type} (fs : List (S → Int)) (x : S) : Int :=
  (fs.map (fun f => f x)).sum

/-- Forward cyclic successor `(i + 1) mod n` on `Fin n` (`n > 0`). -/
def nextMod (n : Nat) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Exact directed `n`-cycle shortest-path distance `(y + n - x) mod n` on `C_n`. -/
def cycleDist (n : Nat) (x y : Fin n) : Nat :=
  (y.val + n - x.val) % n

private theorem intPosPart_antisym (a b : Int) :
    intPosPart (b - a) - intPosPart (a - b) = b - a := by
  unfold intPosPart
  split <;> split <;> omega

private theorem potDistZ_antisym {S : Type} (fs : List (S → Int)) (x y : S) :
    potDistZ fs x y - potDistZ fs y x = potSumZ fs y - potSumZ fs x := by
  induction fs with
  | nil =>
    rfl
  | cons f rest ih =>
    simp only [potDistZ, potSumZ, List.map_cons, List.sum_cons] at ih ⊢
    have hCh := intPosPart_antisym (f x) (f y)
    omega

private theorem list_sum_int_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem list_sum_int_le {α : Type} (l : List α) (f g : α → Int)
    (hle : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hle x (List.Mem.head xs)
    have hxs := ih (fun y hy => hle y (List.Mem.tail x hy))
    omega

private theorem list_sum_int_const {α : Type} (l : List α) (c : Int) :
    (l.map (fun _ => c)).sum = (l.length : Int) * c := by
  induction l with
  | nil =>
    simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have hCast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hCast, Int.add_mul, Int.one_mul]
    omega

/-- Constructive prefix enumeration `[0, 1, ..., k - 1]` inside `Fin n` for `k ≤ n`. -/
private def finPrefix (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk =>
    finPrefix n k (Nat.le_of_succ_le hk) ++ [⟨k, hk⟩]

private theorem finPrefix_succ_sum (n : Nat) (hn : 0 < n) (Φ : Fin n → Int)
    (k : Nat) (hk : k + 1 ≤ n) :
    ((finPrefix n (k + 1) hk).map (fun i =>
      if h : i.val + 1 < n then Φ ⟨i.val + 1, h⟩ - Φ i else Φ ⟨0, hn⟩ - Φ i)).sum =
      if h : k + 1 < n then Φ ⟨k + 1, h⟩ - Φ ⟨0, hn⟩ else 0 := by
  induction k with
  | zero =>
    have hEq : finPrefix n 1 hk = [⟨0, hk⟩] := rfl
    rw [hEq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    split <;> omega
  | succ m ih =>
    have hm : m + 1 ≤ n := Nat.le_of_succ_le hk
    have hmLt : m + 1 < n := hk
    have hPrev := ih hm
    simp only [hmLt, ↓reduceDIte] at hPrev
    have hStep : finPrefix n (m + 2) hk = finPrefix n (m + 1) hm ++ [⟨m + 1, hk⟩] := rfl
    rw [hStep, List.map_append, List.sum_append, hPrev]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    split <;> omega

private theorem finRange_eq_finPrefix (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      finPrefix n k hk = (List.finRange k).map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro hm
    dsimp only [finPrefix]
    rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
    rw [ih (Nat.le_of_succ_le hm)]
    rfl

private theorem finPrefix_full_eq_finRange (n : Nat) :
    finPrefix n n (Nat.le_refl n) = List.finRange n := by
  rw [finRange_eq_finPrefix n n (Nat.le_refl n)]
  have hId : (fun i : Fin n => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩ : Fin n)) = id := by
    funext i
    cases i
    rfl
  rw [hId, List.map_id]

/-- Exact discrete cycle telescoping theorem: for any `Φ : Fin n → Int` (`n > 0`), the sum of forward differences `Φ((i+1) mod n) - Φ(i)` around `C_n` equals `0`. -/
private theorem cycle_diff_sum_zero (n : Nat) (hn : 0 < n) (Φ : Fin n → Int) :
    ((List.finRange n).map (fun i => Φ (nextMod n hn i) - Φ i)).sum = 0 := by
  have hStepEq : ∀ i : Fin n,
      Φ (nextMod n hn i) - Φ i =
      if h : i.val + 1 < n then Φ ⟨i.val + 1, h⟩ - Φ i else Φ ⟨0, hn⟩ - Φ i := by
    intro i
    by_cases hLt : i.val + 1 < n
    · simp only [hLt, ↓reduceDIte]
      have hMod : nextMod n hn i = ⟨i.val + 1, hLt⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hLt
      rw [hMod]
    · simp only [hLt, ↓reduceDIte]
      have hEqN : i.val + 1 = n := by
        have := i.isLt
        omega
      have hMod : nextMod n hn i = ⟨0, hn⟩ := by
        apply Fin.ext
        dsimp only [nextMod]
        rw [hEqN, Nat.mod_self]
      rw [hMod]
  have hMapEq : (List.finRange n).map (fun i => Φ (nextMod n hn i) - Φ i) =
      (finPrefix n n (Nat.le_refl n)).map (fun i =>
        if h : i.val + 1 < n then Φ ⟨i.val + 1, h⟩ - Φ i else Φ ⟨0, hn⟩ - Φ i) := by
    rw [finPrefix_full_eq_finRange n]
    apply List.map_congr_left
    intro i _
    exact hStepEq i
  rw [hMapEq]
  cases n with
  | zero => cases hn
  | succ m =>
    have hRes := finPrefix_succ_sum (m + 1) hn Φ m (Nat.le_refl (m + 1))
    have hNotLt : ¬ (m + 1 < m + 1) := Nat.lt_irrefl (m + 1)
    simp only [hNotLt, ↓reduceDIte] at hRes
    exact hRes

private theorem cycleDist_forward (n : Nat) (hn : 2 ≤ n) (i : Fin n) :
    cycleDist n i (nextMod n (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) i) = 1 := by
  dsimp only [cycleDist, nextMod]
  have hi : i.val < n := i.isLt
  by_cases hLt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hLt]
    have hEq : i.val + 1 + n - i.val = n + 1 := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hEqN : i.val + 1 = n := by omega
    rw [hEqN, Nat.mod_self]
    have hEq : 0 + n - i.val = 1 := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]

private theorem cycleDist_reverse (n : Nat) (hn : 2 ≤ n) (i : Fin n) :
    cycleDist n (nextMod n (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) i) i = n - 1 := by
  dsimp only [cycleDist, nextMod]
  have hi : i.val < n := i.isLt
  by_cases hLt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hLt]
    have hEq : i.val + n - (i.val + 1) = n - 1 := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]
  · have hEqN : i.val + 1 = n := by omega
    rw [hEqN, Nat.mod_self]
    have hEq : i.val + n - 0 = n + (n - 1) := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Additive `L₁` Zero-Curl Obstruction Theorem:
1. For any finite `L₁` potential embedding `fs : List (S → Int)`, the antisymmetric part is an exact discrete gradient `potDistZ fs x y - potDistZ fs y x = potSumZ fs y - potSumZ fs x`.
2. Around every directed `n`-cycle `C_n`, the forward cycle sum equals the reverse cycle sum identically.
3. For every `n ≥ 3`, any additive `ε`-approximation of `C_n` obeys `n * (n - 2) ≤ 2 * n * ε`, and any multiplicative `(α, β)`-distortion embedding (`0 ≤ α`) obeys `(n - 1) * α ≤ β`. -/
theorem additive_l1_zero_curl_obstruction (n : Nat) (hn : 3 ≤ n)
    (fs : List (Fin n → Int)) :
    let hnPos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
    (∀ x y : Fin n, potDistZ fs x y - potDistZ fs y x = potSumZ fs y - potSumZ fs x) ∧
    ((List.finRange n).map (fun i => potDistZ fs i (nextMod n hnPos i))).sum =
      ((List.finRange n).map (fun i => potDistZ fs (nextMod n hnPos i) i)).sum ∧
    (∀ ε : Int,
      (∀ x y : Fin n,
        (cycleDist n x y : Int) - ε ≤ potDistZ fs x y ∧
        potDistZ fs x y ≤ (cycleDist n x y : Int) + ε) →
      (n : Int) * ((n : Int) - 2) ≤ 2 * (n : Int) * ε) ∧
    (∀ α β : Int,
      (∀ x y : Fin n,
        α * (cycleDist n x y : Int) ≤ potDistZ fs x y ∧
        potDistZ fs x y ≤ β * (cycleDist n x y : Int)) →
      ((n : Int) - 1) * α ≤ β) := by
  dsimp only
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn
  have hnPos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  have hBal :
      ((List.finRange n).map (fun i => potDistZ fs i (nextMod n hnPos i))).sum =
      ((List.finRange n).map (fun i => potDistZ fs (nextMod n hnPos i) i)).sum := by
    have hDiff :
        ((List.finRange n).map (fun i => potDistZ fs i (nextMod n hnPos i))).sum -
        ((List.finRange n).map (fun i => potDistZ fs (nextMod n hnPos i) i)).sum = 0 := by
      rw [list_sum_int_sub]
      have hCon : (List.finRange n).map (fun i =>
          potDistZ fs i (nextMod n hnPos i) - potDistZ fs (nextMod n hnPos i) i) =
          (List.finRange n).map (fun i =>
            potSumZ fs (nextMod n hnPos i) - potSumZ fs i) := by
        apply List.map_congr_left
        intro i _
        exact potDistZ_antisym fs i (nextMod n hnPos i)
      rw [hCon]
      exact cycle_diff_sum_zero n hnPos (potSumZ fs)
    omega
  refine ⟨potDistZ_antisym fs, hBal, ?_, ?_⟩
  · intro ε hApprox
    have hFwd :
        ((List.finRange n).map (fun i => potDistZ fs i (nextMod n hnPos i))).sum ≤
        (n : Int) * (1 + ε) := by
      have hLe := list_sum_int_le (List.finRange n)
        (fun i => potDistZ fs i (nextMod n hnPos i))
        (fun _ => 1 + ε)
        (fun i _ => by
          have hUp := (hApprox i (nextMod n hnPos i)).2
          rw [cycleDist_forward n hn2 i] at hUp
          exact hUp)
      rw [list_sum_int_const, List.length_finRange] at hLe
      exact hLe
    have hRev :
        (n : Int) * (((n : Int) - 1) - ε) ≤
        ((List.finRange n).map (fun i => potDistZ fs (nextMod n hnPos i) i)).sum := by
      have hLe := list_sum_int_le (List.finRange n)
        (fun _ => ((n : Int) - 1) - ε)
        (fun i => potDistZ fs (nextMod n hnPos i) i)
        (fun i _ => by
          have hLo := (hApprox (nextMod n hnPos i) i).1
          rw [cycleDist_reverse n hn2 i] at hLo
          have hCast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
          rw [hCast] at hLo
          exact hLo)
      rw [list_sum_int_const, List.length_finRange] at hLe
      exact hLe
    rw [← hBal] at hRev
    have hComb : (n : Int) * (((n : Int) - 1) - ε) ≤ (n : Int) * (1 + ε) :=
      Int.le_trans hRev hFwd
    have hExpand1 : (n : Int) * (((n : Int) - 1) - ε) = (n : Int) * ((n : Int) - 1) - (n : Int) * ε :=
      Int.mul_sub (n : Int) ((n : Int) - 1) ε
    have hExpand2 : (n : Int) * (1 + ε) = (n : Int) * 1 + (n : Int) * ε :=
      Int.mul_add (n : Int) 1 ε
    have hExpand3 : (n : Int) * ((n : Int) - 1) = (n : Int) * ((n : Int) - 2) + (n : Int) * 1 := by
      have hSub : ((n : Int) - 1) = ((n : Int) - 2) + 1 := by omega
      rw [hSub, Int.mul_add]
    rw [hExpand1, hExpand2, hExpand3] at hComb
    have hTwo : 2 * (n : Int) * ε = (n : Int) * ε + (n : Int) * ε := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [hTwo]
    omega
  · intro α β hDist
    have hFwd :
        ((List.finRange n).map (fun i => potDistZ fs i (nextMod n hnPos i))).sum ≤
        (n : Int) * β := by
      have hLe := list_sum_int_le (List.finRange n)
        (fun i => potDistZ fs i (nextMod n hnPos i))
        (fun _ => β)
        (fun i _ => by
          have hUp := (hDist i (nextMod n hnPos i)).2
          rw [cycleDist_forward n hn2 i] at hUp
          simpa using hUp)
      rw [list_sum_int_const, List.length_finRange] at hLe
      exact hLe
    have hRev :
        (n : Int) * (α * ((n : Int) - 1)) ≤
        ((List.finRange n).map (fun i => potDistZ fs (nextMod n hnPos i) i)).sum := by
      have hLe := list_sum_int_le (List.finRange n)
        (fun _ => α * ((n : Int) - 1))
        (fun i => potDistZ fs (nextMod n hnPos i) i)
        (fun i _ => by
          have hLo := (hDist (nextMod n hnPos i) i).1
          rw [cycleDist_reverse n hn2 i] at hLo
          have hCast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
          rw [hCast] at hLo
          exact hLo)
      rw [list_sum_int_const, List.length_finRange] at hLe
      exact hLe
    rw [← hBal] at hRev
    have hComb : (n : Int) * (α * ((n : Int) - 1)) ≤ (n : Int) * β :=
      Int.le_trans hRev hFwd
    have hMulDiff : 0 ≤ (n : Int) * (β - α * ((n : Int) - 1)) := by
      rw [Int.mul_sub]
      omega
    have hNonNeg : 0 ≤ β - α * ((n : Int) - 1) := by
      have hPosI : (0 : Int) < (n : Int) := by omega
      exact Int.nonneg_of_mul_nonneg_right hMulDiff hPosI
    have hComm : ((n : Int) - 1) * α = α * ((n : Int) - 1) := Int.mul_comm _ _
    omega

/-!
## 2. Finite Tropical `L_∞` Exact Universality and Goal-Set Admissibility
-/

/-- Finite Tropical `L_∞` directed quasimetric `max_{f ∈ fs} (f(y) ∸ f(x))`. -/
def tropicalDist {S : Type} (fs : List (S → Cost)) (x y : S) : Cost :=
  fs.foldl (fun acc f => Cost.max acc (Cost.monus (f y) (f x))) (Cost.finite 0)

/-- Minimum of a finite list of extended costs (with empty minimum `∞`). -/
def minCostList : List Cost → Cost
  | [] => Cost.inf
  | c :: cs => Cost.min c (minCostList cs)

/-- Anchor-indexed Yoneda features `f_a(x) = M.dist a x`. -/
def yonedaFeatures {S : Type} (M : LawvereSpace S) (anchors : List S) : List (S → Cost) :=
  anchors.map (fun a x => M.dist a x)

private theorem foldl_max_le {α : Type} (l : List α) (g : α → Cost) (init bound : Cost)
    (hInit : Cost.le init bound) (hAll : ∀ a, a ∈ l → Cost.le (g a) bound) :
    Cost.le (l.foldl (fun acc a => Cost.max acc (g a)) init) bound := by
  induction l generalizing init with
  | nil => exact hInit
  | cons a rest ih =>
    dsimp only [List.foldl]
    exact ih (Cost.max init (g a))
      (Cost.max_le hInit (hAll a (List.Mem.head rest)))
      (fun b hb => hAll b (List.Mem.tail a hb))

private theorem init_le_foldl_max {α : Type} (l : List α) (g : α → Cost) (init : Cost) :
    Cost.le init (l.foldl (fun acc a => Cost.max acc (g a)) init) := by
  induction l generalizing init with
  | nil => exact Cost.le_refl init
  | cons a rest ih =>
    dsimp only [List.foldl]
    exact Cost.le_trans (Cost.le_max_left init (g a)) (ih (Cost.max init (g a)))

private theorem mem_le_foldl_max {α : Type} (l : List α) (g : α → Cost) (init : Cost)
    {a : α} (ha : a ∈ l) :
    Cost.le (g a) (l.foldl (fun acc x => Cost.max acc (g x)) init) := by
  induction l generalizing init with
  | nil => cases ha
  | cons y ys ih =>
    dsimp only [List.foldl]
    cases ha with
    | head =>
      exact Cost.le_trans (Cost.le_max_right init (g a)) (init_le_foldl_max ys g _)
    | tail _ hIn =>
      exact ih (Cost.max init (g y)) hIn

private theorem foldl_max_eq_init_or_mem {α : Type} (l : List α) (g : α → Cost) (init : Cost) :
    l.foldl (fun acc x => Cost.max acc (g x)) init = init ∨
    ∃ a, a ∈ l ∧ l.foldl (fun acc x => Cost.max acc (g x)) init = g a := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    dsimp only [List.foldl]
    rcases ih (Cost.max init (g y)) with hEq | ⟨a, haIn, hEq⟩
    · rcases Cost.max_cases init (g y) with hL | hR
      · exact Or.inl (hEq.trans hL)
      · exact Or.inr ⟨y, List.Mem.head ys, hEq.trans hR⟩
    · exact Or.inr ⟨a, List.Mem.tail y haIn, hEq⟩

private theorem monus_triangle (a b c : Cost) :
    Cost.le (Cost.monus c a) (Cost.add (Cost.monus b a) (Cost.monus c b)) := by
  apply (lawvere_monus_adjunction c a _).mpr
  rw [← Cost.add_assoc]
  have h1 : Cost.le b (Cost.add a (Cost.monus b a)) :=
    (lawvere_monus_adjunction b a (Cost.monus b a)).mp (Cost.le_refl _)
  have h2 : Cost.le c (Cost.add b (Cost.monus c b)) :=
    (lawvere_monus_adjunction c b (Cost.monus c b)).mp (Cost.le_refl _)
  exact Cost.le_trans h2 (Cost.add_le_add h1 (Cost.le_refl _))

/-- Any finite channel list `fs : List (S → Cost)` induces a valid `LawvereSpace S` via `tropicalDist fs`. -/
def tropicalLawvereSpace {S : Type} (fs : List (S → Cost)) : LawvereSpace S where
  dist := tropicalDist fs
  zero_self := by
    intro x
    apply Cost.le_zero_eq
    apply foldl_max_le fs (fun f => Cost.monus (f x) (f x)) (.finite 0) (.finite 0) (Cost.le_refl _)
    intro f _
    rw [Cost.monus_self]
    exact Cost.le_refl _
  triangle := by
    intro x y z
    apply foldl_max_le fs (fun f => Cost.monus (f z) (f x)) (.finite 0)
      (Cost.add (tropicalDist fs x y) (tropicalDist fs y z)) (Cost.zero_le _)
    intro f hf
    have hXY : Cost.le (Cost.monus (f y) (f x)) (tropicalDist fs x y) :=
      mem_le_foldl_max fs (fun g => Cost.monus (g y) (g x)) (.finite 0) hf
    have hYZ : Cost.le (Cost.monus (f z) (f y)) (tropicalDist fs y z) :=
      mem_le_foldl_max fs (fun g => Cost.monus (g z) (g y)) (.finite 0) hf
    exact Cost.le_trans (monus_triangle (f x) (f y) (f z)) (Cost.add_le_add hXY hYZ)

private theorem minCostList_le_mem {c : Cost} {l : List Cost} (hc : c ∈ l) :
    Cost.le (minCostList l) c := by
  induction l with
  | nil => cases hc
  | cons y ys ih =>
    cases hc with
    | head => exact Cost.min_le_left c (minCostList ys)
    | tail _ hIn => exact Cost.le_trans (Cost.min_le_right y (minCostList ys)) (ih hIn)

/-- Finite Tropical `L_∞` Exact Universality & Goal-Set Admissibility Theorem:
1. `tropicalDist fs` is an exact `LawvereSpace S` for any channel list `fs`.
2. For any anchor subset `anchors`, `tropicalDist (yonedaFeatures M anchors)` is an admissible lower bound (`≤ M.dist x y`).
3. Whenever `x ∈ anchors`, `tropicalDist (yonedaFeatures M anchors) x y = M.dist x y` identically (including `∞`), achieving exact `0`-error universality over any finite `LawvereSpace`.
4. For any goal set `goals : List S`, the tropical goal-set heuristic `h_G(x) = min_{g ∈ goals} tropicalDist (yonedaFeatures M anchors) x g` lower-bounds `M.dist x g` for every `g ∈ goals` and certifies concrete unreachability (`∀ g ∈ goals, M.dist x g = Cost.inf`) whenever `h_G(x) = Cost.inf`. -/
theorem tropical_linf_universality_and_goal_admissibility {S : Type}
    (M : LawvereSpace S) (anchors goals : List S) :
    let fs := yonedaFeatures M anchors
    let hG : S → Cost := fun x => minCostList (goals.map (fun g => tropicalDist fs x g))
    (∀ x : S, tropicalDist fs x x = Cost.finite 0) ∧
    (∀ x y z : S, Cost.le (tropicalDist fs x z) (Cost.add (tropicalDist fs x y) (tropicalDist fs y z))) ∧
    (∀ x y : S, Cost.le (tropicalDist fs x y) (M.dist x y)) ∧
    (∀ x y : S, x ∈ anchors → tropicalDist fs x y = M.dist x y) ∧
    (∀ x g : S, g ∈ goals → Cost.le (hG x) (M.dist x g)) ∧
    (∀ x : S, hG x = Cost.inf → ∀ g : S, g ∈ goals → M.dist x g = Cost.inf) := by
  dsimp only
  have hAdm : ∀ x y : S, Cost.le (tropicalDist (yonedaFeatures M anchors) x y) (M.dist x y) := by
    intro x y
    apply foldl_max_le _ _ (.finite 0) (M.dist x y) (Cost.zero_le _)
    intro f hf
    rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
    exact lawvere_yoneda_lower_bound M x y a
  have hExact : ∀ x y : S, x ∈ anchors →
      tropicalDist (yonedaFeatures M anchors) x y = M.dist x y := by
    intro x y hx
    apply Cost.le_antisymm (hAdm x y)
    have hMem : (fun z => M.dist x z) ∈ yonedaFeatures M anchors :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    have hGe := mem_le_foldl_max (yonedaFeatures M anchors)
      (fun f => Cost.monus (f y) (f x)) (.finite 0) hMem
    rw [lawvere_yoneda_exact_attainment M x y] at hGe
    exact hGe
  have hGoalAdm : ∀ x g : S, g ∈ goals →
      Cost.le (minCostList (goals.map (fun g' => tropicalDist (yonedaFeatures M anchors) x g'))) (M.dist x g) := by
    intro x g hg
    have hMem : tropicalDist (yonedaFeatures M anchors) x g ∈
        goals.map (fun g' => tropicalDist (yonedaFeatures M anchors) x g') :=
      List.mem_map_of_mem hg
    exact Cost.le_trans (minCostList_le_mem hMem) (hAdm x g)
  refine ⟨(tropicalLawvereSpace _).zero_self, (tropicalLawvereSpace _).triangle, hAdm, hExact, hGoalAdm, ?_⟩
  intro x hInf g hg
  have hLe := hGoalAdm x g hg
  rw [hInf] at hLe
  cases hD : M.dist x g with
  | finite _ =>
    rw [hD] at hLe
    exact False.elim hLe
  | inf => rfl

/-!
## 3. Cyclic `C_n` Tropical `L_∞` Rational-Distortion Dimension Lower Bound (`n ≤ k * ⌊β / α⌋`)
-/

/-- Extract finite numeric value of a `Cost` (defaulting to `0` at `∞`). -/
private def costToNat : Cost → Nat
  | .finite v => v
  | .inf => 0

/-- A channel `f : Fin n → Cost` witnesses reverse cycle edge `(next i → i)` at lower scale `α` if `f(i) ∸ f(next i) ≥ α * (n - 1)`. -/
private def channelWitnesses (n α : Nat) (hn : 0 < n) (f : Fin n → Cost) (i : Fin n) : Bool :=
  match Cost.monus (f i) (f (nextMod n hn i)) with
  | .finite v => decide (α * (n - 1) ≤ v)
  | .inf => true

/-- Count of reverse cycle edges on `C_n` witnessed by a single channel `f` at scale `α`. -/
private def witnessCount (n α : Nat) (hn : 0 < n) (f : Fin n → Cost) : Nat :=
  ((List.finRange n).filter (channelWitnesses n α hn f)).length

private theorem single_channel_witness_bound (n α β : Nat)
    (hn : 2 ≤ n) (hα : 0 < α) (hαβ : α ≤ β)
    (f : Fin n → Cost)
    (hBound : ∀ x y : Fin n, Cost.le (Cost.monus (f y) (f x)) (Cost.finite (β * cycleDist n x y))) :
    witnessCount n α (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) f ≤ β / α := by
  have hnPos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  let g : Fin n → Nat := fun i => costToNat (f i)
  cases hAllInf : f ⟨0, hnPos⟩ with
  | inf =>
    -- Every vertex must be `inf`, else `f 0 ∸ f x = inf ≤ finite _`, impossible!
    have hEveryInf : ∀ i : Fin n, f i = Cost.inf := by
      intro i
      cases hfi : f i with
      | inf => rfl
      | finite m =>
        have hB := hBound i ⟨0, hnPos⟩
        rw [hAllInf, hfi] at hB
        exact False.elim hB
    have hNone : ∀ i : Fin n, channelWitnesses n α hnPos f i = false := by
      intro i
      unfold channelWitnesses
      rw [hEveryInf i, hEveryInf (nextMod n hnPos i)]
      dsimp only [Cost.monus]
      have hPos : 0 < α * (n - 1) := Nat.mul_pos hα (by omega)
      have hNotLe : ¬ (α * (n - 1) ≤ 0) := by omega
      exact decide_eq_false hNotLe
    have hZero : ((List.finRange n).filter (channelWitnesses n α hnPos f)).length = 0 := by
      have hFilt : ∀ l : List (Fin n), (l.filter (channelWitnesses n α hnPos f)).length = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filter_cons, hNone x]
          exact ih
      exact hFilt (List.finRange n)
    unfold witnessCount
    rw [hZero]
    exact Nat.zero_le (β / α)
  | finite v0 =>
    -- Every vertex must be finite, else `f i ∸ f 0 = inf ≤ finite _`, impossible!
    have hEveryFin : ∀ i : Fin n, f i = Cost.finite (g i) := by
      intro i
      cases hfi : f i with
      | finite m =>
        show Cost.finite m = Cost.finite (costToNat (f i))
        rw [hfi]
        rfl
      | inf =>
        have hB := hBound ⟨0, hnPos⟩ i
        rw [hAllInf, hfi] at hB
        exact False.elim hB
    -- For every edge `i → next i`, `(g (next i) : Int) - (g i : Int) ≤ β`,
    -- and if `channelWitnesses f i = true`, `(g (next i) : Int) - (g i : Int) ≤ -(α * (n - 1))`.
    have hEdgeUpper : ∀ i : Fin n,
        (g (nextMod n hnPos i) : Int) - (g i : Int) ≤
          if channelWitnesses n α hnPos f i then -((α * (n - 1) : Nat) : Int) else (β : Int) := by
      intro i
      cases hW : channelWitnesses n α hnPos f i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hB := hBound i (nextMod n hnPos i)
        rw [hEveryFin i, hEveryFin (nextMod n hnPos i), cycleDist_forward n hn i, Nat.mul_one] at hB
        simp only [Cost.monus, Cost.le] at hB
        omega
      | true =>
        simp only [↓reduceIte]
        unfold channelWitnesses at hW
        rw [hEveryFin i, hEveryFin (nextMod n hnPos i)] at hW
        simp only [Cost.monus] at hW
        have hSub : α * (n - 1) ≤ g i - g (nextMod n hnPos i) := of_decide_eq_true hW
        have hPos : 0 < α * (n - 1) := Nat.mul_pos hα (by omega)
        omega
    have hSumZero : ((List.finRange n).map (fun i => (g (nextMod n hnPos i) : Int) - (g i : Int))).sum = 0 :=
      cycle_diff_sum_zero n hnPos (fun i => (g i : Int))
    have hSumBound := list_sum_int_le (List.finRange n)
      (fun i => (g (nextMod n hnPos i) : Int) - (g i : Int))
      (fun i => if channelWitnesses n α hnPos f i then -((α * (n - 1) : Nat) : Int) else (β : Int))
      (fun i _ => hEdgeUpper i)
    rw [hSumZero] at hSumBound
    -- Compute the RHS sum in terms of `w = witnessCount` and `n`
    have hRhsSum : ∀ l : List (Fin n),
        (l.map (fun i => if channelWitnesses n α hnPos f i then -((α * (n - 1) : Nat) : Int) else (β : Int))).sum =
          ((l.length - (l.filter (channelWitnesses n α hnPos f)).length : Nat) : Int) * (β : Int) -
          ((l.filter (channelWitnesses n α hnPos f)).length : Int) * ((α * (n - 1) : Nat) : Int) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hFiltLe : (xs.filter (channelWitnesses n α hnPos f)).length ≤ xs.length :=
          List.length_filter_le _ _
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        cases hcx : channelWitnesses n α hnPos f x with
        | true =>
          simp only [↓reduceIte, List.length_cons]
          rw [ih]
          have hSubEq : xs.length + 1 - ((xs.filter (channelWitnesses n α hnPos f)).length + 1) =
              xs.length - (xs.filter (channelWitnesses n α hnPos f)).length := Nat.succ_sub_succ _ _
          rw [hSubEq]
          have hCast : (((xs.filter (channelWitnesses n α hnPos f)).length + 1 : Nat) : Int) =
              ((xs.filter (channelWitnesses n α hnPos f)).length : Int) + 1 := by omega
          rw [hCast, Int.add_mul, Int.one_mul]
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          have hSubEq : xs.length + 1 - (xs.filter (channelWitnesses n α hnPos f)).length =
              (xs.length - (xs.filter (channelWitnesses n α hnPos f)).length) + 1 := by omega
          rw [hSubEq]
          have hCast : (((xs.length - (xs.filter (channelWitnesses n α hnPos f)).length) + 1 : Nat) : Int) =
              ((xs.length - (xs.filter (channelWitnesses n α hnPos f)).length : Nat) : Int) + 1 := by omega
          rw [hCast, Int.add_mul, Int.one_mul]
          omega
    rw [hRhsSum (List.finRange n), List.length_finRange] at hSumBound
    have hwLeN : witnessCount n α hnPos f ≤ n := by
      unfold witnessCount
      have hL := List.length_filter_le (channelWitnesses n α hnPos f) (List.finRange n)
      rw [List.length_finRange] at hL
      exact hL
    -- From `0 ≤ (n - w) * β - w * (α * (n - 1))`, deduce `w * (α * (n - 1) + β) ≤ n * β` and hence `w ≤ β / α`!
    by_cases hw : witnessCount n α hnPos f ≤ β / α
    · exact hw
    · let w := witnessCount n α hnPos f
      have hGe : β / α + 1 ≤ w := by omega
      have hQPos : 1 ≤ β / α := (Nat.le_div_iff_mul_le hα).mpr (by rw [Nat.one_mul]; exact hαβ)
      have hWGe2 : 2 ≤ w := by omega
      have hβPos : 0 < β := Nat.lt_of_lt_of_le hα hαβ
      have hDivMod : α * (β / α) + β % α = β := Nat.div_add_mod β α
      have hModLt : β % α < α := Nat.mod_lt β hα
      have hWaGtβ : β + 1 ≤ w * α := by
        have h1 : α * (β / α + 1) ≤ α * w := Nat.mul_le_mul_left α hGe
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm α w] at h1
        omega
      -- Convert the integer inequality cleanly into `Nat`
      have hIneqInt : (w : Int) * ((α * (n - 1) : Nat) : Int) ≤ (((n - w : Nat) : Int)) * (β : Int) := by
        change 0 ≤ (((n - w : Nat) : Int)) * (β : Int) - (w : Int) * ((α * (n - 1) : Nat) : Int) at hSumBound
        omega
      have hIneqNat : w * (α * (n - 1)) ≤ (n - w) * β := by
        have hCastL : ((w * (α * (n - 1)) : Nat) : Int) = (w : Int) * ((α * (n - 1) : Nat) : Int) :=
          Int.natCast_mul w (α * (n - 1))
        have hCastR : (((n - w) * β : Nat) : Int) = ((n - w : Nat) : Int) * (β : Int) :=
          Int.natCast_mul (n - w) β
        omega
      have hProdNat : w * (α * (n - 1)) + w * β ≤ n * β := by
        have hSubMul : (n - w) * β + w * β = n * β := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hwLeN]
        omega
      have hTerm1 : (β + 1) * (n - 1) ≤ w * (α * (n - 1)) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (n - 1) hWaGtβ
      have hTerm2 : 2 * β ≤ w * β := Nat.mul_le_mul_right β hWGe2
      have hComb : (β + 1) * (n - 1) + 2 * β ≤ n * β :=
        Nat.le_trans (Nat.add_le_add hTerm1 hTerm2) hProdNat
      have hExpand : (β + 1) * (n - 1) + 2 * β = n * β + β + (n - 1) := by
        have hN : n = (n - 1) + 1 := by omega
        calc
          (β + 1) * (n - 1) + 2 * β
            = β * (n - 1) + 1 * (n - 1) + 2 * β := by rw [Nat.add_mul]
          _ = β * (n - 1) + β + β + (n - 1) := by omega
          _ = β * ((n - 1) + 1) + β + (n - 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = n * β + β + (n - 1) := by rw [← hN, Nat.mul_comm]
      rw [hExpand] at hComb
      omega

private theorem covered_filter_le_sum {α β : Type} (dom : List α) (fs : List β) (p : β → α → Bool)
    (hCover : ∀ x, x ∈ dom → ∃ f, f ∈ fs ∧ p f x = true) :
    dom.length ≤ (fs.map (fun f => (dom.filter (p f)).length)).sum := by
  induction dom with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hTail : xs.length ≤ (fs.map (fun f => (xs.filter (p f)).length)).sum :=
      ih (fun y hy => hCover y (List.Mem.tail x hy))
    rcases hCover x (List.Mem.head xs) with ⟨f0, hf0In, hp0⟩
    have hStep : ∀ (l : List β),
        (f0 ∈ l → (l.map (fun f => (xs.filter (p f)).length)).sum + 1 ≤
          (l.map (fun f => ((x :: xs).filter (p f)).length)).sum) ∧
        ((l.map (fun f => (xs.filter (p f)).length)).sum ≤
          (l.map (fun f => ((x :: xs).filter (p f)).length)).sum) := by
      intro l
      induction l with
      | nil =>
        exact ⟨fun h => (by cases h), Nat.le_refl _⟩
      | cons f rest ihr =>
        have hMonoF : (xs.filter (p f)).length ≤ ((x :: xs).filter (p f)).length := by
          rw [List.filter_cons]
          cases p f x <;> simp
        constructor
        · intro hfIn
          simp only [List.map_cons, List.sum_cons]
          cases hfIn with
          | head =>
            have hHead : ((x :: xs).filter (p f0)).length = (xs.filter (p f0)).length + 1 := by
              simp only [List.filter_cons, hp0, ↓reduceIte, List.length_cons]
            rw [hHead]
            have hR := ihr.2
            omega
          | tail _ hInRest =>
            have hR := ihr.1 hInRest
            omega
        · simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add hMonoF ihr.2
    have hInc := (hStep fs).1 hf0In
    simp only [List.length_cons]
    exact Nat.le_trans (Nat.succ_le_succ hTail) hInc

/-- Cyclic `C_n` Tropical `L_∞` Rational-Distortion Dimension Lower Bound: any `k`-channel Tropical `L_∞` embedding of the directed `n`-cycle `C_n` (`n ≥ 2`) with rational distortion `D = β / α` (`0 < α ≤ β`) requires `n ≤ k * (β / α)`, and in particular for ANY sub-2 distortion (`β < 2 * α`, i.e., `D < 2`), `β / α = 1` forces `n ≤ k`. -/
theorem tropical_linf_cycle_dimension_lower_bound (n α β : Nat)
    (hn : 2 ≤ n) (hα : 0 < α) (hαβ : α ≤ β)
    (fs : List (Fin n → Cost))
    (hEmbed : ∀ x y : Fin n,
      Cost.le (Cost.finite (α * cycleDist n x y)) (tropicalDist fs x y) ∧
      Cost.le (tropicalDist fs x y) (Cost.finite (β * cycleDist n x y))) :
    n ≤ fs.length * (β / α) ∧ (β < 2 * α → n ≤ fs.length) := by
  have hnPos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  -- Every channel obeys the upper bound
  have hEachUpper : ∀ f, f ∈ fs → ∀ x y : Fin n,
      Cost.le (Cost.monus (f y) (f x)) (Cost.finite (β * cycleDist n x y)) := by
    intro f hf x y
    exact Cost.le_trans (mem_le_foldl_max fs (fun g => Cost.monus (g y) (g x)) (.finite 0) hf)
      (hEmbed x y).2
  -- Every vertex `i` has some channel witnessing reverse edge `(next i → i)` at lower scale `α`
  have hCover : ∀ i : Fin n, i ∈ List.finRange n →
      ∃ f, f ∈ fs ∧ channelWitnesses n α hnPos f i = true := by
    intro i _
    have hLow := (hEmbed (nextMod n hnPos i) i).1
    rw [cycleDist_reverse n hn i] at hLow
    unfold tropicalDist at hLow
    rcases foldl_max_eq_init_or_mem fs (fun g => Cost.monus (g i) (g (nextMod n hnPos i))) (.finite 0) with
      hInit | ⟨f, hfIn, hAtt⟩
    · rw [hInit] at hLow
      simp only [Cost.le] at hLow
      have hPos : 0 < α * (n - 1) := Nat.mul_pos hα (by omega)
      omega
    · rw [hAtt] at hLow
      refine ⟨f, hfIn, ?_⟩
      unfold channelWitnesses
      cases hm : Cost.monus (f i) (f (nextMod n hnPos i)) with
      | inf => rfl
      | finite v =>
        rw [hm] at hLow
        exact decide_eq_true hLow
  have hCovSum := covered_filter_le_sum (List.finRange n) fs (channelWitnesses n α hnPos) hCover
  rw [List.length_finRange] at hCovSum
  have hSumLe : ∀ l : List (Fin n → Cost),
      (∀ f, f ∈ l → witnessCount n α hnPos f ≤ β / α) →
      (l.map (fun f => ((List.finRange n).filter (channelWitnesses n α hnPos f)).length)).sum ≤ l.length * (β / α) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons f rest ih =>
      intro hAll
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hf : ((List.finRange n).filter (channelWitnesses n α hnPos f)).length ≤ β / α :=
        hAll f (List.Mem.head rest)
      have hr := ih (fun g hg => hAll g (List.Mem.tail f hg))
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * (β / α)) (β / α)]
      exact Nat.add_le_add hf hr
  have hUpperSum := hSumLe fs (fun f hf => single_channel_witness_bound n α β hn hα hαβ f (hEachUpper f hf))
  have hMain : n ≤ fs.length * (β / α) := Nat.le_trans hCovSum hUpperSum
  refine ⟨hMain, ?_⟩
  intro hSub2
  have hDivOne : β / α = 1 := by
    have hGe1 : 1 ≤ β / α := (Nat.le_div_iff_mul_le hα).mpr (by rw [Nat.one_mul]; exact hαβ)
    have hLt2 : β / α < 2 := (Nat.div_lt_iff_lt_mul hα).mpr hSub2
    omega
  rw [hDivOne, Nat.mul_one] at hMain
  exact hMain

/-!
## 4. Modular / Cyclic Coordinate Quasimetric (`k = 1` Exact Compression of `C_n`)
-/

/-- Modular cyclic coordinate quasimetric `((θ(y) + m - θ(x)) mod m)` in a single integer coordinate. -/
def cyclicDist {S : Type} (m : Nat) (θ : S → Fin m) (x y : S) : Cost :=
  Cost.finite (((θ y).val + m - (θ x).val) % m)

private theorem cyclicDist_triangle_nat (m a b c : Nat) (ha : a < m) (hb : b < m) (hc : c < m) :
    (c + m - a) % m ≤ (b + m - a) % m + (c + m - b) % m := by
  by_cases hab : a ≤ b
  · have h1 : (b + m - a) % m = b - a := by
      have hEq : b + m - a = m + (b - a) := by omega
      rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    by_cases hbc : b ≤ c
    · have h2 : (c + m - b) % m = c - b := by
        have hEq : c + m - b = m + (c - b) := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h3 : (c + m - a) % m = c - a := by
        have hEq : c + m - a = m + (c - a) := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h2 : (c + m - b) % m = c + m - b := Nat.mod_eq_of_lt (by omega)
      by_cases hac : a ≤ c
      · have h3 : (c + m - a) % m = c - a := by
          have hEq : c + m - a = m + (c - a) := by omega
          rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h3 : (c + m - a) % m = c + m - a := Nat.mod_eq_of_lt (by omega)
        omega
  · have h1 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
    by_cases hbc : b ≤ c
    · have h2 : (c + m - b) % m = c - b := by
        have hEq : c + m - b = m + (c - b) := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hac : a ≤ c
      · have h3 : (c + m - a) % m = c - a := by
          have hEq : c + m - a = m + (c - a) := by omega
          rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h3 : (c + m - a) % m = c + m - a := Nat.mod_eq_of_lt (by omega)
        omega
    · have h2 : (c + m - b) % m = c + m - b := Nat.mod_eq_of_lt (by omega)
      have h3 : (c + m - a) % m = c + m - a := Nat.mod_eq_of_lt (by omega)
      omega

/-- Modular cyclic coordinate Lawvere space and exact `k = 1` representation of `C_n`: for every `m > 0`, `cyclicDist m θ` forms an exact `LawvereSpace S`, and on `C_n` the single coordinate `θ = id : Fin n → Fin n` reproduces `cycleDist n` with `0` error (contrasting `k ≥ n` flat Tropical `L_∞` channels). -/
theorem cyclic_coordinate_lawvere_and_exact_cycle {S : Type} (m : Nat) (θ : S → Fin m) :
    (∀ x : S, cyclicDist m θ x x = Cost.finite 0) ∧
    (∀ x y z : S, Cost.le (cyclicDist m θ x z) (Cost.add (cyclicDist m θ x y) (cyclicDist m θ y z))) ∧
    (∀ (n : Nat) (x y : Fin n), cyclicDist n id x y = Cost.finite (cycleDist n x y)) := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro x
    unfold cyclicDist
    have hEq : (θ x).val + m - (θ x).val = m := by omega
    rw [hEq, Nat.mod_self]
  · intro x y z
    exact cyclicDist_triangle_nat m (θ x).val (θ y).val (θ z).val (θ x).isLt (θ y).isLt (θ z).isLt

/-!
## 5. Guarded `Cost32` (`INF = 2^32 - 1`) Rust/WGSL Arithmetic Soundness
-/

/-- Sentinel `u32::MAX = 2^32 - 1` representing `∞` in Rust and WGSL kernels. -/
def COST32_INF : Nat := 4294967295

/-- Exact unsigned 32-bit saturating cost type `Fin (2^32)`. -/
abbrev Cost32 := Fin 4294967296

/-- Sentinel `Cost32` encoding `∞`. -/
def cost32Inf : Cost32 := ⟨COST32_INF, by decide⟩

/-- Exact saturating `u32` addition matching Rust/WGSL `cost_add_u32`. -/
def cost32Add (a b : Cost32) : Cost32 :=
  if h : a.val < COST32_INF ∧ b.val < COST32_INF ∧ a.val + b.val < COST32_INF then
    ⟨a.val + b.val, Nat.lt_trans h.2.2 (by decide)⟩
  else
    cost32Inf

/-- Exact `u32` monus matching Rust/WGSL `cost_monus_u32`. -/
def cost32Monus (a b : Cost32) : Cost32 :=
  if a.val = COST32_INF ∧ b.val = COST32_INF then
    ⟨0, by decide⟩
  else if a.val = COST32_INF then
    cost32Inf
  else if b.val = COST32_INF then
    ⟨0, by decide⟩
  else
    ⟨a.val - b.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩

/-- Exact `u32` order relation `a ≤ b`. -/
def cost32Le (a b : Cost32) : Prop :=
  a.val ≤ b.val

/-- Decoding homomorphism from `Cost32` into the exact Lawvere quantale `Cost = ℕ ∪ {∞}`. -/
def decodeCost32 (x : Cost32) : Cost :=
  if x.val = COST32_INF then Cost.inf else Cost.finite x.val

private theorem decodeCost32_le_iff (a b : Cost32) :
    cost32Le a b ↔ Cost.le (decodeCost32 a) (decodeCost32 b) := by
  unfold cost32Le decodeCost32
  have ha := a.isLt
  have hb := b.isLt
  by_cases haInf : a.val = COST32_INF <;> by_cases hbInf : b.val = COST32_INF
  · simp only [haInf, hbInf, ↓reduceIte, Cost.le]
    exact ⟨fun _ => trivial, fun _ => Nat.le_refl _⟩
  · simp only [haInf, hbInf, ↓reduceIte, Cost.le]
    have hGt : b.val < COST32_INF := by unfold COST32_INF at *; omega
    exact ⟨fun h => False.elim (Nat.not_lt_of_ge h hGt), fun h => False.elim h⟩
  · simp only [haInf, hbInf, ↓reduceIte, Cost.le]
    have hLe : a.val ≤ COST32_INF := by unfold COST32_INF at *; omega
    exact ⟨fun _ => trivial, fun _ => hLe⟩
  · simp only [haInf, hbInf, ↓reduceIte, Cost.le]

private theorem decodeCost32_monus (a b : Cost32) :
    decodeCost32 (cost32Monus a b) = Cost.monus (decodeCost32 a) (decodeCost32 b) := by
  unfold cost32Monus decodeCost32
  have ha := a.isLt
  by_cases haInf : a.val = COST32_INF <;> by_cases hbInf : b.val = COST32_INF
  · simp only [haInf, hbInf, and_self, ↓reduceIte, Cost.monus]
    have h0 : (0 : Nat) ≠ COST32_INF := by decide
    simp only [h0, ↓reduceIte]
  · simp only [haInf, hbInf, and_false, ↓reduceIte, Cost.monus, cost32Inf]
  · simp only [haInf, hbInf, false_and, ↓reduceIte, Cost.monus]
    have h0 : (0 : Nat) ≠ COST32_INF := by decide
    simp only [h0, ↓reduceIte]
  · simp only [haInf, hbInf, and_false, ↓reduceIte, Cost.monus]
    have hSubNe : a.val - b.val ≠ COST32_INF := by unfold COST32_INF at *; omega
    simp only [hSubNe, ↓reduceIte]

private theorem decodeCost32_add_guarded (a b : Cost32)
    (hGuard : a.val < COST32_INF → b.val < COST32_INF → a.val + b.val < COST32_INF) :
    decodeCost32 (cost32Add a b) = Cost.add (decodeCost32 a) (decodeCost32 b) := by
  unfold cost32Add decodeCost32
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i hCond
    have haNe : a.val ≠ COST32_INF := Nat.ne_of_lt hCond.1
    have hbNe : b.val ≠ COST32_INF := Nat.ne_of_lt hCond.2.1
    have hSumNe : a.val + b.val ≠ COST32_INF := Nat.ne_of_lt hCond.2.2
    simp only [haNe, hbNe, hSumNe, ↓reduceIte, Cost.add]
  · rename_i hNot
    have hEqInf : (cost32Inf).val = COST32_INF := rfl
    simp only [hEqInf, ↓reduceIte]
    by_cases haInf : a.val = COST32_INF
    · simp only [haInf, ↓reduceIte, Cost.add]
    · by_cases hbInf : b.val = COST32_INF
      · simp only [haInf, hbInf, ↓reduceIte, Cost.add]
      · have haLt : a.val < COST32_INF := by unfold COST32_INF at *; omega
        have hbLt : b.val < COST32_INF := by unfold COST32_INF at *; omega
        exact False.elim (hNot ⟨haLt, hbLt, hGuard haLt hbLt⟩)

/-- Guarded `Cost32` (`u32`, `INF = 2^32 - 1`) Soundness and Overflow Counterexample Theorem:
1. Unchecked saturation at `(a = INF, b = INF - 1, c = 1)` violates the Lawvere adjunction (`a ≤ b + c` holds while `a ∸ b ≤ c` fails).
2. Under the overflow guard `b < INF → c < INF → b + c < INF`, `decodeCost32` is an exact homomorphism preserving `add`, `monus`, `le`, and the full Lawvere adjunction `cost32Le (cost32Monus a b) c ↔ cost32Le a (cost32Add b c)`.
3. For any finite graph of `n` states with edge weights `≤ maxW` satisfying `(n - 1) * maxW < COST32_INF`, every simple path of length `k ≤ n - 1` satisfies exact total cost `< COST32_INF`. -/
theorem cost32_overflow_and_guarded_homomorphism :
    (∃ a b c : Cost32, cost32Le a (cost32Add b c) ∧ ¬ cost32Le (cost32Monus a b) c) ∧
    (∀ a b c : Cost32,
      (b.val < COST32_INF → c.val < COST32_INF → b.val + c.val < COST32_INF) →
      decodeCost32 (cost32Add b c) = Cost.add (decodeCost32 b) (decodeCost32 c) ∧
      decodeCost32 (cost32Monus a b) = Cost.monus (decodeCost32 a) (decodeCost32 b) ∧
      (cost32Le (cost32Monus a b) c ↔ cost32Le a (cost32Add b c))) ∧
    (∀ (n maxW : Nat) (edgeWeights : List Nat),
      (n - 1) * maxW < COST32_INF →
      edgeWeights.length ≤ n - 1 →
      (∀ w, w ∈ edgeWeights → w ≤ maxW) →
      edgeWeights.sum < COST32_INF) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨cost32Inf, ⟨COST32_INF - 1, by decide⟩, ⟨1, by decide⟩, ?_, ?_⟩
    · unfold cost32Le
      decide
    · unfold cost32Le
      decide
  · intro a b c hGuard
    have hAdd := decodeCost32_add_guarded b c hGuard
    have hMon := decodeCost32_monus a b
    refine ⟨hAdd, hMon, ?_⟩
    rw [decodeCost32_le_iff, decodeCost32_le_iff, hMon, hAdd]
    exact lawvere_monus_adjunction (decodeCost32 a) (decodeCost32 b) (decodeCost32 c)
  · intro n maxW edgeWeights hGraphGuard hLen hEach
    have hSumLe : ∀ l : List Nat, (∀ w, w ∈ l → w ≤ maxW) → l.sum ≤ l.length * maxW := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hAll
        simp only [List.sum_cons, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * maxW) maxW]
        exact Nat.add_le_add (hAll x (List.Mem.head xs)) (ih (fun y hy => hAll y (List.Mem.tail x hy)))
    have h1 := hSumLe edgeWeights hEach
    have h2 := Nat.mul_le_mul_right maxW hLen
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hGraphGuard

end Link
