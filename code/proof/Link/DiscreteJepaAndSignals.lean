import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Exact Integer CDF 5/3 Lifting Invertibility and Linear-Ramp Vanishing Detail
-/

/-- Optional index lookup returning `0` when no neighbor index exists (for example, `m = 0` on length-1 signals). -/
def sampleOpt {k : Nat} (arr : Fin k → Int) : Option (Fin k) → Int
  | some i => arr i
  | none => 0

/-- Canonical clamped left even-neighbor map `k ↦ min k (n - 1)` (returning `none` iff `n = 0`). -/
def clampedLeftE (n m : Nat) (k : Fin m) : Option (Fin n) :=
  if h : k.val < n then some ⟨k.val, h⟩
  else if h0 : 0 < n then some ⟨n - 1, by omega⟩
  else none

/-- Canonical clamped right even-neighbor map `k ↦ min (k + 1) (n - 1)` (returning `none` iff `n = 0`). -/
def clampedRightE (n m : Nat) (k : Fin m) : Option (Fin n) :=
  if h : k.val + 1 < n then some ⟨k.val + 1, h⟩
  else if h0 : 0 < n then some ⟨n - 1, by omega⟩
  else none

/-- Canonical clamped left detail-neighbor map `k ↦ max (k - 1) 0` clamped to `m - 1` (returning `none` iff `m = 0`). -/
def clampedLeftD (n m : Nat) (k : Fin n) : Option (Fin m) :=
  if h0 : 0 < m then
    if k.val = 0 then some ⟨0, h0⟩
    else if h : k.val - 1 < m then some ⟨k.val - 1, h⟩
    else some ⟨m - 1, by omega⟩
  else none

/-- Canonical clamped right detail-neighbor map `k ↦ min k (m - 1)` (returning `none` iff `m = 0`). -/
def clampedRightD (n m : Nat) (k : Fin n) : Option (Fin m) :=
  if h0 : 0 < m then
    if h : k.val < m then some ⟨k.val, h⟩
    else some ⟨m - 1, by omega⟩
  else none

/-- Exact integer CDF 5/3 lifting forward step for arbitrary even/odd lengths (including `m = 0`
length-1 and `n = m = 0` empty signals) and arbitrary optional boundary neighbor maps.
Computes integer detail `d` via Euclidean floor predict, then updates coarse `s` via Euclidean floor update. -/
def lifting53Fwd {n m : Nat}
    (leftE rightE : Fin m → Option (Fin n))
    (leftD rightD : Fin n → Option (Fin m))
    (pair : (Fin n → Int) × (Fin m → Int)) : (Fin n → Int) × (Fin m → Int) :=
  let even := pair.1
  let odd := pair.2
  let d : Fin m → Int := fun k =>
    odd k - Int.ediv (sampleOpt even (leftE k) + sampleOpt even (rightE k)) 2
  let s : Fin n → Int := fun k =>
    even k + Int.ediv (sampleOpt d (leftD k) + sampleOpt d (rightD k) + 2) 4
  (s, d)

/-- Exact integer CDF 5/3 lifting inverse step: undoes the update to recover `even`, then undoes the predict
to recover `odd`. -/
def lifting53Inv {n m : Nat}
    (leftE rightE : Fin m → Option (Fin n))
    (leftD rightD : Fin n → Option (Fin m))
    (pair : (Fin n → Int) × (Fin m → Int)) : (Fin n → Int) × (Fin m → Int) :=
  let s := pair.1
  let d := pair.2
  let even : Fin n → Int := fun k =>
    s k - Int.ediv (sampleOpt d (leftD k) + sampleOpt d (rightD k) + 2) 4
  let odd : Fin m → Int := fun k =>
    d k + Int.ediv (sampleOpt even (leftE k) + sampleOpt even (rightE k)) 2
  (even, odd)

/-- Concrete 6-sample integer witness `[10, 15, 22, 19, 30, 31]`: even samples `(10, 22, 30)`. -/
def witnessEven (k : Fin 3) : Int :=
  match k.val with
  | 0 => 10
  | 1 => 22
  | _ => 30

/-- Concrete 6-sample integer witness `[10, 15, 22, 19, 30, 31]`: odd samples `(15, 19, 31)`. -/
def witnessOdd (k : Fin 3) : Int :=
  match k.val with
  | 0 => 15
  | 1 => 19
  | _ => 31

/-- Concrete linear ramp `[4, 7, 10, 13, 16, 19]` (`x_i = 4 + 3 i`): even samples `(4, 10, 16)`. -/
def witnessRampEven (k : Fin 3) : Int :=
  4 + 3 * (2 * (k.val : Int))

/-- Concrete linear ramp `[4, 7, 10, 13, 16, 19]` (`x_i = 4 + 3 i`): odd samples `(7, 13, 19)`. -/
def witnessRampOdd (k : Fin 3) : Int :=
  4 + 3 * (2 * (k.val : Int) + 1)

private theorem lifting53_left_inv {n m : Nat}
    (leftE rightE : Fin m → Option (Fin n)) (leftD rightD : Fin n → Option (Fin m))
    (even : Fin n → Int) (odd : Fin m → Int) :
    lifting53Inv leftE rightE leftD rightD
      (lifting53Fwd leftE rightE leftD rightD (even, odd)) = (even, odd) := by
  dsimp only [lifting53Fwd, lifting53Inv]
  have hEven :
      (fun k : Fin n =>
        even k +
            Int.ediv
              (sampleOpt (fun j => odd j - Int.ediv (sampleOpt even (leftE j) + sampleOpt even (rightE j)) 2) (leftD k) +
                sampleOpt (fun j => odd j - Int.ediv (sampleOpt even (leftE j) + sampleOpt even (rightE j)) 2) (rightD k) + 2)
              4 -
          Int.ediv
            (sampleOpt (fun j => odd j - Int.ediv (sampleOpt even (leftE j) + sampleOpt even (rightE j)) 2) (leftD k) +
              sampleOpt (fun j => odd j - Int.ediv (sampleOpt even (leftE j) + sampleOpt even (rightE j)) 2) (rightD k) + 2)
            4) = even := by
    funext k
    omega
  apply Prod.ext
  · exact hEven
  · funext k
    dsimp only
    rw [hEven]
    omega

private theorem lifting53_right_inv {n m : Nat}
    (leftE rightE : Fin m → Option (Fin n)) (leftD rightD : Fin n → Option (Fin m))
    (s : Fin n → Int) (d : Fin m → Int) :
    lifting53Fwd leftE rightE leftD rightD
      (lifting53Inv leftE rightE leftD rightD (s, d)) = (s, d) := by
  dsimp only [lifting53Fwd, lifting53Inv]
  have hDetail :
      (fun k : Fin m =>
        d k +
            Int.ediv
              (sampleOpt (fun j => s j - Int.ediv (sampleOpt d (leftD j) + sampleOpt d (rightD j) + 2) 4) (leftE k) +
                sampleOpt (fun j => s j - Int.ediv (sampleOpt d (leftD j) + sampleOpt d (rightD j) + 2) 4) (rightE k))
              2 -
          Int.ediv
            (sampleOpt (fun j => s j - Int.ediv (sampleOpt d (leftD j) + sampleOpt d (rightD j) + 2) 4) (leftE k) +
              sampleOpt (fun j => s j - Int.ediv (sampleOpt d (leftD j) + sampleOpt d (rightD j) + 2) 4) (rightE k))
            2) = d := by
    funext k
    omega
  apply Prod.ext
  · funext k
    dsimp only
    rw [hDetail]
    omega
  · exact hDetail

private theorem int_ediv_mul_two (x : Int) : Int.ediv (2 * x) 2 = x := by
  have hEq : Int.emod (2 * x) 2 + 2 * Int.ediv (2 * x) 2 = 2 * x := Int.emod_add_mul_ediv (2 * x) 2
  have hLo : 0 ≤ Int.emod (2 * x) 2 := Int.emod_nonneg (2 * x) (by decide : (2 : Int) ≠ 0)
  have hHi : Int.emod (2 * x) 2 < 2 := Int.emod_lt_of_pos (2 * x) (by decide : (0 : Int) < 2)
  omega

private theorem lifting53_linear_ramp_detail_zero (a b k : Int) :
    (a + b * (2 * k + 1)) - Int.ediv ((a + b * (2 * k)) + (a + b * (2 * k + 2))) 2 = 0 := by
  have hSum : (a + b * (2 * k)) + (a + b * (2 * k + 2)) = 2 * (a + b * (2 * k + 1)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  rw [hSum, int_ediv_mul_two]
  omega

/-- Exact Integer CDF 5/3 Lifting Invertibility Theorem:
1. Left inverse: for arbitrary lengths `n, m` (including inhabited `m = 0` length-1 signals via `Option`)
   and arbitrary boundary neighbor maps `leftE, rightE, leftD, rightD` (covering clamped, symmetric, and
   periodic boundaries uniformly), `lifting53Inv (lifting53Fwd (even, odd)) = (even, odd)`.
2. Right inverse: `lifting53Fwd (lifting53Inv (s, d)) = (s, d)`, proving `lifting53Fwd` is an exact bijection on `ℤ^n × ℤ^m`.
3. Linear-ramp compression: for every affine integer signal `x_i = a + b * i`, every interior predict detail vanishes identically.
4. Concrete witnesses:
   - 6-sample signal `[10, 15, 22, 19, 30, 31]` under clamped boundaries: exact `approx = (10, 20, 29)`,
     `detail = (-1, -7, 1)`, and exact round-trip recovery;
   - Linear ramp `[4, 7, 10, 13, 16, 19]`: exact zero interior details;
   - Non-vacuous length-1 (`n = 1, m = 0`) witness: `lifting53Fwd` preserves any scalar `v` identically and inverts bit-for-bit. -/
theorem lifting_53_exact_integer_invertible :
    (∀ {n m : Nat}
      (leftE rightE : Fin m → Option (Fin n)) (leftD rightD : Fin n → Option (Fin m))
      (even : Fin n → Int) (odd : Fin m → Int),
      lifting53Inv leftE rightE leftD rightD
        (lifting53Fwd leftE rightE leftD rightD (even, odd)) = (even, odd)) ∧
    (∀ {n m : Nat}
      (leftE rightE : Fin m → Option (Fin n)) (leftD rightD : Fin n → Option (Fin m))
      (s : Fin n → Int) (d : Fin m → Int),
      lifting53Fwd leftE rightE leftD rightD
        (lifting53Inv leftE rightE leftD rightD (s, d)) = (s, d)) ∧
    (∀ (a b k : Int),
      (a + b * (2 * k + 1)) - Int.ediv ((a + b * (2 * k)) + (a + b * (2 * k + 2))) 2 = 0) ∧
    (let fwd := lifting53Fwd (clampedLeftE 3 3) (clampedRightE 3 3) (clampedLeftD 3 3) (clampedRightD 3 3)
       (witnessEven, witnessOdd)
     let recov := lifting53Inv (clampedLeftE 3 3) (clampedRightE 3 3) (clampedLeftD 3 3) (clampedRightD 3 3) fwd
     (∀ i : Fin 3, recov.1 i = witnessEven i ∧ recov.2 i = witnessOdd i) ∧
     fwd.1 ⟨0, by decide⟩ = 10 ∧ fwd.1 ⟨1, by decide⟩ = 20 ∧ fwd.1 ⟨2, by decide⟩ = 29 ∧
     fwd.2 ⟨0, by decide⟩ = -1 ∧ fwd.2 ⟨1, by decide⟩ = -7 ∧ fwd.2 ⟨2, by decide⟩ = 1 ∧
     (let rampFwd := lifting53Fwd (clampedLeftE 3 3) (clampedRightE 3 3) (clampedLeftD 3 3) (clampedRightD 3 3)
        (witnessRampEven, witnessRampOdd)
      rampFwd.2 ⟨0, by decide⟩ = 0 ∧ rampFwd.2 ⟨1, by decide⟩ = 0) ∧
     (∀ v : Int,
       let fwd1 := lifting53Fwd (clampedLeftE 1 0) (clampedRightE 1 0) (clampedLeftD 1 0) (clampedRightD 1 0)
         (fun _ => v, Fin.elim0)
       let recov1 := lifting53Inv (clampedLeftE 1 0) (clampedRightE 1 0) (clampedLeftD 1 0) (clampedRightD 1 0) fwd1
       fwd1.1 ⟨0, by decide⟩ = v ∧ recov1.1 ⟨0, by decide⟩ = v)) := by
  refine ⟨fun leftE rightE leftD rightD even odd =>
      lifting53_left_inv leftE rightE leftD rightD even odd,
    fun leftE rightE leftD rightD s d =>
      lifting53_right_inv leftE rightE leftD rightD s d,
    lifting53_linear_ramp_detail_zero,
    ?_⟩
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩, ?_⟩
  · intro i
    rw [lifting53_left_inv]
    exact ⟨rfl, rfl⟩
  · intro v
    have hEd : Int.ediv (0 + 0 + 2 : Int) 4 = 0 := by decide
    constructor
    · simp only [lifting53Fwd, clampedLeftD, clampedRightD, sampleOpt, Nat.lt_irrefl, ↓reduceDIte]
      rw [hEd]
      omega
    · rw [lifting53_left_inv]

/-!
## 2. Exact Ordinal Census Invariance Under Strictly Monotone Gain
-/

/-- Exact binary ordinal census comparator `a < b`. -/
def censusBit (a b : Int) : Bool :=
  decide (a < b)

/-- Exact ternary ordinal census comparator distinguishing `<` (`0`), `=` (`1`), and `>` (`2`). -/
def censusTrit (a b : Int) : Fin 3 :=
  if a < b then ⟨0, by decide⟩
  else if a = b then ⟨1, by decide⟩
  else ⟨2, by decide⟩

/-- Binary ordinal census signature of field `f : P → Int` over stencil `offsets` at site `p`. -/
def censusSignature {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P) : List Bool :=
  offsets.map (fun shift => censusBit (f p) (f (shift p)))

/-- Ternary ordinal census signature of field `f : P → Int` over stencil `offsets` at site `p`,
comparing neighbor `f (shift p)` against center `f p` (`0` for `<`, `1` for `=`, `2` for `>`),
matching the Rust and TypeScript ternary census convention bit-for-bit. -/
def censusTritSignature {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P) : List (Fin 3) :=
  offsets.map (fun shift => censusTrit (f (shift p)) (f p))

/-- Strict monotonicity of an integer intensity transfer function `g : Int → Int`. -/
def IsStrictlyMonotone (g : Int → Int) : Prop :=
  ∀ x y : Int, x < y → g x < g y

/-- Concrete 2-site lattice witness field `f(0) = 3, f(1) = 8`. -/
def censusWitnessField (i : Fin 2) : Int :=
  if i.val = 0 then 3 else 8

/-- Concrete single-neighbor stencil mapping any site to site `1`. -/
def censusWitnessOffsets : List (Fin 2 → Fin 2) :=
  [fun _ => ⟨1, by decide⟩]

private theorem int_sq_nonneg (u : Int) : 0 ≤ u * u := by
  by_cases hu : 0 ≤ u
  · exact Int.mul_nonneg hu hu
  · have hNeg : 0 ≤ -u := by omega
    have hProd : 0 ≤ (-u) * (-u) := Int.mul_nonneg hNeg hNeg
    rw [Int.neg_mul_neg] at hProd
    exact hProd

private theorem strictly_monotone_lt_iff {g : Int → Int} (hMono : IsStrictlyMonotone g) (a b : Int) :
    g a < g b ↔ a < b := by
  constructor
  · intro hLt
    by_cases hab : a < b
    · exact hab
    · by_cases hEq : a = b
      · rw [hEq] at hLt
        omega
      · have hRev : b < a := by omega
        have hGRev := hMono b a hRev
        omega
  · exact hMono a b

private theorem strictly_monotone_eq_iff {g : Int → Int} (hMono : IsStrictlyMonotone g) (a b : Int) :
    g a = g b ↔ a = b := by
  constructor
  · intro hEq
    by_cases hLt : a < b
    · have := hMono a b hLt
      omega
    · by_cases hGt : b < a
      · have := hMono b a hGt
        omega
      · omega
  · exact congrArg g

private theorem censusBit_monotone {g : Int → Int} (hMono : IsStrictlyMonotone g) (a b : Int) :
    censusBit (g a) (g b) = censusBit a b := by
  unfold censusBit
  by_cases hab : a < b
  · have hG : g a < g b := hMono a b hab
    simp [hab, hG]
  · have hNG : ¬ g a < g b := fun h => hab ((strictly_monotone_lt_iff hMono a b).mp h)
    simp [hab, hNG]

private theorem censusTrit_monotone {g : Int → Int} (hMono : IsStrictlyMonotone g) (a b : Int) :
    censusTrit (g a) (g b) = censusTrit a b := by
  unfold censusTrit
  by_cases hab : a < b
  · have hG : g a < g b := hMono a b hab
    simp [hab, hG]
  · have hNG : ¬ g a < g b := fun h => hab ((strictly_monotone_lt_iff hMono a b).mp h)
    by_cases hEq : a = b
    · simp [hEq]
    · have hNGEq : g a ≠ g b := fun h => hEq ((strictly_monotone_eq_iff hMono a b).mp h)
      simp [hab, hNG, hEq, hNGEq]

private theorem census_invariance_of_monotone {P : Type}
    (f : P → Int) (offsets : List (P → P)) (p : P)
    (g : Int → Int) (hMono : IsStrictlyMonotone g) :
    censusSignature (fun q => g (f q)) offsets p = censusSignature f offsets p ∧
    censusTritSignature (fun q => g (f q)) offsets p = censusTritSignature f offsets p := by
  constructor
  · unfold censusSignature
    apply List.map_congr_left
    intro shift _
    exact censusBit_monotone hMono (f p) (f (shift p))
  · unfold censusTritSignature
    apply List.map_congr_left
    intro shift _
    exact censusTrit_monotone hMono (f (shift p)) (f p)

private theorem affine_pos_strictly_monotone (a b : Int) (ha : 0 < a) :
    IsStrictlyMonotone (fun x => a * x + b) := by
  intro x y hxy
  dsimp only
  have hDiff : 0 < y - x := by omega
  have hProd : 0 < a * (y - x) := Int.mul_pos ha hDiff
  rw [Int.mul_sub] at hProd
  omega

private theorem cubic_plus_id_strictly_monotone :
    IsStrictlyMonotone (fun x => x * x * x + x) := by
  intro x y hxy
  dsimp only
  have hQuad4 : 0 ≤ 4 * (y * y + x * y + x * x) := by
    have hSq1 : 0 ≤ (2 * y + x) * (2 * y + x) := int_sq_nonneg (2 * y + x)
    have hSq2 : 0 ≤ x * x := int_sq_nonneg x
    have hId :
        (2 * y + x) * (2 * y + x) + 3 * (x * x) = 4 * (y * y + x * y + x * x) := by
      have hComm : x * y = y * x := Int.mul_comm x y
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have h1 : (2 * y) * (2 * y) = 4 * (y * y) := by
        rw [Int.mul_assoc 2 y (2 * y), Int.mul_comm y (2 * y), Int.mul_assoc 2 y y, ← Int.mul_assoc 2 2 (y * y)]
        rfl
      have h2 : 2 * y * x = 2 * (y * x) := Int.mul_assoc 2 y x
      have h3 : x * (2 * y) = 2 * (y * x) := by
        rw [Int.mul_comm x (2 * y), Int.mul_assoc]
      omega
    omega
  have hQuad : 0 ≤ y * y + x * y + x * x := by omega
  have hDiffNonneg : 0 ≤ y - x := by omega
  have hCubeDiff : 0 ≤ (y - x) * (y * y + x * y + x * x) :=
    Int.mul_nonneg hDiffNonneg hQuad
  have hFactor :
      (y - x) * (y * y + x * y + x * x) = y * y * y - x * x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
    have h2 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
    have h3 : y * (x * y) = x * (y * y) := by
      rw [Int.mul_comm y (x * y), Int.mul_assoc]
    have h4 : y * (x * x) = x * (x * y) := by
      rw [Int.mul_comm y (x * x), Int.mul_assoc, Int.mul_comm x y]
    omega
  omega

/-- Ordinal Census Monotone Gain Invariance Theorem:
1. Universal invariance: ANY strictly monotone transfer `g : Int → Int` leaves both binary `censusSignature`
   and ternary `censusTritSignature` bit-for-bit identical over any lattice `P` and stencil `offsets`.
2. Positive affine gain + offset (`g x = a * x + b` with `0 < a`) is strictly monotone and census-invariant.
3. Nonlinear monotone cubic transfer (`g x = x^3 + x`) is strictly monotone and census-invariant.
4. Non-triviality counterexample: non-monotone sign inversion (`g x = -x`) flips both the binary and ternary
   census signatures on `censusWitnessField`. -/
theorem census_monotone_gain_invariance :
    (∀ {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P) (g : Int → Int),
      IsStrictlyMonotone g →
      censusSignature (fun q => g (f q)) offsets p = censusSignature f offsets p ∧
      censusTritSignature (fun q => g (f q)) offsets p = censusTritSignature f offsets p) ∧
    (∀ (a b : Int), 0 < a →
      IsStrictlyMonotone (fun x => a * x + b) ∧
      ∀ {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P),
        censusSignature (fun q => a * f q + b) offsets p = censusSignature f offsets p ∧
        censusTritSignature (fun q => a * f q + b) offsets p = censusTritSignature f offsets p) ∧
    (IsStrictlyMonotone (fun x => x * x * x + x) ∧
      ∀ {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P),
        censusSignature (fun q => f q * f q * f q + f q) offsets p = censusSignature f offsets p ∧
        censusTritSignature (fun q => f q * f q * f q + f q) offsets p =
          censusTritSignature f offsets p) ∧
    (censusSignature censusWitnessField censusWitnessOffsets ⟨0, by decide⟩ = [true] ∧
      censusSignature (fun q => -(censusWitnessField q)) censusWitnessOffsets ⟨0, by decide⟩ = [false] ∧
      censusSignature (fun q => -(censusWitnessField q)) censusWitnessOffsets ⟨0, by decide⟩ ≠
        censusSignature censusWitnessField censusWitnessOffsets ⟨0, by decide⟩ ∧
      censusTritSignature (fun q => -(censusWitnessField q)) censusWitnessOffsets ⟨0, by decide⟩ ≠
        censusTritSignature censusWitnessField censusWitnessOffsets ⟨0, by decide⟩) := by
  refine ⟨fun f offsets p g hMono => census_invariance_of_monotone f offsets p g hMono,
    ?_, ?_, ?_⟩
  · intro a b ha
    have hAff := affine_pos_strictly_monotone a b ha
    exact ⟨hAff, fun f offsets p => census_invariance_of_monotone f offsets p _ hAff⟩
  · exact ⟨cubic_plus_id_strictly_monotone,
      fun f offsets p => census_invariance_of_monotone f offsets p _ cubic_plus_id_strictly_monotone⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-!
## 3. Discrete JEPA Dispersion Prevents Representation Collapse
-/

/-- Code occupancy count: number of inputs `x : Fin N` mapped to code `c : Fin K`. -/
def codeOcc {N K : Nat} (enc : Fin N → Fin K) (c : Fin K) : Nat :=
  ((List.finRange N).filter (fun x => decide (enc x = c))).length

/-- Exact discrete dispersion condition: every code `c : Fin K` has occupancy at least `minOcc`. -/
def IsDispersed {N K : Nat} (enc : Fin N → Fin K) (minOcc : Nat) : Prop :=
  ∀ c : Fin K, minOcc ≤ codeOcc enc c

/-- Number of ordered input pairs `(x, y)` mapped to distinct codes `enc x ≠ enc y`. -/
def separatedPairCount {N K : Nat} (enc : Fin N → Fin K) : Nat :=
  ((List.finRange N).map (fun x =>
    ((List.finRange N).filter (fun y => decide (enc x ≠ enc y))).length)).sum

/-- Number of ordered input pairs `(x, y)` colliding on the same code `enc x = enc y`. -/
def collidingPairCount {N K : Nat} (enc : Fin N → Fin K) : Nat :=
  ((List.finRange N).map (fun x =>
    ((List.finRange N).filter (fun y => decide (enc x = enc y))).length)).sum

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add
      (hle a (List.Mem.head rest))
      (ih (fun y hy => hle y (List.Mem.tail a hy)))

private theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem list_filter_false_length {α : Type} (l : List α) :
    (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem list_filter_partition_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem finRange_indicator_sum : {K : Nat} → (y : Fin K) →
    ((List.finRange K).map (fun c : Fin K => if y = c then 1 else 0)).sum = 1
  | 0, y => Fin.elim0 y
  | k + 1, y => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    cases hy : y.val with
    | zero =>
      have hy0 : y = (0 : Fin (k + 1)) := by
        apply Fin.ext
        exact hy
      subst hy0
      have hTailZero :
          ((List.finRange k).map ((fun c : Fin (k + 1) => if (0 : Fin (k + 1)) = c then 1 else 0) ∘ Fin.succ)).sum = 0 := by
        have hEq :
            (List.finRange k).map ((fun c : Fin (k + 1) => if (0 : Fin (k + 1)) = c then 1 else 0) ∘ Fin.succ) =
            (List.finRange k).map (fun _ => 0) := by
          apply List.map_congr_left
          intro i _
          have hNe : (0 : Fin (k + 1)) ≠ Fin.succ i := by
            intro h
            have hVal := congrArg Fin.val h
            dsimp [Fin.succ] at hVal
            omega
          simp [Function.comp, hNe]
        rw [hEq, list_sum_map_const, Nat.mul_zero]
      simp [hTailZero]
    | succ m =>
      have hmLt : m < k := by
        have := y.isLt
        omega
      have hySucc : y = Fin.succ ⟨m, hmLt⟩ := by
        apply Fin.ext
        exact hy
      subst hySucc
      have hNe0 : Fin.succ ⟨m, hmLt⟩ ≠ (0 : Fin (k + 1)) := by
        intro h
        have hVal := congrArg Fin.val h
        dsimp [Fin.succ] at hVal
        omega
      have hMapEq :
          (List.finRange k).map ((fun c : Fin (k + 1) => if Fin.succ ⟨m, hmLt⟩ = c then 1 else 0) ∘ Fin.succ) =
          (List.finRange k).map (fun c : Fin k => if (⟨m, hmLt⟩ : Fin k) = c then 1 else 0) := by
        apply List.map_congr_left
        intro i _
        change (if Fin.succ ⟨m, hmLt⟩ = Fin.succ i then 1 else 0) =
          (if (⟨m, hmLt⟩ : Fin k) = i then 1 else 0)
        have hIff : Fin.succ ⟨m, hmLt⟩ = Fin.succ i ↔ (⟨m, hmLt⟩ : Fin k) = i := by
          constructor
          · intro h
            apply Fin.ext
            have hVal := congrArg Fin.val h
            change m + 1 = i.val + 1 at hVal
            exact Nat.succ.inj hVal
          · exact congrArg Fin.succ
        by_cases hEq : (⟨m, hmLt⟩ : Fin k) = i
        · subst hEq
          simp
        · have hNS : Fin.succ ⟨m, hmLt⟩ ≠ Fin.succ i := fun h => hEq (hIff.mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hNS), ite_eq_right_of_eq_false _ _ (eq_false hEq)]
      rw [hMapEq, finRange_indicator_sum ⟨m, hmLt⟩, ite_eq_right_of_eq_false _ _ (eq_false hNe0), Nat.zero_add]

private theorem finRange_indicator_const_sum {K : Nat} (y : Fin K) (m : Nat) :
    ((List.finRange K).map (fun c : Fin K => if y = c then m else 0)).sum = m := by
  induction m with
  | zero =>
    have hEq : (List.finRange K).map (fun c : Fin K => if y = c then 0 else 0) =
        (List.finRange K).map (fun _ => 0) := by
      apply List.map_congr_left
      intro c _
      split <;> rfl
    rw [hEq, list_sum_map_const, Nat.mul_zero]
  | succ r ih =>
    have hSplit :
        (List.finRange K).map (fun c : Fin K => if y = c then r + 1 else 0) =
        (List.finRange K).map (fun c : Fin K => (if y = c then r else 0) + (if y = c then 1 else 0)) := by
      apply List.map_congr_left
      intro c _
      by_cases h : y = c <;> simp [h]
    rw [hSplit, list_sum_map_add, ih, finRange_indicator_sum y]

private theorem finRange_complement_const_sum {K : Nat} (c0 : Fin K) (m : Nat) :
    ((List.finRange K).map (fun c : Fin K => if c = c0 then 0 else m)).sum = (K - 1) * m := by
  have h1 :
      ((List.finRange K).map (fun c : Fin K => if c = c0 then m else 0)).sum +
      ((List.finRange K).map (fun c : Fin K => if c = c0 then 0 else m)).sum =
      ((List.finRange K).map (fun _ => m)).sum := by
    rw [← list_sum_map_add]
    have hEq :
        (List.finRange K).map (fun c : Fin K => (if c = c0 then m else 0) + (if c = c0 then 0 else m)) =
        (List.finRange K).map (fun _ => m) := by
      apply List.map_congr_left
      intro c _
      by_cases h : c = c0 <;> simp [h]
    rw [hEq]
  have hEqSym :
      (List.finRange K).map (fun c : Fin K => if c = c0 then m else 0) =
      (List.finRange K).map (fun c : Fin K => if c0 = c then m else 0) := by
    apply List.map_congr_left
    intro c _
    by_cases h : c = c0
    · subst h; simp
    · have hSym : c0 ≠ c := fun hEq => h hEq.symm
      simp [h, hSym]
  rw [hEqSym, finRange_indicator_const_sum c0 m, list_sum_map_const, List.length_finRange] at h1
  have hSub : (K - 1) * m + m = K * m := by
    cases K with
    | zero => exact Fin.elim0 c0
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul]
  omega

private theorem list_filter_occ_sum {N K : Nat} (enc : Fin N → Fin K) (l : List (Fin N)) :
    ((List.finRange K).map (fun c => (l.filter (fun x => decide (enc x = c))).length)).sum = l.length := by
  induction l with
  | nil =>
    have hEq :
        (List.finRange K).map (fun c : Fin K => (List.nil.filter (fun x : Fin N => decide (enc x = c))).length) =
        (List.finRange K).map (fun _ => 0) := by
      apply List.map_congr_left
      intro _ _
      rfl
    rw [hEq, list_sum_map_const, Nat.mul_zero]
    rfl
  | cons a rest ih =>
    have hSplit :
        (List.finRange K).map (fun c => ((a :: rest).filter (fun x => decide (enc x = c))).length) =
        (List.finRange K).map (fun c =>
          (if enc a = c then 1 else 0) + (rest.filter (fun x => decide (enc x = c))).length) := by
      apply List.map_congr_left
      intro c _
      simp only [List.filter_cons]
      by_cases h : enc a = c
      · simp [h, Nat.add_comm]
      · simp [h]
    rw [hSplit, list_sum_map_add, finRange_indicator_sum (enc a), ih]
    simp [Nat.add_comm]

private theorem codeOcc_sum_eq {N K : Nat} (enc : Fin N → Fin K) :
    ((List.finRange K).map (codeOcc enc)).sum = N := by
  unfold codeOcc
  rw [list_filter_occ_sum enc (List.finRange N), List.length_finRange]

private theorem list_filter_neq_eq_occ_complement {N K : Nat}
    (enc : Fin N → Fin K) (c0 : Fin K) (l : List (Fin N)) :
    ((List.finRange K).map (fun c => if c = c0 then 0 else (l.filter (fun y => decide (enc y = c))).length)).sum =
    (l.filter (fun y => decide (c0 ≠ enc y))).length := by
  induction l with
  | nil =>
    have hEq :
        (List.finRange K).map (fun c : Fin K => if c = c0 then 0 else 0) =
        (List.finRange K).map (fun _ => 0) := by
      apply List.map_congr_left
      intro c _
      split <;> rfl
    simp only [List.filter_nil, List.length_nil]
    rw [hEq, list_sum_map_const, Nat.mul_zero]
  | cons a rest ih =>
    have hSplit :
        (List.finRange K).map (fun c => if c = c0 then 0 else ((a :: rest).filter (fun y => decide (enc y = c))).length) =
        (List.finRange K).map (fun c =>
          (if c = c0 then 0 else if enc a = c then 1 else 0) +
          (if c = c0 then 0 else (rest.filter (fun y => decide (enc y = c))).length)) := by
      apply List.map_congr_left
      intro c _
      by_cases hc : c = c0
      · simp [hc]
      · simp only [hc, ↓reduceIte, List.filter_cons]
        by_cases ha : enc a = c
        · simp [ha, Nat.add_comm]
        · simp [ha]
    rw [hSplit, list_sum_map_add, ih]
    simp only [List.filter_cons]
    by_cases hEq : c0 = enc a
    · have hZero :
          ((List.finRange K).map (fun c : Fin K => if c = c0 then 0 else if enc a = c then 1 else 0)).sum = 0 := by
        have hAllZero :
            (List.finRange K).map (fun c : Fin K => if c = c0 then 0 else if enc a = c then 1 else 0) =
            (List.finRange K).map (fun _ => 0) := by
          apply List.map_congr_left
          intro c _
          by_cases hc : c = c0
          · simp [hc]
          · have hNe : enc a ≠ c := by
              intro h
              apply hc
              rw [← h, hEq]
            simp [hc, hNe]
        rw [hAllZero, list_sum_map_const, Nat.mul_zero]
      rw [hZero]
      simp [hEq]
    · have hOne :
          ((List.finRange K).map (fun c : Fin K => if c = c0 then 0 else if enc a = c then 1 else 0)).sum = 1 := by
        have hSame :
            (List.finRange K).map (fun c : Fin K => if c = c0 then 0 else if enc a = c then 1 else 0) =
            (List.finRange K).map (fun c : Fin K => if enc a = c then 1 else 0) := by
          apply List.map_congr_left
          intro c _
          by_cases hc : c = c0
          · subst hc
            have hNe : enc a ≠ c := fun h => hEq h.symm
            simp [hNe]
          · simp [hc]
        rw [hSame, finRange_indicator_sum (enc a)]
      rw [hOne]
      simp [hEq, Nat.add_comm]

private theorem separated_add_colliding {N K : Nat} (enc : Fin N → Fin K) :
    separatedPairCount enc + collidingPairCount enc = N * N := by
  unfold separatedPairCount collidingPairCount
  rw [← list_sum_map_add]
  have hEach :
      (List.finRange N).map (fun x =>
        ((List.finRange N).filter (fun y => decide (enc x ≠ enc y))).length +
        ((List.finRange N).filter (fun y => decide (enc x = enc y))).length) =
      (List.finRange N).map (fun _ => N) := by
    apply List.map_congr_left
    intro x _
    have hNeg :
        (fun y : Fin N => decide (enc x ≠ enc y)) =
        (fun y : Fin N => !(decide (enc x = enc y))) := by
      funext y
      by_cases h : enc x = enc y <;> simp [h]
    rw [hNeg, Nat.add_comm, list_filter_partition_length, List.length_finRange]
  rw [hEach, list_sum_map_const, List.length_finRange]

/-- Discrete JEPA Dispersion Prevents Collapse Theorem:
1. Exact conservation: code occupancies sum to `N`, and separated plus colliding ordered pairs equal `N * N`.
2. Collapse failure: if `2 ≤ K` and `enc` is constant (`∃ c0, ∀ x, enc x = c0`), then there exists an empty
   code `c1` with `codeOcc enc c1 = 0`, `enc` violates `IsDispersed enc 1`, and `enc` separates `0` pairs.
3. Dispersion guarantee: if `2 ≤ K`, `1 ≤ m`, and `IsDispersed enc m`, then `K * m ≤ N` and `enc` strictly
   separates at least `K * (K - 1) * m * m > 0` ordered input pairs. -/
theorem discrete_jepa_dispersion_prevents_collapse :
    (∀ {N K : Nat} (enc : Fin N → Fin K),
      ((List.finRange K).map (codeOcc enc)).sum = N ∧
      separatedPairCount enc + collidingPairCount enc = N * N) ∧
    (∀ {N K : Nat} (enc : Fin N → Fin K),
      2 ≤ K → (∃ c0 : Fin K, ∀ x : Fin N, enc x = c0) →
      (∃ c1 : Fin K, codeOcc enc c1 = 0) ∧
      ¬ IsDispersed enc 1 ∧
      separatedPairCount enc = 0 ∧
      collidingPairCount enc = N * N) ∧
    (∀ {N K m : Nat} (enc : Fin N → Fin K),
      2 ≤ K → 1 ≤ m → IsDispersed enc m →
      K * m ≤ N ∧
      K * (K - 1) * m * m ≤ separatedPairCount enc ∧
      0 < separatedPairCount enc) := by
  refine ⟨fun enc => ⟨codeOcc_sum_eq enc, separated_add_colliding enc⟩, ?_, ?_⟩
  · intro N K enc hK ⟨c0, hConst⟩
    let c1 : Fin K := if c0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hc1Ne : c0 ≠ c1 := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      dsimp only [c1] at hVal
      by_cases h0 : c0.val = 0
      · simp [h0] at hVal
      · simp [h0] at hVal
    have hOcc0 : codeOcc enc c1 = 0 := by
      unfold codeOcc
      have hPred : (fun x : Fin N => decide (enc x = c1)) = (fun _ => false) := by
        funext x
        rw [hConst x]
        simp [hc1Ne]
      rw [hPred, list_filter_false_length]
    have hNotDisp : ¬ IsDispersed enc 1 := by
      intro hDisp
      have hGe := hDisp c1
      omega
    have hSep0 : separatedPairCount enc = 0 := by
      unfold separatedPairCount
      have hEach :
          (List.finRange N).map (fun x =>
            ((List.finRange N).filter (fun y => decide (enc x ≠ enc y))).length) =
          (List.finRange N).map (fun _ => 0) := by
        apply List.map_congr_left
        intro x _
        have hPred : (fun y : Fin N => decide (enc x ≠ enc y)) = (fun _ => false) := by
          funext y
          rw [hConst x, hConst y]
          simp
        rw [hPred, list_filter_false_length]
      rw [hEach, list_sum_map_const, Nat.mul_zero]
    have hSum := separated_add_colliding enc
    refine ⟨⟨c1, hOcc0⟩, hNotDisp, hSep0, by omega⟩
  · intro N K m enc hK hm hDisp
    have hCap : K * m ≤ N := by
      have hLe := list_sum_map_le (List.finRange K) (fun _ => m) (codeOcc enc) (fun c _ => hDisp c)
      rw [list_sum_map_const, List.length_finRange, codeOcc_sum_eq] at hLe
      exact hLe
    have hPerX : ∀ x : Fin N,
        (K - 1) * m ≤ ((List.finRange N).filter (fun y => decide (enc x ≠ enc y))).length := by
      intro x
      rw [← list_filter_neq_eq_occ_complement enc (enc x) (List.finRange N)]
      have hLe := list_sum_map_le (List.finRange K)
        (fun c => if c = enc x then 0 else m)
        (fun c => if c = enc x then 0 else ((List.finRange N).filter (fun y => decide (enc y = c))).length)
        (fun c _ => by
          by_cases hc : c = enc x
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            exact hDisp c)
      rw [finRange_complement_const_sum (enc x) m] at hLe
      exact hLe
    have hSepN : N * ((K - 1) * m) ≤ separatedPairCount enc := by
      unfold separatedPairCount
      have hLe := list_sum_map_le (List.finRange N)
        (fun _ => (K - 1) * m)
        (fun x => ((List.finRange N).filter (fun y => decide (enc x ≠ enc y))).length)
        (fun x _ => hPerX x)
      rw [list_sum_map_const, List.length_finRange] at hLe
      exact hLe
    have hProdLe : (K * m) * ((K - 1) * m) ≤ N * ((K - 1) * m) :=
      Nat.mul_le_mul_right ((K - 1) * m) hCap
    have hRearrange : K * (K - 1) * m * m = (K * m) * ((K - 1) * m) := by
      have h1 : (K * m) * ((K - 1) * m) = K * (m * ((K - 1) * m)) := Nat.mul_assoc K m _
      have h2 : m * ((K - 1) * m) = (m * (K - 1)) * m := (Nat.mul_assoc m (K - 1) m).symm
      have h3 : m * (K - 1) = (K - 1) * m := Nat.mul_comm m (K - 1)
      have h4 : K * (((K - 1) * m) * m) = K * (K - 1) * m * m := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [h1, h2, h3, h4]
    have hSepBound : K * (K - 1) * m * m ≤ separatedPairCount enc := by
      rw [hRearrange]
      exact Nat.le_trans hProdLe hSepN
    have hPos : 0 < K * (K - 1) * m * m := by
      have hK1 : 1 ≤ K - 1 := by omega
      have h1 : 1 ≤ K * (K - 1) := Nat.mul_le_mul (by omega : 1 ≤ K) hK1
      have h2 : 1 ≤ K * (K - 1) * m := Nat.mul_le_mul h1 hm
      have h3 : 1 ≤ K * (K - 1) * m * m := Nat.mul_le_mul h2 hm
      omega
    exact ⟨hCap, hSepBound, Nat.lt_of_lt_of_le hPos hSepBound⟩

/-!
## 4. Discrete Tropical JEPA with Spohn Uncertainty: Stability, Branching, and Asymmetry
-/

/-- Exact minimum over a nonempty `Fin (m + 1)`-indexed family of extended costs `Cost = ℕ ∪ {∞}`. -/
def finMinCost : {m : Nat} → (Fin (m + 1) → Cost) → Cost
  | 0, g => g ⟨0, Nat.zero_lt_succ 0⟩
  | m + 1, g =>
    Cost.min
      (finMinCost (fun z : Fin (m + 1) => g ⟨z.val, Nat.lt_succ_of_lt z.isLt⟩))
      (g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

/-- Discrete Tropical JEPA energy over a Lawvere latent space `(L, M.dist)` with finite Spohn cause set
`Fin (m + 1)`: `E(x, y) = min_{z} (rank z + d(pred x z, enc y))`. -/
def jepaEnergy {S L : Type} {m : Nat}
    (M : LawvereSpace L)
    (rank : Fin (m + 1) → Cost)
    (pred : S → Fin (m + 1) → L)
    (enc : S → L)
    (x y : S) : Cost :=
  finMinCost (fun z => Cost.add (rank z) (M.dist (pred x z) (enc y)))

/-- Symmetric integer `L_1` distance as a Lawvere space on `Int`. -/
def intL1Lawvere : LawvereSpace Int where
  dist a b := Cost.finite (a - b).natAbs
  zero_self a := by
    change Cost.finite (a - a).natAbs = Cost.finite 0
    have h : (a - a).natAbs = 0 := by omega
    rw [h]
  triangle a b c := by
    change (a - c).natAbs ≤ (a - b).natAbs + (b - c).natAbs
    omega

/-- Directed `Int^d` Lawvere quasimetric summing positive coordinate advances `max(0, y_i - x_i)`. -/
def intVecDirectedLawvere (d : Nat) : LawvereSpace (Fin d → Int) where
  dist x y := Cost.finite (((List.finRange d).map (fun i => if x i ≤ y i then (y i - x i).toNat else 0)).sum)
  zero_self x := by
    have hEq :
        (List.finRange d).map (fun i => if x i ≤ x i then (x i - x i).toNat else 0) =
        (List.finRange d).map (fun _ => 0) := by
      apply List.map_congr_left
      intro i _
      simp
    change Cost.finite _ = Cost.finite 0
    rw [hEq, list_sum_map_const, Nat.mul_zero]
  triangle x y z := by
    change
      ((List.finRange d).map (fun i => if x i ≤ z i then (z i - x i).toNat else 0)).sum ≤
      ((List.finRange d).map (fun i => if x i ≤ y i then (y i - x i).toNat else 0)).sum +
      ((List.finRange d).map (fun i => if y i ≤ z i then (z i - y i).toNat else 0)).sum
    rw [← list_sum_map_add]
    apply list_sum_map_le
    intro i _
    by_cases hxy : x i ≤ y i <;> by_cases hyz : y i ≤ z i <;> by_cases hxz : x i ≤ z i <;>
      simp [hxy, hyz, hxz] <;> omega

/-- Concrete irreversible directed Lawvere quasimetric on `Int`: forward step `a < b` costs `1`,
reverse step `b < a` is unreachable (`Cost.inf`), and `a = b` costs `0`. -/
def irrevLawvere : LawvereSpace Int where
  dist a b :=
    if a = b then Cost.finite 0
    else if a < b then Cost.finite 1
    else Cost.inf
  zero_self a := by simp
  triangle a b c := by
    by_cases hac : a = c
    · simp only [hac, ↓reduceIte]
      exact Cost.zero_le _
    · by_cases hLt : a < c
      · simp only [hac, hLt, ↓reduceIte]
        by_cases hab : a = b
        · subst hab
          simp [hac, hLt, Cost.add, Cost.le]
        · by_cases hbc : b = c
          · subst hbc
            simp [hab, hLt, Cost.add, Cost.le]
          · by_cases h1 : a < b <;> by_cases h2 : b < c <;>
              simp [hab, hbc, h1, h2, Cost.add, Cost.le]
      · simp only [hac, hLt, ↓reduceIte]
        have hGt : c < a := by omega
        by_cases hab : a = b
        · subst hab
          have hNC : ¬ a < c := by omega
          simp [hac, hNC, Cost.add, Cost.le]
        · by_cases h1 : a < b
          · have h2 : ¬ b = c := by omega
            have h3 : ¬ b < c := by omega
            simp [hab, h1, h2, h3, Cost.add, Cost.le]
          · simp [hab, h1, Cost.add, Cost.le]

/-- Concrete 2-branch Spohn rank assignment (`rank 0 = rank 1 = 0`, both branches plausible). -/
def branchSpohnRank (_ : Fin 2) : Cost :=
  Cost.finite 0

/-- Concrete 2-branch predictor yielding `-10` under cause `z = 0` and `+10` under cause `z = 1`. -/
def branchTwoPred (_ : Int) (z : Fin 2) : Int :=
  if z.val = 0 then -10 else 10

private theorem finMinCost_le : {m : Nat} → (g : Fin (m + 1) → Cost) → (z : Fin (m + 1)) →
    Cost.le (finMinCost g) (g z)
  | 0, g, z => by
    have hz : z = ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext
      have := z.isLt
      omega
    rw [hz]
    exact Cost.le_refl _
  | m + 1, g, z => by
    dsimp only [finMinCost]
    by_cases hLt : z.val < m + 1
    · have hRec := finMinCost_le
        (fun k : Fin (m + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        ⟨z.val, hLt⟩
      have hEq : g ⟨z.val, Nat.lt_succ_of_lt hLt⟩ = g z := by congr 1
      rw [hEq] at hRec
      exact Cost.le_trans (Cost.min_le_left _ _) hRec
    · have hz : z = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext
        dsimp only
        have := z.isLt
        omega
      rw [hz]
      exact Cost.min_le_right _ _

private theorem finMinCost_attained : {m : Nat} → (g : Fin (m + 1) → Cost) →
    ∃ z : Fin (m + 1), finMinCost g = g z
  | 0, g => ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩
  | m + 1, g => by
    dsimp only [finMinCost]
    cases Cost.min_cases
        (finMinCost (fun k : Fin (m + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
        (g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) with
    | inl hL =>
      let ⟨k, hk⟩ := finMinCost_attained (fun k : Fin (m + 1) => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      exact ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, hL.trans hk⟩
    | inr hR =>
      exact ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, hR⟩

private theorem finMinCost_le_add {m : Nat} (g1 g2 : Fin (m + 1) → Cost) (c : Cost)
    (h : ∀ z : Fin (m + 1), Cost.le (g1 z) (Cost.add (g2 z) c)) :
    Cost.le (finMinCost g1) (Cost.add (finMinCost g2) c) := by
  let ⟨z0, hz0⟩ := finMinCost_attained g2
  rw [hz0]
  exact Cost.le_trans (finMinCost_le g1 z0) (h z0)

private theorem int_abs_two_branches (p : Int) :
    10 ≤ Nat.max (p - (-10)).natAbs (p - 10).natAbs := by
  have hL := Nat.le_max_left (p - (-10)).natAbs (p - 10).natAbs
  have hR := Nat.le_max_right (p - (-10)).natAbs (p - 10).natAbs
  by_cases hp : 0 ≤ p
  · have h1 : p - (-10) = ((p - (-10)).natAbs : Int) := (Int.natAbs_of_nonneg (by omega)).symm
    have h10 : 10 ≤ (p - (-10)).natAbs := by omega
    exact Nat.le_trans h10 hL
  · have h2 : 10 - p = ((p - 10).natAbs : Int) := by
      have hNeg : -(p - 10) = 10 - p := by omega
      have hAbs : (p - 10).natAbs = (10 - p).natAbs := by
        rw [← hNeg, Int.natAbs_neg]
      rw [hAbs]
      exact (Int.natAbs_of_nonneg (by omega)).symm
    have h10 : 10 ≤ (p - 10).natAbs := by omega
    exact Nat.le_trans h10 hR

/-- Discrete Tropical JEPA with Spohn Uncertainty Soundness Theorem:
1. Target `1`-Lipschitz stability: perturbing `enc y1` to `enc y2` by at most `Δ` shifts `jepaEnergy`
   by at most `Δ` across any Lawvere latent space (including `intVecDirectedLawvere d`).
2. Input `1`-Lipschitz stability: if every cause branch `pred · z` is `1`-Lipschitz from `(S, MS)` to `(L, ML)`,
   then `jepaEnergy` is `1`-Lipschitz in its context input `x`.
3. Multi-modal branching optimality without averaging: on a symmetric two-branch target `{-10, +10}`,
   the 2-cause JEPA achieves exact energy `0` on both branches, whereas EVERY deterministic unimodal
   point predictor incurs worst-case error at least `10 > 0`.
4. Irreversible asymmetry: `irrevLawvere` strictly separates forward `0 → 5` (`Cost.finite 1`) from
   reverse `5 → 0` (`Cost.inf`), whereas symmetric `L_1` latent distance forces `d(f 0, f 5) = d(f 5, f 0)`
   for every encoder `f : Int → Int`. -/
theorem tropical_jepa_spohn_uncertainty_sound :
    (∀ {S L : Type} {m : Nat}
      (ML : LawvereSpace L) (rank : Fin (m + 1) → Cost)
      (pred : S → Fin (m + 1) → L) (enc : S → L)
      (x y1 y2 : S) (Δ : Cost),
      Cost.le (ML.dist (enc y1) (enc y2)) Δ →
      Cost.le (jepaEnergy ML rank pred enc x y2)
        (Cost.add (jepaEnergy ML rank pred enc x y1) Δ)) ∧
    (∀ {S L : Type} {m : Nat}
      (MS : LawvereSpace S) (ML : LawvereSpace L) (rank : Fin (m + 1) → Cost)
      (pred : S → Fin (m + 1) → L) (enc : S → L),
      (∀ z : Fin (m + 1), IsOneLipschitz MS ML (fun s => pred s z)) →
      ∀ x1 x2 y : S,
        Cost.le (jepaEnergy ML rank pred enc x2 y)
          (Cost.add (MS.dist x2 x1) (jepaEnergy ML rank pred enc x1 y))) ∧
    (jepaEnergy intL1Lawvere branchSpohnRank branchTwoPred id 0 (-10) = Cost.finite 0 ∧
      jepaEnergy intL1Lawvere branchSpohnRank branchTwoPred id 0 10 = Cost.finite 0 ∧
      (∀ p : Int, 10 ≤ Nat.max (p - (-10)).natAbs (p - 10).natAbs ∧ (0 : Nat) < 10) ∧
      (∀ pred1 : Int → Fin 1 → Int,
        Cost.le (Cost.finite 10)
          (Cost.max
            (jepaEnergy intL1Lawvere (fun _ => Cost.finite 0) pred1 id 0 (-10))
            (jepaEnergy intL1Lawvere (fun _ => Cost.finite 0) pred1 id 0 10)))) ∧
    (irrevLawvere.dist 0 5 = Cost.finite 1 ∧
      irrevLawvere.dist 5 0 = Cost.inf ∧
      irrevLawvere.dist 0 5 ≠ irrevLawvere.dist 5 0 ∧
      jepaEnergy irrevLawvere (fun _ : Fin 1 => Cost.finite 0) (fun s _ => s) id 0 5 = Cost.finite 1 ∧
      jepaEnergy irrevLawvere (fun _ : Fin 1 => Cost.finite 0) (fun s _ => s) id 5 0 = Cost.inf ∧
      ∀ f : Int → Int, intL1Lawvere.dist (f 0) (f 5) = intL1Lawvere.dist (f 5) (f 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S L m ML rank pred enc x y1 y2 Δ hDelta
    unfold jepaEnergy
    apply finMinCost_le_add
    intro z
    have hTri := ML.triangle (pred x z) (enc y1) (enc y2)
    have hStep := Cost.add_le_add (Cost.le_refl (ML.dist (pred x z) (enc y1))) hDelta
    have hDist := Cost.le_trans hTri hStep
    have hAdd := Cost.add_le_add (Cost.le_refl (rank z)) hDist
    rw [← Cost.add_assoc] at hAdd
    exact hAdd
  · intro S L m MS ML rank pred enc hLip x1 x2 y
    unfold jepaEnergy
    rw [Cost.add_comm]
    apply finMinCost_le_add
    intro z
    have hTri := ML.triangle (pred x2 z) (pred x1 z) (enc y)
    have hStep := Cost.add_le_add (hLip z x2 x1) (Cost.le_refl (ML.dist (pred x1 z) (enc y)))
    have hDist := Cost.le_trans hTri hStep
    have hAdd := Cost.add_le_add (Cost.le_refl (rank z)) hDist
    have hRearrange :
        Cost.add (rank z) (Cost.add (MS.dist x2 x1) (ML.dist (pred x1 z) (enc y))) =
        Cost.add (Cost.add (rank z) (ML.dist (pred x1 z) (enc y))) (MS.dist x2 x1) := by
      rw [← Cost.add_assoc, Cost.add_comm (rank z) (MS.dist x2 x1), Cost.add_assoc, Cost.add_comm (MS.dist x2 x1)]
    rw [hRearrange] at hAdd
    exact hAdd
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro p
      exact ⟨int_abs_two_branches p, by decide⟩
    · intro pred1
      dsimp only [jepaEnergy, finMinCost, intL1Lawvere, id, Cost.add, Cost.max, Cost.le]
      change 10 ≤ Nat.max (0 + (pred1 0 ⟨0, Nat.zero_lt_succ 0⟩ - -10).natAbs)
        (0 + (pred1 0 ⟨0, Nat.zero_lt_succ 0⟩ - 10).natAbs)
      rw [Nat.zero_add, Nat.zero_add]
      exact int_abs_two_branches (pred1 0 ⟨0, Nat.zero_lt_succ 0⟩)
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro f
    dsimp only [intL1Lawvere]
    apply congrArg Cost.finite
    omega

/-!
## 5. Multi-Rate Causal Transport Delay Identifiability (Unknown Transducer)
-/

/-- Exact transducer-free functional contradiction count for candidate transport lag `lag`
between a base-rate driver `driver : Nat → A` and an observer `obs : Nat → O` sampled at
integer stride `stride` over an arbitrary finite sample schedule `samples : List Nat`:
counts ordered sample pairs `(i, j) ∈ samples × samples` whose candidate causal driver values
collide (`driver (stride * i - lag) = driver (stride * j - lag)`) yet whose observations
disagree (`obs i ≠ obs j`). Takes ZERO reference to any transducer `f : A → O`. -/
def scheduleContradictionCount {A O : Type} [DecidableEq A] [DecidableEq O]
    (driver : Nat → A) (obs : Nat → O) (stride : Nat) (samples : List Nat) (lag : Nat) : Nat :=
  (samples.map (fun i =>
    (samples.filter (fun j =>
      decide (driver (stride * i - lag) = driver (stride * j - lag) ∧ obs i ≠ obs j))).length)).sum

/-- Multi-rate transducer-free functional contradiction count on observer sample window
`[maxLag, maxLag + window)` sampled at integer cadence `stride ≥ 1`. -/
def contradictionCount {A O : Type} [DecidableEq A] [DecidableEq O]
    (driver : Nat → A) (obs : Nat → O) (stride maxLag window lag : Nat) : Nat :=
  scheduleContradictionCount driver obs stride
    ((List.range window).map (fun i => maxLag + i)) lag

/-- Concrete aperiodic binary base-rate driver over ticks `t : Nat`. -/
def witnessMultiRateDriver (t : Nat) : Bool :=
  decide (t = 7 ∨ t = 9 ∨ t = 13 ∨ t = 15 ∨ t = 16 ∨ t = 20 ∨ t = 21 ∨ t = 25)

/-- Concrete non-identity unknown transducer `f(b) = !b` (NOT passed to `contradictionCount`). -/
def witnessMultiRateF (b : Bool) : Bool :=
  !b

/-- Concrete slow multi-rate observer sampled at stride `r = 2` with sub-sample causal transport
delay `Δ = 3`: `obs k = f (driver (2 * k - 3))` for all `2 * k ≥ 3`. -/
def witnessMultiRateObs (k : Nat) : Bool :=
  if 3 ≤ 2 * k then witnessMultiRateF (witnessMultiRateDriver (2 * k - 3)) else false

private theorem list_filter_pos_of_mem {α : Type} (l : List α) (p : α → Bool) (x : α)
    (hx : x ∈ l) (hp : p x = true) :
    0 < (l.filter p).length := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hx with
    | head =>
      rw [hp]
      simp
    | tail _ hMem =>
      have hRest := ih hMem
      cases p a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRest
      | true =>
        simp only [↓reduceIte, List.length_cons]
        omega

private theorem list_sum_map_pos_of_mem {α : Type} (l : List α) (f : α → Nat) (x : α)
    (hx : x ∈ l) (hPos : 0 < f x) :
    0 < (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases hx with
    | head => omega
    | tail _ hMem =>
      have hRest := ih hMem
      omega

private theorem list_filter_false_on_mem {α : Type} (l : List α) (p : α → Bool)
    (hAll : ∀ x, x ∈ l → p x = false) :
    (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, hAll a (List.Mem.head rest)]
    exact ih (fun y hy => hAll y (List.Mem.tail a hy))

private theorem list_sum_map_zero_of_all {α : Type} (l : List α) (f : α → Nat)
    (hAll : ∀ x, x ∈ l → f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, hAll a (List.Mem.head rest), Nat.zero_add]
    exact ih (fun y hy => hAll y (List.Mem.tail a hy))

private theorem scheduleContradictionCount_zero_at_true {A O : Type} [DecidableEq A] [DecidableEq O]
    (driver : Nat → A) (obs : Nat → O) (f : A → O)
    (stride Δ : Nat) (samples : List Nat)
    (hSamples : ∀ k, k ∈ samples → Δ ≤ stride * k)
    (hCausal : ∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) :
    scheduleContradictionCount driver obs stride samples Δ = 0 := by
  unfold scheduleContradictionCount
  apply list_sum_map_zero_of_all
  intro i hi
  apply list_filter_false_on_mem
  intro j hj
  have hObsI := hCausal i (hSamples i hi)
  have hObsJ := hCausal j (hSamples j hj)
  by_cases hColl : driver (stride * i - Δ) = driver (stride * j - Δ)
  · have hEqObs : obs i = obs j := by
      rw [hObsI, hObsJ, hColl]
    simp [hColl, hEqObs]
  · simp [hColl]

private theorem stride_mul_ge_of_pos {stride maxLag Δ i : Nat}
    (hStride : 1 ≤ stride) (hDelta : Δ ≤ maxLag) :
    Δ ≤ stride * (maxLag + i) := by
  have h1 : maxLag + i ≤ stride * (maxLag + i) := by
    calc
      maxLag + i = 1 * (maxLag + i) := (Nat.one_mul _).symm
      _ ≤ stride * (maxLag + i) := Nat.mul_le_mul_right (maxLag + i) hStride
  omega

private theorem contradictionCount_zero_at_true {A O : Type} [DecidableEq A] [DecidableEq O]
    (driver : Nat → A) (obs : Nat → O) (f : A → O)
    (stride Δ maxLag window : Nat)
    (hStride : 1 ≤ stride)
    (hDelta : Δ ≤ maxLag)
    (hCausal : ∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) :
    contradictionCount driver obs stride maxLag window Δ = 0 := by
  unfold contradictionCount
  apply scheduleContradictionCount_zero_at_true driver obs f stride Δ _ _ hCausal
  intro k hk
  rcases List.mem_map.mp hk with ⟨i, _, rfl⟩
  exact stride_mul_ge_of_pos hStride hDelta

/-- Multi-Rate Causal Transport Delay Identifiability Theorem (Unknown Transducer):
1. Zero contradictions at true delay `Δ` for ANY unknown transducer `f : A → O` and ANY finite
   multi-rate or irregular sample schedule `samples` (and in particular on window `[maxLag, maxLag + window)`
   at any integer stride `stride ≥ 1`): `contradictionCount driver obs stride maxLag window Δ = 0`
   with ZERO reference to `f`.
2. Unknown-transducer strict identifiability and unique global minimizer: if `stride ≥ 1`, `Δ ≤ maxLag`,
   and for every wrong lag `δ ≠ Δ` (`δ ≤ maxLag`) there exist two sample instants colliding under `δ`
   (`driver (stride * (maxLag + i) - δ) = driver (stride * (maxLag + j) - δ)`) whose outputs disagree
   (`f (driver (stride * (maxLag + i) - Δ)) ≠ f (driver (stride * (maxLag + j) - Δ))`), then:
   - `0 < contradictionCount driver obs stride maxLag window δ` for all `δ ≠ Δ`;
   - NO unknown function `g : A → O` whatsoever can explain lag `δ` on the window;
   - `contradictionCount ... δ = 0 ↔ δ = Δ`;
   - `Δ` is the UNIQUE global minimizer of transducer-free `contradictionCount` on `[0, maxLag]`.
3. Concrete multi-rate witness (`stride = 2, Δ = 3, maxLag = 5, window = 10`, unknown `f = Bool.not`
   NOT passed to `contradictionCount`): exact `0` contradictions at `δ = 3`, strictly positive
   contradictions at every wrong lag `δ ∈ {0, 1, 2, 4, 5}`, and exact `= 0 ↔ δ = 3` characterization. -/
theorem multi_rate_causal_delay_identifiability :
    (∀ {A O : Type} [DecidableEq A] [DecidableEq O]
      (driver : Nat → A) (obs : Nat → O) (f : A → O)
      (stride Δ : Nat) (samples : List Nat),
      (∀ k, k ∈ samples → Δ ≤ stride * k) →
      (∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) →
      scheduleContradictionCount driver obs stride samples Δ = 0) ∧
    (∀ {A O : Type} [DecidableEq A] [DecidableEq O]
      (driver : Nat → A) (obs : Nat → O) (f : A → O)
      (stride Δ maxLag window : Nat),
      1 ≤ stride →
      Δ ≤ maxLag →
      (∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) →
      contradictionCount driver obs stride maxLag window Δ = 0) ∧
    (∀ {A O : Type} [DecidableEq A] [DecidableEq O]
      (driver : Nat → A) (obs : Nat → O) (f : A → O)
      (stride Δ maxLag window : Nat),
      1 ≤ stride →
      Δ ≤ maxLag →
      (∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) →
      (∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        ∃ i j : Nat, i < window ∧ j < window ∧
          driver (stride * (maxLag + i) - δ) = driver (stride * (maxLag + j) - δ) ∧
          f (driver (stride * (maxLag + i) - Δ)) ≠ f (driver (stride * (maxLag + j) - Δ))) →
      (∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        0 < contradictionCount driver obs stride maxLag window δ) ∧
      (∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        ∀ g : A → O, ¬ (∀ t : Nat, t < window →
          obs (maxLag + t) = g (driver (stride * (maxLag + t) - δ)))) ∧
      (∀ δ : Nat, δ ≤ maxLag →
        (contradictionCount driver obs stride maxLag window δ = 0 ↔ δ = Δ)) ∧
      (∀ δ : Nat, δ ≤ maxLag →
        (∀ δ' : Nat, δ' ≤ maxLag →
          contradictionCount driver obs stride maxLag window δ ≤
          contradictionCount driver obs stride maxLag window δ') →
        δ = Δ)) ∧
    (contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 3 = 0 ∧
      0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 0 ∧
      0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 1 ∧
      0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 2 ∧
      0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 4 ∧
      0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 5 ∧
      (∀ δ : Nat, δ ≤ 5 →
        (contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 δ = 0 ↔ δ = 3))) := by
  refine ⟨fun driver obs f stride Δ samples hSamples hCausal =>
      scheduleContradictionCount_zero_at_true driver obs f stride Δ samples hSamples hCausal,
    fun driver obs f stride Δ maxLag window hStride hDelta hCausal =>
      contradictionCount_zero_at_true driver obs f stride Δ maxLag window hStride hDelta hCausal,
    ?_, ?_⟩
  · intro A O _ _ driver obs f stride Δ maxLag window hStride hDelta hCausal hDist
    have hZero := contradictionCount_zero_at_true driver obs f stride Δ maxLag window hStride hDelta hCausal
    have hPos : ∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        0 < contradictionCount driver obs stride maxLag window δ := by
      intro δ hLe hNe
      let ⟨i, j, hi, hj, hColl, hDiff⟩ := hDist δ hLe hNe
      have hObsI : obs (maxLag + i) = f (driver (stride * (maxLag + i) - Δ)) :=
        hCausal (maxLag + i) (stride_mul_ge_of_pos hStride hDelta)
      have hObsJ : obs (maxLag + j) = f (driver (stride * (maxLag + j) - Δ)) :=
        hCausal (maxLag + j) (stride_mul_ge_of_pos hStride hDelta)
      have hObsNe : obs (maxLag + i) ≠ obs (maxLag + j) := by
        rw [hObsI, hObsJ]
        exact hDiff
      unfold contradictionCount scheduleContradictionCount
      let samples := (List.range window).map (fun t => maxLag + t)
      have hMemI : maxLag + i ∈ samples :=
        List.mem_map_of_mem (List.mem_range.mpr hi)
      have hMemJ : maxLag + j ∈ samples :=
        List.mem_map_of_mem (List.mem_range.mpr hj)
      apply list_sum_map_pos_of_mem samples _ (maxLag + i) hMemI
      apply list_filter_pos_of_mem samples _ (maxLag + j) hMemJ
      simp [hColl, hObsNe]
    have hNoG : ∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        ∀ g : A → O, ¬ (∀ t : Nat, t < window →
          obs (maxLag + t) = g (driver (stride * (maxLag + t) - δ))) := by
      intro δ hLe hNe g hExplains
      let ⟨i, j, hi, hj, hColl, hDiff⟩ := hDist δ hLe hNe
      have hObsI : obs (maxLag + i) = f (driver (stride * (maxLag + i) - Δ)) :=
        hCausal (maxLag + i) (stride_mul_ge_of_pos hStride hDelta)
      have hObsJ : obs (maxLag + j) = f (driver (stride * (maxLag + j) - Δ)) :=
        hCausal (maxLag + j) (stride_mul_ge_of_pos hStride hDelta)
      have hGi := hExplains i hi
      have hGj := hExplains j hj
      have hEqObs : obs (maxLag + i) = obs (maxLag + j) := by
        rw [hGi, hGj, hColl]
      rw [hObsI, hObsJ] at hEqObs
      exact hDiff hEqObs
    refine ⟨hPos, hNoG, ?_, ?_⟩
    · intro δ hLe
      constructor
      · intro hDisc0
        by_cases hEq : δ = Δ
        · exact hEq
        · have hGt := hPos δ hLe hEq
          omega
      · intro hEq
        rw [hEq]
        exact hZero
    · intro δ hLe hMin
      have hLeTrue := hMin Δ hDelta
      rw [hZero] at hLeTrue
      by_cases hEq : δ = Δ
      · exact hEq
      · have hGt := hPos δ hLe hEq
        omega
  · have h0 : 0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 0 := by decide
    have h1 : 0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 1 := by decide
    have h2 : 0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 2 := by decide
    have h3 : contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 3 = 0 := by decide
    have h4 : 0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 4 := by decide
    have h5 : 0 < contradictionCount witnessMultiRateDriver witnessMultiRateObs 2 5 10 5 := by decide
    refine ⟨h3, h0, h1, h2, h4, h5, ?_⟩
    intro δ hLe
    constructor
    · intro hZ
      match δ with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => rfl
      | 4 => omega
      | 5 => omega
      | n + 6 => omega
    · intro hEq
      rw [hEq]
      exact h3

end Link
