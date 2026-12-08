import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Scale-Separable Linear Staged Synthesis vs. Monolithic Exponential Search
-/

/-- Total synthesis search work summed across `k` staged levels. -/
def stagedSearchWork (k : Nat) (stageWork : Nat → Nat) : Nat :=
  ((List.range k).map stageWork).sum

private theorem stagedSearchWork_const (k B : Nat) :
    stagedSearchWork k (fun _ => B) = k * B := by
  unfold stagedSearchWork
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.succ_mul]

private theorem stagedSearchWork_le_of_bound (k B : Nat) (stageWork : Nat → Nat)
    (hBound : ∀ ℓ : Nat, ℓ < k → stageWork ℓ ≤ B) :
    stagedSearchWork k stageWork ≤ k * B := by
  unfold stagedSearchWork
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hPrev := ih (fun ℓ hℓ => hBound ℓ (Nat.lt_succ_of_lt hℓ))
    have hLast := hBound m (Nat.lt_succ_self m)
    rw [Nat.succ_mul]
    exact Nat.add_le_add hPrev hLast

private theorem nat_pow_le_pow_right_two {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hDiff : a + (b - a) = b := Nat.add_sub_of_le h
  rw [← hDiff, Nat.pow_add]
  have hPos : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow (b - a) 2 (by decide)
  have hMul := Nat.mul_le_mul_left (2 ^ a) hPos
  simpa using hMul

private theorem nat_pow_lt_pow_right_two {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hSucc : a + 1 ≤ b := h
  have hLe := nat_pow_le_pow_right_two hSucc
  have hStep : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hPos : 0 < 2 ^ a := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow a 2 (by decide)))
    omega
  exact Nat.lt_of_lt_of_le hStep hLe

private theorem linear_mul_pow_lt_exp_pow (k c : Nat) (hk : 2 ≤ k) (hc : 2 ≤ c) :
    k * 2 ^ c < 2 ^ (k * c) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have hmEq : m = 1 := by omega
      subst hmEq
      have hLhs : (1 + 1) * 2 ^ c = 2 ^ (c + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hLhs]
      apply nat_pow_lt_pow_right_two
      have hMul : (1 + 1) * c = c + c := by omega
      omega
    · have hmGe : 2 ≤ m := by omega
      have hIh := ih hmGe
      have hTwoLe : 2 ≤ 2 ^ c := by
        have h4 : 2 ^ 2 ≤ 2 ^ c := nat_pow_le_pow_right_two hc
        omega
      have hStep1 : (m + 1) * 2 ^ c ≤ 2 * (m * 2 ^ c) := by
        rw [Nat.succ_mul]
        have hOne : 1 * 2 ^ c ≤ m * 2 ^ c := Nat.mul_le_mul_right (2 ^ c) (by omega)
        omega
      have hStep2 : 2 * (m * 2 ^ c) < 2 * 2 ^ (m * c) := by
        omega
      have hStep3 : 2 * 2 ^ (m * c) ≤ 2 ^ c * 2 ^ (m * c) :=
        Nat.mul_le_mul_right (2 ^ (m * c)) hTwoLe
      have hRhs : 2 ^ c * 2 ^ (m * c) = 2 ^ ((m + 1) * c) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.succ_mul]
      omega

private theorem linear_mul_pow_succ_lt_exp_pow (k c : Nat) (hk : 2 ≤ k) (hc : 4 ≤ c) :
    k * 2 ^ (c + 1) < 2 ^ (k * c) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have hmEq : m = 1 := by omega
      subst hmEq
      have hLhs : (1 + 1) * 2 ^ (c + 1) = 2 ^ (c + 2) := by
        rw [Nat.mul_comm]
        rfl
      rw [hLhs]
      apply nat_pow_lt_pow_right_two
      have hMul : (1 + 1) * c = c + c := by omega
      omega
    · have hmGe : 2 ≤ m := by omega
      have hIh := ih hmGe
      have hTwoLe : 2 ≤ 2 ^ c := by
        have h16 : 2 ^ 4 ≤ 2 ^ c := nat_pow_le_pow_right_two hc
        omega
      have hStep1 : (m + 1) * 2 ^ (c + 1) ≤ 2 * (m * 2 ^ (c + 1)) := by
        rw [Nat.succ_mul]
        have hOne : 1 * 2 ^ (c + 1) ≤ m * 2 ^ (c + 1) :=
          Nat.mul_le_mul_right (2 ^ (c + 1)) (by omega)
        omega
      have hStep2 : 2 * (m * 2 ^ (c + 1)) < 2 * 2 ^ (m * c) := by
        omega
      have hStep3 : 2 * 2 ^ (m * c) ≤ 2 ^ c * 2 ^ (m * c) :=
        Nat.mul_le_mul_right (2 ^ (m * c)) hTwoLe
      have hRhs : 2 ^ c * 2 ^ (m * c) = 2 ^ ((m + 1) * c) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.succ_mul]
      omega

/-- Scale-Separable Linear-vs-Exponential Climb Theorem:
1. Exact staged sum identity: `∑_{ℓ=0}^{k-1} (W * M * 2^(c+1) * τ) = k * (W * M * 2^(c+1) * τ)`,
   and any stage sequence bounded by `W * M * 2^(c+1) * τ` per stage sums to at most that product.
2. General exponential domination: for all `k ≥ 2`, `c ≥ 2`, `k * 2^c < 2^(k * c)`, and for all
   `k ≥ 2`, `c ≥ 4`, `k * 2^(c + 1) < 2^(k * c)`.
3. Concrete separation witness (`W = 1, M = 7, τ = 1, c = 8, k = 4`):
   `4 * 7 * 2^9 = 14336 < 2^(4 * 8) = 4294967296`. -/
theorem scale_separable_linear_vs_exponential_climb :
    (∀ (k c W M τ : Nat),
      stagedSearchWork k (fun _ => W * M * 2 ^ (c + 1) * τ) =
        k * (W * M * 2 ^ (c + 1) * τ)) ∧
    (∀ (k c W M τ : Nat) (stageWork : Nat → Nat),
      (∀ ℓ : Nat, ℓ < k → stageWork ℓ ≤ W * M * 2 ^ (c + 1) * τ) →
      stagedSearchWork k stageWork ≤ k * (W * M * 2 ^ (c + 1) * τ)) ∧
    (∀ k c : Nat, 2 ≤ k → 2 ≤ c → k * 2 ^ c < 2 ^ (k * c)) ∧
    (∀ k c : Nat, 2 ≤ k → 4 ≤ c → k * 2 ^ (c + 1) < 2 ^ (k * c)) ∧
    (stagedSearchWork 4 (fun _ => 1 * 7 * 2 ^ (8 + 1) * 1) = 14336 ∧
      2 ^ (4 * 8) = 4294967296 ∧
      stagedSearchWork 4 (fun _ => 1 * 7 * 2 ^ (8 + 1) * 1) < 2 ^ (4 * 8)) := by
  refine ⟨?_, ?_, linear_mul_pow_lt_exp_pow, linear_mul_pow_succ_lt_exp_pow, ?_⟩
  · intro k c W M τ
    exact stagedSearchWork_const k (W * M * 2 ^ (c + 1) * τ)
  · intro k c W M τ stageWork hBound
    exact stagedSearchWork_le_of_bound k (W * M * 2 ^ (c + 1) * τ) stageWork hBound
  · refine ⟨by decide, rfl, ?_⟩
    have hL : stagedSearchWork 4 (fun _ => 1 * 7 * 2 ^ (8 + 1) * 1) = 14336 := by decide
    have hR : 2 ^ (4 * 8) = 4294967296 := rfl
    rw [hL, hR]
    decide

/-!
## 2. `k`-XOR Balanced Marginal Barrier and Exact `𝔽₂` Parity Identification
-/

/-- Prepend bit `b` onto a `k`-bit Boolean vector `v : Fin k → Bool`. -/
def consVec {k : Nat} (b : Bool) (v : Fin k → Bool) (i : Fin (k + 1)) : Bool :=
  match i with
  | ⟨0, _⟩ => b
  | ⟨m + 1, h⟩ => v ⟨m, Nat.lt_of_succ_lt_succ h⟩

/-- Drop coordinate `0` of a `(k + 1)`-bit Boolean vector. -/
def tailVec {k : Nat} (v : Fin (k + 1) → Bool) (i : Fin k) : Bool :=
  v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- `k`-bit XOR parity function on `Fin k → Bool`. -/
def xorAll : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | _ + 1, v => xor (v ⟨0, Nat.zero_lt_succ _⟩) (xorAll (tailVec v))

/-- Coordinate-flip involution toggling bit `j` of `v : Fin k → Bool`. -/
def flipAt {k : Nat} (j : Fin k) (v : Fin k → Bool) (i : Fin k) : Bool :=
  if i = j then !(v i) else v i

/-- Exhaustive constructive enumeration of all `2^k` vectors in `Fin k → Bool`. -/
def allVecs : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 => (allVecs k).map (consVec false) ++ (allVecs k).map (consVec true)

/-- Compatibility check between a partial coordinate assignment `mask : Fin k → Option Bool`
and a Boolean input vector `v : Fin k → Bool`. -/
def matchesMask : {k : Nat} → (Fin k → Option Bool) → (Fin k → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, mask, v =>
    let headOk := match mask ⟨0, Nat.zero_lt_succ _⟩ with
      | none => true
      | some b => decide (v ⟨0, Nat.zero_lt_succ _⟩ = b)
    headOk && matchesMask (fun i => mask ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailVec v)

/-- Number of unfixed (free) coordinates in a partial assignment `mask : Fin k → Option Bool`. -/
def freeCount : {k : Nat} → (Fin k → Option Bool) → Nat
  | 0, _ => 0
  | _ + 1, mask =>
    (match mask ⟨0, Nat.zero_lt_succ _⟩ with
      | none => 1
      | some _ => 0) +
    freeCount (fun i => mask ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Count of inputs compatible with partial assignment `mask` whose `k`-XOR parity equals `target`. -/
def countMaskedXor (k : Nat) (mask : Fin k → Option Bool) (target : Bool) : Nat :=
  ((allVecs k).filter (fun v => matchesMask mask v && decide (xorAll v = target))).length

/-- Linear `𝔽₂` coordinate sum `(∑_{i=0}^{k-1} v_i) mod 2`. -/
def f2ParitySum {k : Nat} (v : Fin k → Bool) : Nat :=
  ((List.finRange k).map (fun i => if v i then 1 else 0)).sum % 2

private theorem tailVec_consVec {k : Nat} (b : Bool) (w : Fin k → Bool) :
    tailVec (consVec b w) = w := by
  funext i
  rfl

private theorem xorAll_consVec {k : Nat} (b : Bool) (w : Fin k → Bool) :
    xorAll (consVec b w) = xor b (xorAll w) := by
  dsimp only [xorAll]
  rw [tailVec_consVec]
  rfl

private theorem flipAt_invol {k : Nat} (j : Fin k) (v : Fin k → Bool) :
    flipAt j (flipAt j v) = v := by
  funext i
  unfold flipAt
  by_cases h : i = j
  · simp [h]
  · simp [h]

private theorem xorAll_flipAt : {k : Nat} → (j : Fin k) → (v : Fin k → Bool) →
    xorAll (flipAt j v) = !(xorAll v)
  | 0, j, _ => Fin.elim0 j
  | k + 1, j, v => by
    dsimp only [xorAll]
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := by
        apply Fin.ext
        exact hj
      subst hj0
      have hHead : flipAt ⟨0, Nat.zero_lt_succ k⟩ v ⟨0, Nat.zero_lt_succ k⟩ =
          !(v ⟨0, Nat.zero_lt_succ k⟩) := by
        simp [flipAt]
      have hTail : tailVec (flipAt ⟨0, Nat.zero_lt_succ k⟩ v) = tailVec v := by
        funext i
        unfold tailVec flipAt
        simp
      rw [hHead, hTail]
      cases v ⟨0, Nat.zero_lt_succ k⟩ <;> cases xorAll (tailVec v) <;> rfl
    | succ m =>
      have hmLt : m < k := by
        have := j.isLt
        omega
      have hjSucc : j = ⟨m + 1, Nat.succ_lt_succ hmLt⟩ := by
        apply Fin.ext
        exact hj
      subst hjSucc
      have hHead : flipAt ⟨m + 1, Nat.succ_lt_succ hmLt⟩ v ⟨0, Nat.zero_lt_succ k⟩ =
          v ⟨0, Nat.zero_lt_succ k⟩ := by
        unfold flipAt
        simp
      have hTail : tailVec (flipAt ⟨m + 1, Nat.succ_lt_succ hmLt⟩ v) =
          flipAt ⟨m, hmLt⟩ (tailVec v) := by
        funext i
        unfold tailVec flipAt
        by_cases hi : i = ⟨m, hmLt⟩
        · subst hi
          simp
        · have hNe : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) ≠
              ⟨m + 1, Nat.succ_lt_succ hmLt⟩ := by
            intro hEq
            apply hi
            apply Fin.ext
            dsimp only
            have hVal := congrArg Fin.val hEq
            dsimp only at hVal
            omega
          simp [hi, hNe]
      rw [hHead, hTail, xorAll_flipAt ⟨m, hmLt⟩ (tailVec v)]
      cases v ⟨0, Nat.zero_lt_succ k⟩ <;> cases xorAll (tailVec v) <;> rfl

private theorem matchesMask_flipAt : {k : Nat} → (mask : Fin k → Option Bool) →
    (j : Fin k) → mask j = none → (v : Fin k → Bool) →
    matchesMask mask (flipAt j v) = matchesMask mask v
  | 0, _, j, _, _ => Fin.elim0 j
  | k + 1, mask, j, hFree, v => by
    dsimp only [matchesMask]
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := by
        apply Fin.ext
        exact hj
      subst hj0
      have hTail : tailVec (flipAt ⟨0, Nat.zero_lt_succ k⟩ v) = tailVec v := by
        funext i
        unfold tailVec flipAt
        simp
      rw [hFree, hTail]
    | succ m =>
      have hmLt : m < k := by
        have := j.isLt
        omega
      have hjSucc : j = ⟨m + 1, Nat.succ_lt_succ hmLt⟩ := by
        apply Fin.ext
        exact hj
      subst hjSucc
      have hHead : flipAt ⟨m + 1, Nat.succ_lt_succ hmLt⟩ v ⟨0, Nat.zero_lt_succ k⟩ =
          v ⟨0, Nat.zero_lt_succ k⟩ := by
        unfold flipAt
        simp
      have hTail : tailVec (flipAt ⟨m + 1, Nat.succ_lt_succ hmLt⟩ v) =
          flipAt ⟨m, hmLt⟩ (tailVec v) := by
        funext i
        unfold tailVec flipAt
        by_cases hi : i = ⟨m, hmLt⟩
        · subst hi
          simp
        · have hNe : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) ≠
              ⟨m + 1, Nat.succ_lt_succ hmLt⟩ := by
            intro hEq
            apply hi
            apply Fin.ext
            dsimp only
            have hVal := congrArg Fin.val hEq
            dsimp only at hVal
            omega
          simp [hi, hNe]
      rw [hHead, hTail]
      rw [matchesMask_flipAt (fun i => mask ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        ⟨m, hmLt⟩ hFree (tailVec v)]

private theorem xorAll_eq_f2ParitySum : {k : Nat} → (v : Fin k → Bool) →
    xorAll v = decide (f2ParitySum v = 1)
  | 0, _ => rfl
  | k + 1, v => by
    have hIh := xorAll_eq_f2ParitySum (tailVec v)
    unfold f2ParitySum at hIh ⊢
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have hMapTail :
        (List.finRange k).map ((fun i => if v i then 1 else 0) ∘ Fin.succ) =
        (List.finRange k).map (fun i => if tailVec v i then 1 else 0) := by
      apply List.map_congr_left
      intro i _
      rfl
    rw [hMapTail]
    dsimp only [xorAll]
    rw [hIh]
    have hZeroFin : (0 : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := rfl
    rw [hZeroFin]
    generalize ((List.finRange k).map (fun i => if tailVec v i then 1 else 0)).sum = s
    cases h0 : v ⟨0, Nat.zero_lt_succ k⟩
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
      have hMod : (0 + s) % 2 = s % 2 := by omega
      rw [hMod]
    · simp only [Bool.true_xor, ↓reduceIte]
      by_cases hOdd : s % 2 = 1
      · have hEven : (1 + s) % 2 = 0 := by omega
        simp [hOdd, hEven]
      · have hOne : (1 + s) % 2 = 1 := by omega
        simp [hOdd, hOne]

private theorem length_filter_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem length_filter_false {α : Type} (l : List α) :
    (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem length_filter_bool_partition {α : Type} (l : List α)
    (p q : α → Bool) :
    (l.filter (fun x => p x && q x)).length +
    (l.filter (fun x => p x && !(q x))).length =
    (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem countMasked_total : (k : Nat) → (mask : Fin k → Option Bool) →
    ((allVecs k).filter (matchesMask mask)).length = 2 ^ freeCount mask
  | 0, _ => rfl
  | k + 1, mask => by
    let maskTail : Fin k → Option Bool := fun i => mask ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hIh := countMasked_total k maskTail
    dsimp only [allVecs, freeCount]
    rw [List.filter_append, List.length_append, length_filter_map, length_filter_map]
    cases h0 : mask ⟨0, Nat.zero_lt_succ k⟩ with
    | none =>
      have hF : (fun w : Fin k → Bool => matchesMask mask (consVec false w)) =
          matchesMask maskTail := by
        funext w
        dsimp only [matchesMask]
        rw [h0, tailVec_consVec]
        rfl
      have hT : (fun w : Fin k → Bool => matchesMask mask (consVec true w)) =
          matchesMask maskTail := by
        funext w
        dsimp only [matchesMask]
        rw [h0, tailVec_consVec]
        rfl
      rw [hF, hT, hIh]
      have hExp : 1 + freeCount maskTail = freeCount maskTail + 1 := Nat.add_comm _ _
      rw [hExp, Nat.pow_succ]
      omega
    | some b =>
      cases b with
      | false =>
        have hF : (fun w : Fin k → Bool => matchesMask mask (consVec false w)) =
            matchesMask maskTail := by
          funext w
          dsimp only [matchesMask]
          rw [h0, tailVec_consVec]
          rfl
        have hT : (fun w : Fin k → Bool => matchesMask mask (consVec true w)) =
            fun _ => false := by
          funext w
          dsimp only [matchesMask]
          rw [h0]
          rfl
        rw [hF, hT, hIh, length_filter_false, Nat.add_zero, Nat.zero_add]
      | true =>
        have hF : (fun w : Fin k → Bool => matchesMask mask (consVec false w)) =
            fun _ => false := by
          funext w
          dsimp only [matchesMask]
          rw [h0]
          rfl
        have hT : (fun w : Fin k → Bool => matchesMask mask (consVec true w)) =
            matchesMask maskTail := by
          funext w
          dsimp only [matchesMask]
          rw [h0, tailVec_consVec]
          rfl
        rw [hF, hT, hIh, length_filter_false, Nat.zero_add, Nat.zero_add]

private theorem countMaskedXor_sum (k : Nat) (mask : Fin k → Option Bool) :
    countMaskedXor k mask true + countMaskedXor k mask false = 2 ^ freeCount mask := by
  unfold countMaskedXor
  have hEqT : (fun v : Fin k → Bool => matchesMask mask v && decide (xorAll v = true)) =
      (fun v => matchesMask mask v && xorAll v) := by
    funext v
    cases xorAll v <;> rfl
  have hEqF : (fun v : Fin k → Bool => matchesMask mask v && decide (xorAll v = false)) =
      (fun v => matchesMask mask v && !(xorAll v)) := by
    funext v
    cases xorAll v <;> rfl
  rw [hEqT, hEqF, length_filter_bool_partition, countMasked_total]

private theorem freeCount_pos_of_free : {k : Nat} → (mask : Fin k → Option Bool) →
    (j : Fin k) → mask j = none → 1 ≤ freeCount mask
  | 0, _, j, _ => Fin.elim0 j
  | k + 1, mask, j, hFree => by
    dsimp only [freeCount]
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := by
        apply Fin.ext
        exact hj
      subst hj0
      rw [hFree]
      dsimp only
      omega
    | succ m =>
      have hmLt : m < k := by
        have := j.isLt
        omega
      have hjSucc : j = ⟨m + 1, Nat.succ_lt_succ hmLt⟩ := by
        apply Fin.ext
        exact hj
      subst hjSucc
      have hTailPos := freeCount_pos_of_free
        (fun i => mask ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨m, hmLt⟩ hFree
      omega

private theorem countMaskedXor_balanced : (k : Nat) → (mask : Fin k → Option Bool) →
    (j : Fin k) → mask j = none →
    countMaskedXor k mask true = countMaskedXor k mask false
  | 0, _, j, _ => Fin.elim0 j
  | k + 1, mask, j, hFree => by
    let maskTail : Fin k → Option Bool := fun i => mask ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    unfold countMaskedXor
    dsimp only [allVecs]
    rw [List.filter_append, List.length_append, length_filter_map, length_filter_map]
    rw [List.filter_append, List.length_append, length_filter_map, length_filter_map]
    cases h0 : mask ⟨0, Nat.zero_lt_succ k⟩ with
    | none =>
      have hFT : (fun w : Fin k → Bool =>
          matchesMask mask (consVec false w) && decide (xorAll (consVec false w) = true)) =
          (fun w => matchesMask maskTail w && decide (xorAll w = true)) := by
        funext w
        dsimp only [matchesMask, maskTail]
        rw [h0, tailVec_consVec, xorAll_consVec]
        simp
      have hTT : (fun w : Fin k → Bool =>
          matchesMask mask (consVec true w) && decide (xorAll (consVec true w) = true)) =
          (fun w => matchesMask maskTail w && decide (xorAll w = false)) := by
        funext w
        dsimp only [matchesMask, maskTail]
        rw [h0, tailVec_consVec, xorAll_consVec]
        cases xorAll w <;> rfl
      have hFF : (fun w : Fin k → Bool =>
          matchesMask mask (consVec false w) && decide (xorAll (consVec false w) = false)) =
          (fun w => matchesMask maskTail w && decide (xorAll w = false)) := by
        funext w
        dsimp only [matchesMask, maskTail]
        rw [h0, tailVec_consVec, xorAll_consVec]
        simp
      have hTF : (fun w : Fin k → Bool =>
          matchesMask mask (consVec true w) && decide (xorAll (consVec true w) = false)) =
          (fun w => matchesMask maskTail w && decide (xorAll w = true)) := by
        funext w
        dsimp only [matchesMask, maskTail]
        rw [h0, tailVec_consVec, xorAll_consVec]
        cases xorAll w <;> rfl
      rw [hFT, hTT, hFF, hTF, Nat.add_comm]
    | some b =>
      have hjPos : j.val ≠ 0 := by
        intro hZero
        have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := by
          apply Fin.ext
          exact hZero
        rw [hj0, h0] at hFree
        cases hFree
      have hmLt : j.val - 1 < k := by
        have := j.isLt
        omega
      have hTailFree : maskTail ⟨j.val - 1, hmLt⟩ = none := by
        have hIdx : (⟨(j.val - 1) + 1, Nat.succ_lt_succ hmLt⟩ : Fin (k + 1)) = j := by
          apply Fin.ext
          dsimp only
          omega
        change mask ⟨(j.val - 1) + 1, Nat.succ_lt_succ hmLt⟩ = none
        rw [hIdx]
        exact hFree
      have hIh := countMaskedXor_balanced k maskTail ⟨j.val - 1, hmLt⟩ hTailFree
      unfold countMaskedXor at hIh
      cases b with
      | false =>
        have hFT : (fun w : Fin k → Bool =>
            matchesMask mask (consVec false w) && decide (xorAll (consVec false w) = true)) =
            (fun w => matchesMask maskTail w && decide (xorAll w = true)) := by
          funext w
          dsimp only [matchesMask, maskTail]
          rw [h0, tailVec_consVec, xorAll_consVec]
          simp [consVec]
        have hTT : (fun w : Fin k → Bool =>
            matchesMask mask (consVec true w) && decide (xorAll (consVec true w) = true)) =
            fun _ => false := by
          funext w
          dsimp only [matchesMask]
          rw [h0]
          rfl
        have hFF : (fun w : Fin k → Bool =>
            matchesMask mask (consVec false w) && decide (xorAll (consVec false w) = false)) =
            (fun w => matchesMask maskTail w && decide (xorAll w = false)) := by
          funext w
          dsimp only [matchesMask, maskTail]
          rw [h0, tailVec_consVec, xorAll_consVec]
          simp [consVec]
        have hTF : (fun w : Fin k → Bool =>
            matchesMask mask (consVec true w) && decide (xorAll (consVec true w) = false)) =
            fun _ => false := by
          funext w
          dsimp only [matchesMask]
          rw [h0]
          rfl
        rw [hFT, hTT, hFF, hTF, length_filter_false, Nat.add_zero, Nat.add_zero]
        exact hIh
      | true =>
        have hFT : (fun w : Fin k → Bool =>
            matchesMask mask (consVec false w) && decide (xorAll (consVec false w) = true)) =
            fun _ => false := by
          funext w
          dsimp only [matchesMask]
          rw [h0]
          rfl
        have hTT : (fun w : Fin k → Bool =>
            matchesMask mask (consVec true w) && decide (xorAll (consVec true w) = true)) =
            (fun w => matchesMask maskTail w && decide (xorAll w = false)) := by
          funext w
          dsimp only [matchesMask, maskTail]
          rw [h0, tailVec_consVec, xorAll_consVec]
          cases xorAll w <;> rfl
        have hFF : (fun w : Fin k → Bool =>
            matchesMask mask (consVec false w) && decide (xorAll (consVec false w) = false)) =
            fun _ => false := by
          funext w
          dsimp only [matchesMask]
          rw [h0]
          rfl
        have hTF : (fun w : Fin k → Bool =>
            matchesMask mask (consVec true w) && decide (xorAll (consVec true w) = false)) =
            (fun w => matchesMask maskTail w && decide (xorAll w = true)) := by
          funext w
          dsimp only [matchesMask, maskTail]
          rw [h0, tailVec_consVec, xorAll_consVec]
          cases xorAll w <;> rfl
        rw [hFT, hTT, hFF, hTF, length_filter_false, Nat.zero_add, Nat.zero_add]
        exact hIh.symm

private theorem freeCount_none : (k : Nat) → freeCount (fun _ : Fin k => (none : Option Bool)) = k
  | 0 => rfl
  | k + 1 => by
    dsimp only [freeCount]
    rw [freeCount_none k]
    omega

/-- `k`-XOR Balanced Marginal Barrier Theorem:
1. For every `k`, every input `v : Fin k → Bool`, and every coordinate `j : Fin k`:
   - `flipAt j` is an involution (`flipAt j (flipAt j v) = v`),
   - flipping coordinate `j` bijectively flips `xorAll` (`xorAll (flipAt j v) = !(xorAll v)`),
   - `flipAt j` preserves any partial assignment leaving `j` free,
   - the linear `𝔽₂` sum `f2ParitySum v` identifies `xorAll v` identically.
2. Fixing ANY proper subset of `< k` coordinates (leaving at least one free coordinate `j`)
   yields exact 50/50 balanced outputs `count(true) = count(false) = 2^(freeCount mask - 1)`.
3. Over the full `2^k` input cube (`k ≥ 1`), `count(true) = count(false) = 2^(k - 1)`,
   with explicit `k = 3` witness `count(true) = count(false) = 4`. -/
theorem k_xor_balanced_marginal_barrier :
    (∀ (k : Nat) (j : Fin k) (v : Fin k → Bool),
      flipAt j (flipAt j v) = v ∧
      xorAll (flipAt j v) = !(xorAll v) ∧
      (∀ mask : Fin k → Option Bool, mask j = none →
        matchesMask mask (flipAt j v) = matchesMask mask v)) ∧
    (∀ (k : Nat) (v : Fin k → Bool),
      xorAll v = decide (f2ParitySum v = 1)) ∧
    (∀ (k : Nat) (mask : Fin k → Option Bool) (j : Fin k),
      mask j = none →
      countMaskedXor k mask true = 2 ^ (freeCount mask - 1) ∧
      countMaskedXor k mask false = 2 ^ (freeCount mask - 1)) ∧
    (∀ (k : Nat), 1 ≤ k →
      countMaskedXor k (fun _ => none) true = 2 ^ (k - 1) ∧
      countMaskedXor k (fun _ => none) false = 2 ^ (k - 1)) ∧
    (countMaskedXor 3 (fun _ => none) true = 4 ∧
      countMaskedXor 3 (fun _ => none) false = 4) := by
  have hMasked :
      ∀ (k : Nat) (mask : Fin k → Option Bool) (j : Fin k),
        mask j = none →
        countMaskedXor k mask true = 2 ^ (freeCount mask - 1) ∧
        countMaskedXor k mask false = 2 ^ (freeCount mask - 1) := by
    intro k mask j hFree
    have hBal := countMaskedXor_balanced k mask j hFree
    have hSum := countMaskedXor_sum k mask
    have hPos := freeCount_pos_of_free mask j hFree
    have hPow : 2 ^ freeCount mask = 2 * 2 ^ (freeCount mask - 1) := by
      cases hf : freeCount mask with
      | zero => omega
      | succ m =>
        simp [Nat.pow_succ, Nat.mul_comm]
    rw [hPow] at hSum
    exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_, hMasked, ?_, ?_⟩
  · intro k j v
    exact ⟨flipAt_invol j v, xorAll_flipAt j v, fun mask hFree => matchesMask_flipAt mask j hFree v⟩
  · intro k v
    exact xorAll_eq_f2ParitySum v
  · intro k hk
    have hRes := hMasked k (fun _ => none) ⟨0, hk⟩ rfl
    rw [freeCount_none k] at hRes
    exact hRes
  · exact ⟨by decide, by decide⟩

/-!
## 3. Yield-Weighted Dovetailed Overhead Bound and Pigeonhole Tightness
-/

private theorem list_sum_nat_le {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a (List.Mem.head rest)) (ih (fun y hy => hle y (List.Mem.tail a hy)))

private theorem list_sum_nat_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem exists_lt_of_list_sum_lt {α : Type} (l : List α) (f : α → Nat) (q : Nat)
    (hSum : (l.map f).sum < l.length * q) :
    ∃ x : α, x ∈ l ∧ f x < q := by
  induction l with
  | nil =>
    simp at hSum
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hSum
    by_cases ha : f a < q
    · exact ⟨a, List.Mem.head rest, ha⟩
    · have hRest : (rest.map f).sum < rest.length * q := by
        have hMul : (rest.length + 1) * q = rest.length * q + q := Nat.succ_mul _ _
        omega
      let ⟨x, hxMem, hxLt⟩ := ih hRest
      exact ⟨x, List.Mem.tail a hxMem, hxLt⟩

/-- Yield-Weighted Dovetailed Overhead Bound and Pigeonhole Tightness Theorem:
1. Across `M > 0` prior families with guaranteed per-epoch dovetailed floor `alloc e j* ≥ B_floor / M`
   (when `M ∣ B_floor`, `B_floor > 0`) and epoch budget `epochWork e ≤ B_epoch`, family `j*` attains
   any target work `T*` within `E` epochs obeying the exact cross-multiplied `M / α` overhead bound:
   `B_floor * totalSteps ≤ M * B_epoch * (T* + B_floor / M)`.
2. Constructive Pigeonhole Tightness Lemma: if `M ≥ 2`, `M ∣ B`, `∑_{j=0}^{M-1} b_j = B`, and
   `b_0 > B / M`, then constructively there exists `j > 0` with `b_j < B / M`. -/
theorem yield_weighted_dovetailed_overhead_bound :
    (∀ (M B_epoch B_floor T_star : Nat) (alloc : Nat → Fin M → Nat) (epochWork : Nat → Nat)
        (j_star : Fin M),
      0 < M → 0 < B_floor → M ∣ B_floor →
      (∀ e : Nat, B_floor / M ≤ alloc e j_star) →
      (∀ e : Nat, epochWork e ≤ B_epoch) →
      ∃ E : Nat,
        T_star ≤ ((List.range E).map (fun e => alloc e j_star)).sum ∧
        B_floor * ((List.range E).map epochWork).sum ≤ M * B_epoch * (T_star + B_floor / M)) ∧
    (∀ (M B : Nat) (b : Fin M → Nat) (hM : 2 ≤ M),
      M ∣ B →
      ((List.finRange M).map b).sum = B →
      B / M < b ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hM⟩ →
      ∃ j : Fin M, 0 < j.val ∧ b j < B / M) := by
  constructor
  · intro M B_epoch B_floor T_star alloc epochWork j_star hM hFloor hDiv hAlloc hEpoch
    let q := B_floor / M
    have hMulQ : M * q = B_floor := Nat.mul_div_cancel' hDiv
    have hqPos : 0 < q := by
      cases hq : q with
      | zero =>
        rw [hq, Nat.mul_zero] at hMulQ
        omega
      | succ _ =>
        exact Nat.zero_lt_succ _
    let E := (T_star + q - 1) / q
    refine ⟨E, ?_, ?_⟩
    · have hDivEq : q * E + (T_star + q - 1) % q = T_star + q - 1 :=
        Nat.div_add_mod (T_star + q - 1) q
      have hModLt : (T_star + q - 1) % q < q := Nat.mod_lt (T_star + q - 1) hqPos
      have hTargetLe : T_star ≤ E * q := by
        have hComm : q * E = E * q := Nat.mul_comm q E
        omega
      have hSumGe :
          E * q ≤ ((List.range E).map (fun e => alloc e j_star)).sum := by
        have hLe := list_sum_nat_le (List.range E) (fun _ => q) (fun e => alloc e j_star)
          (fun e _ => hAlloc e)
        rw [list_sum_nat_const, List.length_range] at hLe
        exact hLe
      exact Nat.le_trans hTargetLe hSumGe
    · have hWorkLe : ((List.range E).map epochWork).sum ≤ E * B_epoch := by
        have hLe := list_sum_nat_le (List.range E) epochWork (fun _ => B_epoch)
          (fun e _ => hEpoch e)
        rw [list_sum_nat_const, List.length_range] at hLe
        exact hLe
      have hStep1 : B_floor * ((List.range E).map epochWork).sum ≤ B_floor * (E * B_epoch) :=
        Nat.mul_le_mul_left B_floor hWorkLe
      have hDivEq : q * E + (T_star + q - 1) % q = T_star + q - 1 :=
        Nat.div_add_mod (T_star + q - 1) q
      have hQeLe : q * E ≤ T_star + q := by omega
      have hAssoc : B_floor * (E * B_epoch) = M * B_epoch * (q * E) := by
        rw [← hMulQ]
        have h1 : (M * q) * (E * B_epoch) = M * (q * (E * B_epoch)) := Nat.mul_assoc M q (E * B_epoch)
        have h2 : q * (E * B_epoch) = (q * E) * B_epoch := (Nat.mul_assoc q E B_epoch).symm
        have h3 : (q * E) * B_epoch = B_epoch * (q * E) := Nat.mul_comm (q * E) B_epoch
        have h4 : M * (B_epoch * (q * E)) = (M * B_epoch) * (q * E) := (Nat.mul_assoc M B_epoch (q * E)).symm
        rw [h1, h2, h3, h4]
      have hStep2 : M * B_epoch * (q * E) ≤ M * B_epoch * (T_star + q) :=
        Nat.mul_le_mul_left (M * B_epoch) hQeLe
      rw [hAssoc] at hStep1
      exact Nat.le_trans hStep1 hStep2
  · intro M B b hM hDiv hSum hZeroGt
    cases M with
    | zero => omega
    | succ m =>
      let q := B / (m + 1)
      have hMulQ : (m + 1) * q = B := Nat.mul_div_cancel' hDiv
      rw [List.finRange_succ, List.map_cons, List.sum_cons] at hSum
      let tailList : List (Fin (m + 1)) := (List.finRange m).map Fin.succ
      have hTailLen : tailList.length = m := by
        dsimp only [tailList]
        rw [List.length_map, List.length_finRange]
      have hZeroEq : (0 : Fin (m + 1)) = ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hM⟩ := rfl
      have hTailSumLt : (tailList.map b).sum < tailList.length * q := by
        rw [hTailLen]
        have hExpand : (m + 1) * q = m * q + q := Nat.succ_mul m q
        change (b 0 + (tailList.map b).sum) = B at hSum
        rw [hZeroEq] at hSum
        omega
      let ⟨j, hjMem, hjLt⟩ := exists_lt_of_list_sum_lt tailList b q hTailSumLt
      have hjPos : 0 < j.val := by
        dsimp only [tailList] at hjMem
        rcases List.mem_map.mp hjMem with ⟨i, _, hiEq⟩
        rw [← hiEq]
        exact Nat.zero_lt_succ i.val
      exact ⟨j, hjPos, hjLt⟩

/-!
## 4. Lazy Unpack Finite Convergence
-/

/-- Number of active micro-bits in a port mask `Y : Fin n → Bool`. -/
def maskCard {n : Nat} (Y : Fin n → Bool) : Nat :=
  ((List.finRange n).filter Y).length

/-- Number of remaining inactive micro-bits `n - maskCard Y`. -/
def inactiveBits {n : Nat} (Y : Fin n → Bool) : Nat :=
  n - maskCard Y

/-- Monotonic port widening inserting micro-bit `b` into active mask `Y`. -/
def insertPort {n : Nat} (b : Fin n) (Y : Fin n → Bool) (i : Fin n) : Bool :=
  if i = b then true else Y i

/-- Apply a finite sequence of port unpacks sequentially from initial mask `Y`. -/
def applyUnpacks {n : Nat} (Y : Fin n → Bool) : List (Fin n) → (Fin n → Bool)
  | [] => Y
  | b :: rest => applyUnpacks (insertPort b Y) rest

/-- Predicate asserting every step in `bs` unpacks a currently inactive micro-bit. -/
def IsGenuineUnpackSeq {n : Nat} : (Fin n → Bool) → List (Fin n) → Prop
  | _, [] => True
  | Y, b :: rest => Y b = false ∧ IsGenuineUnpackSeq (insertPort b Y) rest

/-- Number of hidden leak micro-bits in `L` that are still inactive in `Y`. -/
def leakRemaining {n : Nat} (L Y : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun i => L i && !(Y i))).length

private def finCount {n : Nat} (b : Fin n) : List (Fin n) → Nat
  | [] => 0
  | a :: rest => (if a.val = b.val then 1 else 0) + finCount b rest

private theorem finCount_zero_of_ne {n : Nat} (l : List (Fin n)) (b : Fin n)
    (hNot : ∀ x, x ∈ l → x.val ≠ b.val) :
    finCount b l = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [finCount]
    have hNe : a.val ≠ b.val := hNot a (List.Mem.head rest)
    simp only [hNe, ↓reduceIte, Nat.zero_add]
    exact ih (fun x hx => hNot x (List.Mem.tail a hx))

private theorem finCount_map_finSucc {n : Nat} (l : List (Fin n)) (i : Fin n) :
    finCount (Fin.succ i) (l.map Fin.succ) = finCount i l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, finCount, ih]
    cases Nat.decEq a.val i.val with
    | isTrue h =>
      have hSucc : (Fin.succ a).val = (Fin.succ i).val := congrArg Nat.succ h
      simp only [h, hSucc, ↓reduceIte]
    | isFalse h =>
      have hSucc : (Fin.succ a).val ≠ (Fin.succ i).val := fun hEq => h (Nat.succ.inj hEq)
      simp only [h, hSucc, ↓reduceIte]

private theorem finCount_finRange_eq_one : {n : Nat} → (b : Fin n) →
    finCount b (List.finRange n) = 1
  | 0, b => Fin.elim0 b
  | n + 1, b => by
    rw [List.finRange_succ]
    dsimp only [finCount]
    cases hb : b.val with
    | zero =>
      have hHead : (0 : Fin (n + 1)).val = 0 := rfl
      simp only [hHead, ↓reduceIte]
      have hTailZero : finCount b ((List.finRange n).map Fin.succ) = 0 := by
        apply finCount_zero_of_ne
        intro x hx hEq
        rcases List.mem_map.mp hx with ⟨i, _, hiEq⟩
        rw [← hiEq, hb] at hEq
        exact Nat.succ_ne_zero i.val hEq
      rw [hTailZero]
    | succ m =>
      have hmLt : m < n := by
        have h := b.isLt
        rw [hb] at h
        exact Nat.lt_of_succ_lt_succ h
      have hbSucc : b = Fin.succ ⟨m, hmLt⟩ := by
        apply Fin.ext
        exact hb
      have hHeadNe : (0 : Fin (n + 1)).val ≠ m + 1 :=
        fun hEq => Nat.succ_ne_zero m hEq.symm
      simp only [hHeadNe, ↓reduceIte, Nat.zero_add]
      rw [hbSucc, finCount_map_finSucc, finCount_finRange_eq_one ⟨m, hmLt⟩]

private theorem filter_insertPort_length {n : Nat} (l : List (Fin n)) (b : Fin n)
    (Y : Fin n → Bool) (hFalse : Y b = false) :
    (l.filter (insertPort b Y)).length = (l.filter Y).length + finCount b l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons]
    dsimp only [finCount]
    cases Nat.decEq a.val b.val with
    | isTrue hVal =>
      have hEq : a = b := Fin.ext hVal
      subst hEq
      have hHead : insertPort a Y a = true := by
        unfold insertPort
        simp only [↓reduceIte]
      rw [hHead, hFalse]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ih]
      rw [Nat.add_comm 1 (finCount a rest), Nat.add_assoc]
    | isFalse hVal =>
      have hNe : a ≠ b := fun hEq => hVal (congrArg Fin.val hEq)
      have hHead : insertPort b Y a = Y a := by
        unfold insertPort
        simp only [hNe, ↓reduceIte]
      rw [hHead]
      simp only [hVal, ↓reduceIte, Nat.zero_add]
      cases Y a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
      | true =>
        simp only [↓reduceIte, List.length_cons, ih]
        exact Nat.add_right_comm _ _ _

private theorem filter_leak_insertPort_length {n : Nat} (l : List (Fin n)) (b : Fin n)
    (L Y : Fin n → Bool) (hFalse : Y b = false) (hLeak : L b = true) :
    (l.filter (fun i => L i && !(insertPort b Y i))).length + finCount b l =
    (l.filter (fun i => L i && !(Y i))).length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons]
    dsimp only [finCount]
    cases Nat.decEq a.val b.val with
    | isTrue hVal =>
      have hEq : a = b := Fin.ext hVal
      subst hEq
      have hHead : insertPort a Y a = true := by
        unfold insertPort
        simp only [↓reduceIte]
      rw [hHead, hLeak, hFalse]
      simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [Nat.add_comm 1 (finCount a rest), ← Nat.add_assoc, ih]
    | isFalse hVal =>
      have hNe : a ≠ b := fun hEq => hVal (congrArg Fin.val hEq)
      have hHead : insertPort b Y a = Y a := by
        unfold insertPort
        simp only [hNe, ↓reduceIte]
      rw [hHead]
      simp only [hVal, ↓reduceIte, Nat.zero_add]
      cases L a with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
      | true =>
        cases Y a with
        | false =>
          simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.length_cons]
          rw [Nat.add_right_comm, ih]
        | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (hImp : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      cases q a <;> simp <;> omega
    | true =>
      have hq : q a = true := hImp a hp
      rw [hq]
      simp
      omega

private theorem maskCard_le_n {n : Nat} (Y : Fin n → Bool) : maskCard Y ≤ n := by
  unfold maskCard
  have hLe := List.length_filter_le Y (List.finRange n)
  rw [List.length_finRange] at hLe
  exact hLe

private theorem maskCard_insertPort {n : Nat} (b : Fin n) (Y : Fin n → Bool)
    (hFalse : Y b = false) :
    maskCard (insertPort b Y) = maskCard Y + 1 := by
  unfold maskCard
  rw [filter_insertPort_length (List.finRange n) b Y hFalse, finCount_finRange_eq_one b]

private theorem leakRemaining_insertPort {n : Nat} (b : Fin n) (L Y : Fin n → Bool)
    (hFalse : Y b = false) (hLeak : L b = true) :
    leakRemaining L (insertPort b Y) + 1 = leakRemaining L Y := by
  unfold leakRemaining
  have h := filter_leak_insertPort_length (List.finRange n) b L Y hFalse hLeak
  rw [finCount_finRange_eq_one b] at h
  exact h

private theorem leakRemaining_le_maskCard {n : Nat} (L Y : Fin n → Bool) :
    leakRemaining L Y ≤ maskCard L := by
  unfold leakRemaining maskCard
  apply filter_le_of_imp
  intro i hi
  cases hL : L i with
  | true => rfl
  | false =>
    rw [hL] at hi
    cases hi

private theorem applyUnpacks_card {n : Nat} :
    (Y : Fin n → Bool) → (bs : List (Fin n)) →
    IsGenuineUnpackSeq Y bs →
    maskCard (applyUnpacks Y bs) = maskCard Y + bs.length
  | _, [], _ => rfl
  | Y, b :: rest, ⟨hFalse, hRest⟩ => by
    dsimp only [applyUnpacks, List.length_cons]
    rw [applyUnpacks_card (insertPort b Y) rest hRest, maskCard_insertPort b Y hFalse]
    omega

private theorem applyUnpacks_leak {n : Nat} (L : Fin n → Bool) :
    (Y : Fin n → Bool) → (bs : List (Fin n)) →
    IsGenuineUnpackSeq Y bs →
    (∀ b, b ∈ bs → L b = true) →
    leakRemaining L (applyUnpacks Y bs) + bs.length = leakRemaining L Y
  | _, [], _, _ => rfl
  | Y, b :: rest, ⟨hFalse, hRest⟩, hAllLeak => by
    dsimp only [applyUnpacks, List.length_cons]
    have hLeakB : L b = true := hAllLeak b (List.Mem.head rest)
    have hRec := applyUnpacks_leak L (insertPort b Y) rest hRest
      (fun x hx => hAllLeak x (List.Mem.tail b hx))
    have hStep := leakRemaining_insertPort b L Y hFalse hLeakB
    omega

/-- Lazy Unpack Finite Convergence Theorem:
1. Every genuine unpack of an inactive micro-bit `b` (`Y b = false`) strictly increases `maskCard`
   by `1` (`maskCard (insertPort b Y) = maskCard Y + 1 ≤ n`) and strictly decreases `inactiveBits`.
2. Any genuine unpack sequence `bs` from `Y0` satisfies `maskCard (applyUnpacks Y0 bs) = maskCard Y0 + bs.length`
   and terminates in at most `inactiveBits Y0 = n - maskCard Y0` unpacks.
3. If only bits inside a hidden leak subset `L : Fin n → Bool` can ever trigger `λ = 0`
   contradictions, any genuine unpack sequence terminates in at most `leakRemaining L Y0 ≤ maskCard L`
   unpacks. -/
theorem lazy_unpack_finite_convergence {n : Nat} :
    (∀ (Y : Fin n → Bool) (b : Fin n),
      Y b = false →
      maskCard (insertPort b Y) = maskCard Y + 1 ∧
      maskCard (insertPort b Y) ≤ n ∧
      inactiveBits (insertPort b Y) < inactiveBits Y) ∧
    (∀ (Y0 : Fin n → Bool) (bs : List (Fin n)),
      IsGenuineUnpackSeq Y0 bs →
      maskCard (applyUnpacks Y0 bs) = maskCard Y0 + bs.length ∧
      bs.length ≤ inactiveBits Y0) ∧
    (∀ (L Y0 : Fin n → Bool) (bs : List (Fin n)),
      IsGenuineUnpackSeq Y0 bs →
      (∀ b, b ∈ bs → L b = true) →
      bs.length ≤ leakRemaining L Y0 ∧
      bs.length ≤ maskCard L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y b hFalse
    have hCard := maskCard_insertPort b Y hFalse
    have hLe := maskCard_le_n (insertPort b Y)
    refine ⟨hCard, hLe, ?_⟩
    unfold inactiveBits
    omega
  · intro Y0 bs hGen
    have hCard := applyUnpacks_card Y0 bs hGen
    have hLe := maskCard_le_n (applyUnpacks Y0 bs)
    refine ⟨hCard, ?_⟩
    unfold inactiveBits
    omega
  · intro L Y0 bs hGen hLeak
    have hEq := applyUnpacks_leak L Y0 bs hGen hLeak
    have hMax := leakRemaining_le_maskCard L Y0
    exact ⟨by omega, by omega⟩

/-!
## 5. Levin MDL Bi-Cost Anti-Frog-Boiling Equilibrium Cap
-/

/-- Exact discrete Bi-Cost Free Energy `F_B = dl + μ * b^d`. -/
def biCostFreeEnergy (dl μ b d : Nat) : Nat :=
  dl + μ * b ^ d

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem binomial_first_order_strict (b d : Nat) (hb : 1 ≤ b) (hd : 2 ≤ d) :
    b ^ d + d * b ^ (d - 1) < (b + 1) ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hkEq : k = 1 := by omega
      subst hkEq
      have hL : b ^ (1 + 1) + (1 + 1) * b ^ (1 + 1 - 1) = b * b + 2 * b := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have hR : (b + 1) ^ (1 + 1) = b * b + 2 * b + 1 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
      omega
    · have hkGe : 2 ≤ k := by omega
      have hIh := ih hkGe
      have hStep1 : (b ^ k + k * b ^ (k - 1)) * (b + 1) < (b + 1) ^ (k + 1) := by
        rw [Nat.pow_succ]
        exact Nat.mul_lt_mul_of_pos_right hIh (by omega)
      have hPowK : b ^ (k - 1) * b = b ^ k := by
        cases k with
        | zero => omega
        | succ m =>
          simp [Nat.pow_succ]
      have hExpand :
          (b ^ k + k * b ^ (k - 1)) * (b + 1) =
          b ^ (k + 1) + (k + 1) * b ^ k + k * b ^ (k - 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.mul_one]
        rw [Nat.mul_assoc, hPowK, Nat.pow_succ b k, Nat.succ_mul]
        omega
      rw [hExpand] at hStep1
      have hSubEq : k + 1 - 1 = k := by omega
      rw [hSubEq]
      omega

/-- Levin MDL Bi-Cost Anti-Frog-Boiling Theorem:
For branching factor `b ≥ 1` and planning depth `d ≥ 2`:
1. Strict superlinear marginal step growth:
   `d * b^(d - 1) ≤ (b + 1)^d - b^d` and `b^d + d * b^(d - 1) < (b + 1)^d`.
2. Monotonicity of the marginal step tax:
   `b1 ≤ b2 → d * b1^(d - 1) ≤ d * b2^(d - 1)`.
3. Hard equilibrium cap on Bi-Cost Free Energy `F_B`:
   - once `S < μ * d * b^(d - 1)`, adding ANY mediocre decoy skill saving at most `S` bits
     (`dl ≤ dl' + S`) strictly INCREASES Bi-Cost Free Energy (`F_B(b) < F_B(b + 1)`),
   - for every ceiling `S`, pressure `μ ≥ 1`, and depth `d ≥ 2`, every `b ≥ S + 1` exceeds the
     equilibrium threshold `S < μ * d * b^(d - 1)`.
4. Pure logarithmic MDL increment shrinkage (exact cross-multiplication):
   for every `b ≥ 1`, `(b + 2) * b < (b + 1) * (b + 1)` (i.e. `(b + 2)/(b + 1) < (b + 1)/b`). -/
theorem levin_mdl_bicost_anti_frog_boiling :
    (∀ b d : Nat, 1 ≤ b → 2 ≤ d →
      d * b ^ (d - 1) ≤ (b + 1) ^ d - b ^ d ∧
      b ^ d + d * b ^ (d - 1) < (b + 1) ^ d) ∧
    (∀ d b1 b2 : Nat, b1 ≤ b2 → d * b1 ^ (d - 1) ≤ d * b2 ^ (d - 1)) ∧
    (∀ (dl dl' S μ b d : Nat),
      1 ≤ b → 2 ≤ d → 1 ≤ μ →
      dl ≤ dl' + S →
      S < μ * d * b ^ (d - 1) →
      biCostFreeEnergy dl μ b d < biCostFreeEnergy dl' μ (b + 1) d) ∧
    (∀ (S μ d b : Nat),
      1 ≤ μ → 2 ≤ d → S + 1 ≤ b →
      S < μ * d * b ^ (d - 1)) ∧
    (∀ b : Nat, 1 ≤ b → (b + 2) * b < (b + 1) * (b + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b d hb hd
    have hStrict := binomial_first_order_strict b d hb hd
    exact ⟨by omega, hStrict⟩
  · intro d b1 b2 hLe
    exact Nat.mul_le_mul_left d (nat_pow_le_pow_left hLe (d - 1))
  · intro dl dl' S μ b d hb hd hMu hSave hThresh
    unfold biCostFreeEnergy
    have hStrict := binomial_first_order_strict b d hb hd
    have hMulLe : μ * (b ^ d + d * b ^ (d - 1)) ≤ μ * (b + 1) ^ d :=
      Nat.mul_le_mul_left μ (Nat.le_of_lt hStrict)
    rw [Nat.mul_add] at hMulLe
    have hAssoc : μ * d * b ^ (d - 1) = μ * (d * b ^ (d - 1)) := Nat.mul_assoc μ d (b ^ (d - 1))
    omega
  · intro S μ d b hMu hd hb
    have hOneLe : 1 ≤ d - 1 := by omega
    have hBPos : 1 ≤ b := by omega
    have hPowGe : b ≤ b ^ (d - 1) := by
      have hSplit : 1 + (d - 2) = d - 1 := by omega
      rw [← hSplit, Nat.pow_add, Nat.pow_one]
      have hRest : 1 ≤ b ^ (d - 2) := Nat.one_le_pow (d - 2) b hBPos
      have hMul := Nat.mul_le_mul_left b hRest
      simpa using hMul
    have hMuD : 2 ≤ μ * d := by
      have h1 : 1 * d ≤ μ * d := Nat.mul_le_mul_right d hMu
      omega
    have hProd : 2 * b ≤ (μ * d) * b ^ (d - 1) := Nat.mul_le_mul hMuD hPowGe
    omega
  · intro b _
    rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

end Link
