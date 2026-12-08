import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Minimax Probe Partition Elimination Bound and Active Binary-Splitting Separation
-/

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Maximum element of a list of natural numbers (0 on empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

/-- Constructive prefix sum of `f : Fin k → Nat` over indices `[0, m)`. -/
def sumFinAux {k : Nat} (f : Fin k → Nat) : (m : Nat) → m ≤ k → Nat
  | 0, _ => 0
  | m + 1, hm => sumFinAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩

/-- Total sum `∑_{i : Fin k} f i`. -/
def sumFin {k : Nat} (f : Fin k → Nat) : Nat :=
  sumFinAux f k (Nat.le_refl k)

/-- Constructive prefix maximum of `f : Fin k → Nat` over indices `[0, m)`. -/
def maxFinAux {k : Nat} (f : Fin k → Nat) : (m : Nat) → m ≤ k → Nat
  | 0, _ => 0
  | m + 1, hm => Nat.max (maxFinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩)

/-- Worst-case maximum `max_{i : Fin k} f i`. -/
def maxFin {k : Nat} (f : Fin k → Nat) : Nat :=
  maxFinAux f k (Nat.le_refl k)

/-- Observation bucket induced by probe `obs : α → Fin k` at outcome `i : Fin k`. -/
def obsBucket {α : Type} {k : Nat} (obs : α → Fin k) (H : List α) (i : Fin k) : List α :=
  H.filter (fun h => decide (obs h = i))

/-- Worst-case (minimax) surviving bucket size after running probe `obs : α → Fin k` on `H`. -/
def worstBucketSize {α : Type} {k : Nat} (obs : α → Fin k) (H : List α) : Nat :=
  maxFin (fun i : Fin k => (obsBucket obs H i).length)

/-- Iterated worst-case active binary halving `N ↦ ⌊N / 2⌋` for `t` rounds. -/
def halveIter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => halveIter t (n / 2)

/-- Iterated worst-case passive 1-by-1 hypothesis sweep `N ↦ N - 1` for `t` rounds. -/
def passiveSweepIter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => passiveSweepIter t (n - 1)

/-- Concrete `r`-th bit binary-splitting probe on `Fin 16`. -/
def bitProbe16 (r : Nat) (h : Fin 16) : Fin 2 :=
  if Nat.testBit h.val r then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Concrete passive 1-by-1 hypothesis test `h == target` on `Fin 16`. -/
def passiveEqProbe16 (target h : Fin 16) : Fin 2 :=
  if h = target then ⟨1, by decide⟩ else ⟨0, by decide⟩

private theorem listSum_le_length_mul_listMax (l : List Nat) :
    listSum l ≤ l.length * listMax l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [listSum, listMax, List.length]
    have hx : x ≤ Nat.max x (listMax xs) := Nat.le_max_left _ _
    have hMax : listMax xs ≤ Nat.max x (listMax xs) := Nat.le_max_right _ _
    have hTail : listSum xs ≤ xs.length * Nat.max x (listMax xs) :=
      Nat.le_trans ih (Nat.mul_le_mul_left xs.length hMax)
    have hAdd : x + listSum xs ≤ Nat.max x (listMax xs) + xs.length * Nat.max x (listMax xs) :=
      Nat.add_le_add hx hTail
    rw [Nat.succ_mul, Nat.add_comm (xs.length * Nat.max x (listMax xs))]
    exact hAdd

private theorem listMax_attained :
    ∀ (l : List Nat), 0 < l.length → ∃ i : Fin l.length, l[i] = listMax l := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro _
    cases xs with
    | nil =>
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      simp [listMax]
    | cons y ys =>
      rcases ih (Nat.succ_pos ys.length) with ⟨j, hj⟩
      rw [show listMax (x :: y :: ys) = Nat.max x (listMax (y :: ys)) from rfl]
      by_cases hCmp : x ≤ listMax (y :: ys)
      · refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
        have hEq : Nat.max x (listMax (y :: ys)) = listMax (y :: ys) := Nat.max_eq_right hCmp
        rw [hEq]
        exact hj
      · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
        have hLe : listMax (y :: ys) ≤ x := Nat.le_of_not_ge hCmp
        have hEq : Nat.max x (listMax (y :: ys)) = x := Nat.max_eq_left hLe
        rw [hEq]
        rfl

private theorem sumFinAux_add {k : Nat} (f g : Fin k → Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      sumFinAux (fun i => f i + g i) m hm = sumFinAux f m hm + sumFinAux g m hm := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hm)]
    omega

private theorem sumFinAux_zero {k : Nat} :
    ∀ (m : Nat) (hm : m ≤ k), sumFinAux (fun _ : Fin k => 0) m hm = 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [sumFinAux, ih (Nat.le_of_succ_le hm)]

private theorem sumFinAux_indicator {k : Nat} (j : Fin k) :
    ∀ (m : Nat) (hm : m ≤ k),
      sumFinAux (fun i : Fin k => if j = i then 1 else 0) m hm = if j.val < m then 1 else 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hm)]
    by_cases hLt : j.val < m
    · have hNe : j ≠ ⟨m, hm⟩ := by
        intro hEq
        have hv : j.val = m := congrArg Fin.val hEq
        omega
      have hLtSucc : j.val < m + 1 := Nat.lt_succ_of_lt hLt
      simp [hLt, hNe, hLtSucc]
    · by_cases hEqVal : j.val = m
      · have hEq : j = ⟨m, hm⟩ := Fin.ext hEqVal
        simp [hEq]
      · have hNe : j ≠ ⟨m, hm⟩ := by
          intro hEq
          exact hEqVal (congrArg Fin.val hEq)
        have hNotLtSucc : ¬ (j.val < m + 1) := by omega
        simp [hLt, hNe, hNotLtSucc]

private theorem sumFin_obsBucket_length {α : Type} {k : Nat} (obs : α → Fin k) (H : List α) :
    sumFin (fun i : Fin k => (obsBucket obs H i).length) = H.length := by
  induction H with
  | nil =>
    unfold sumFin
    exact sumFinAux_zero k (Nat.le_refl k)
  | cons h rest ih =>
    have hPoint :
        (fun i : Fin k => (obsBucket obs (h :: rest) i).length) =
        (fun i : Fin k => (if obs h = i then 1 else 0) + (obsBucket obs rest i).length) := by
      funext i
      unfold obsBucket
      by_cases hEq : obs h = i
      · simp [hEq, Nat.add_comm]
      · simp [hEq]
    unfold sumFin at ih ⊢
    rw [hPoint, sumFinAux_add, sumFinAux_indicator (obs h) k (Nat.le_refl k)]
    have hLt : (obs h).val < k := (obs h).isLt
    simp only [hLt, ite_true]
    rw [ih]
    simp [Nat.add_comm]

private theorem sumFinAux_le_mul_maxFinAux {k : Nat} (f : Fin k → Nat) :
    ∀ (m : Nat) (hm : m ≤ k), sumFinAux f m hm ≤ m * maxFinAux f m hm := by
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
    intro hm
    simp only [sumFinAux, maxFinAux]
    have hPrev := ih (Nat.le_of_succ_le hm)
    have hLeft : maxFinAux f m (Nat.le_of_succ_le hm) ≤
        Nat.max (maxFinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) := Nat.le_max_left _ _
    have hRight : f ⟨m, hm⟩ ≤
        Nat.max (maxFinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) := Nat.le_max_right _ _
    have hMul : m * maxFinAux f m (Nat.le_of_succ_le hm) ≤
        m * Nat.max (maxFinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) :=
      Nat.mul_le_mul_left m hLeft
    have hSum : sumFinAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩ ≤
        m * Nat.max (maxFinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) +
        Nat.max (maxFinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) :=
      Nat.add_le_add (Nat.le_trans hPrev hMul) hRight
    rw [Nat.succ_mul]
    exact hSum

private theorem le_maxFinAux {k : Nat} (f : Fin k → Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (i : Fin k), i.val < m → f i ≤ maxFinAux f m hm := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro hm i hi
    simp only [maxFinAux]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl hEq =>
      have hFin : (⟨m, hm⟩ : Fin k) = i := Fin.ext hEq.symm
      rw [hFin]
      exact Nat.le_max_right _ _
    | inr hLt =>
      exact Nat.le_trans (ih (Nat.le_of_succ_le hm) i hLt) (Nat.le_max_left _ _)

private theorem maxFinAux_le {k : Nat} (f : Fin k → Nat) {B : Nat} :
    ∀ (m : Nat) (hm : m ≤ k), (∀ i : Fin k, i.val < m → f i ≤ B) → maxFinAux f m hm ≤ B := by
  intro m
  induction m with
  | zero => intro _ _; exact Nat.zero_le B
  | succ m ih =>
    intro hm hB
    simp only [maxFinAux]
    exact Nat.max_le.mpr
      ⟨ih (Nat.le_of_succ_le hm) (fun i hi => hB i (Nat.lt_succ_of_lt hi)),
       hB ⟨m, hm⟩ (Nat.lt_succ_self m)⟩

private theorem maxFinAux_attained {k : Nat} (f : Fin k → Nat) :
    ∀ (m : Nat) (hm : m ≤ k), 0 < m → ∃ i : Fin k, i.val < m ∧ f i = maxFinAux f m hm := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro hm _
    cases m with
    | zero =>
      refine ⟨⟨0, hm⟩, Nat.zero_lt_one, ?_⟩
      simp [maxFinAux]
    | succ r =>
      rcases ih (Nat.le_of_succ_le hm) (Nat.succ_pos r) with ⟨i, hiLt, hiEq⟩
      rw [show maxFinAux f (r + 1 + 1) hm =
        Nat.max (maxFinAux f (r + 1) (Nat.le_of_succ_le hm)) (f ⟨r + 1, hm⟩) from rfl]
      by_cases hCmp : maxFinAux f (r + 1) (Nat.le_of_succ_le hm) ≤ f ⟨r + 1, hm⟩
      · refine ⟨⟨r + 1, hm⟩, Nat.lt_succ_self (r + 1), ?_⟩
        exact (Nat.max_eq_right hCmp).symm
      · refine ⟨i, Nat.lt_succ_of_lt hiLt, ?_⟩
        have hLe : f ⟨r + 1, hm⟩ ≤ maxFinAux f (r + 1) (Nat.le_of_succ_le hm) :=
          Nat.le_of_not_ge hCmp
        have hMax : Nat.max (maxFinAux f (r + 1) (Nat.le_of_succ_le hm)) (f ⟨r + 1, hm⟩) =
            maxFinAux f (r + 1) (Nat.le_of_succ_le hm) := Nat.max_eq_left hLe
        rw [hMax, hiEq]

private theorem filter_length_lt_of_false_mem {α : Type} (p : α → Bool) :
    ∀ (H : List α) (x : α), x ∈ H → p x = false → (H.filter p).length < H.length := by
  intro H
  induction H with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx hpx
    cases hx with
    | head =>
      simp only [List.filter, hpx, List.length]
      have hLe : (ys.filter p).length ≤ ys.length := List.length_filter_le p ys
      omega
    | tail _ hIn =>
      have hTail := ih x hIn hpx
      simp only [List.filter, List.length]
      cases p y with
      | false =>
        dsimp only
        omega
      | true =>
        simp only [List.length]
        omega

private theorem worstBucketSize_lt_of_distinguishing {α : Type} {k : Nat}
    (obs : α → Fin k) (H : List α)
    (hDist : ∃ h1 ∈ H, ∃ h2 ∈ H, obs h1 ≠ obs h2) :
    worstBucketSize obs H < H.length := by
  rcases hDist with ⟨h1, h1In, h2, h2In, hNe⟩
  have hPos : 0 < H.length := by
    cases H with
    | nil => cases h1In
    | cons _ _ => exact Nat.succ_pos _
  have hEvery : ∀ i : Fin k, (obsBucket obs H i).length ≤ H.length - 1 := by
    intro i
    unfold obsBucket
    by_cases h1Eq : obs h1 = i
    · have h2Ne : obs h2 ≠ i := fun h2Eq => hNe (h1Eq.trans h2Eq.symm)
      have hFalse : decide (obs h2 = i) = false := decide_eq_false h2Ne
      have hLt := filter_length_lt_of_false_mem (fun h => decide (obs h = i)) H h2 h2In hFalse
      omega
    · have hFalse : decide (obs h1 = i) = false := decide_eq_false h1Eq
      have hLt := filter_length_lt_of_false_mem (fun h => decide (obs h = i)) H h1 h1In hFalse
      omega
  have hBound : worstBucketSize obs H ≤ H.length - 1 := by
    unfold worstBucketSize maxFin
    apply maxFinAux_le
    intro i _
    exact hEvery i
  omega

private theorem halveIter_pow_two : ∀ (t : Nat), halveIter t (2 ^ t) = 1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [halveIter]
    have hDiv : 2 ^ (t + 1) / 2 = 2 ^ t := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ t) (by decide : 0 < 2)
    rw [hDiv]
    exact ih

private theorem passiveSweepIter_eq : ∀ (t n : Nat), passiveSweepIter t n = n - t := by
  intro t
  induction t with
  | zero => intro n; rfl
  | succ t ih =>
    intro n
    simp only [passiveSweepIter, ih]
    omega

private theorem lt_pow_two_pred : ∀ (t : Nat), 2 ≤ t → t < 2 ^ t - 1 := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro hGe
    cases Nat.eq_or_lt_of_le hGe with
    | inl hEq =>
      cases hEq
      decide
    | inr hGt =>
      have hPrev := ih (Nat.le_of_lt_succ hGt)
      rw [Nat.pow_succ]
      omega

/-- Minimax probe partition elimination theorem:
    (1) Pigeonhole lower bound on worst-case bucket size for any non-empty partition of `N`
        hypotheses into `k` buckets (both on abstract size lists and on `obs : α → Fin k`),
    (2) Strict shrinkage of the worst-case surviving active set whenever a distinguishing probe
        splits `H` (or caps all buckets at `m < N`),
    (3) Universal exponential separation between `log₂` active binary splitting (`t` probes on
        `2^t` hypotheses) and `1`-by-`1` passive sweep (`2^t - 1` probes), with concrete `N = 16`
        4-bit vs 15-step witness. -/
theorem minimax_probe_partition_elimination_bound :
    (∀ (sizes : List Nat), 0 < sizes.length →
      ∃ i : Fin sizes.length, listSum sizes ≤ sizes.length * sizes[i]) ∧
    (∀ {α : Type} {k : Nat} (obs : α → Fin k) (H : List α), 0 < k →
      sumFin (fun i : Fin k => (obsBucket obs H i).length) = H.length ∧
      ∃ i : Fin k, H.length ≤ k * (obsBucket obs H i).length) ∧
    (∀ {α : Type} {k : Nat} (obs : α → Fin k) (H : List α),
      (∃ h1 ∈ H, ∃ h2 ∈ H, obs h1 ≠ obs h2) →
      worstBucketSize obs H < H.length ∧
      ∀ i : Fin k, (obsBucket obs H i).length ≤ worstBucketSize obs H) ∧
    (∀ {α : Type} {k : Nat} (obs : α → Fin k) (H : List α) (m : Nat),
      2 ≤ k → (∀ i : Fin k, (obsBucket obs H i).length ≤ m) → m < H.length →
      worstBucketSize obs H ≤ m ∧ worstBucketSize obs H < H.length) ∧
    (∀ (t : Nat),
      halveIter t (2 ^ t) = 1 ∧
      passiveSweepIter t (2 ^ t) = 2 ^ t - t ∧
      passiveSweepIter (2 ^ t - 1) (2 ^ t) = 1 ∧
      (2 ≤ t → t < 2 ^ t - 1 ∧ halveIter t (2 ^ t) < passiveSweepIter t (2 ^ t))) ∧
    (let H16 := List.finRange 16
     let b1 := obsBucket (bitProbe16 0) H16 ⟨0, by decide⟩
     let b2 := obsBucket (bitProbe16 1) b1 ⟨0, by decide⟩
     let b3 := obsBucket (bitProbe16 2) b2 ⟨0, by decide⟩
     let b4 := obsBucket (bitProbe16 3) b3 ⟨0, by decide⟩
     worstBucketSize (bitProbe16 0) H16 = 8 ∧
     b1.length = 8 ∧ b2.length = 4 ∧ b3.length = 2 ∧ b4.length = 1 ∧
     worstBucketSize (passiveEqProbe16 ⟨0, by decide⟩) H16 = 15 ∧
     worstBucketSize (bitProbe16 0) H16 < worstBucketSize (passiveEqProbe16 ⟨0, by decide⟩) H16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sizes hPos
    rcases listMax_attained sizes hPos with ⟨i, hiEq⟩
    refine ⟨i, ?_⟩
    rw [hiEq]
    exact listSum_le_length_mul_listMax sizes
  · intro α k obs H hk
    refine ⟨sumFin_obsBucket_length obs H, ?_⟩
    rcases maxFinAux_attained (fun i : Fin k => (obsBucket obs H i).length) k (Nat.le_refl k) hk with
      ⟨i, _, hiEq⟩
    refine ⟨i, ?_⟩
    rw [← sumFin_obsBucket_length obs H]
    unfold sumFin
    rw [hiEq]
    exact sumFinAux_le_mul_maxFinAux (fun j : Fin k => (obsBucket obs H j).length) k (Nat.le_refl k)
  · intro α k obs H hDist
    refine ⟨worstBucketSize_lt_of_distinguishing obs H hDist, ?_⟩
    intro i
    exact le_maxFinAux (fun j : Fin k => (obsBucket obs H j).length) k (Nat.le_refl k) i i.isLt
  · intro α k obs H m _ hCap hmLt
    have hLe : worstBucketSize obs H ≤ m := by
      unfold worstBucketSize maxFin
      apply maxFinAux_le
      intro i _
      exact hCap i
    exact ⟨hLe, Nat.lt_of_le_of_lt hLe hmLt⟩
  · intro t
    refine ⟨halveIter_pow_two t, passiveSweepIter_eq t (2 ^ t), ?_, ?_⟩
    · rw [passiveSweepIter_eq]
      have hPowPos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    · intro hGe
      have hLt := lt_pow_two_pred t hGe
      refine ⟨hLt, ?_⟩
      rw [halveIter_pow_two t, passiveSweepIter_eq t (2 ^ t)]
      omega
  · decide

/-!
## 2. Ranked PSR Separation Margin and Bounded-Glitch Acceptance Safety
-/

/-- Hypothesis `h` is accepted with separation margin `M` over all rivals under ranked belief `beta`:
    every distinct rival `r ≠ h` has discrepancy rank at least `beta h + M`. -/
def AcceptedWithMargin {H : Type} (beta : H → Cost) (M : Nat) (h : H) : Prop :=
  ∀ r : H, r ≠ h → Cost.le (Cost.add (beta h) (Cost.finite M)) (beta r)

/-- Concrete `g = 1` single-glitch belief on two hypotheses (`true` = true hypothesis,
    `false` = rival): the true hypothesis incurs one sensor fault (`1 * f`) while the rival has rank `0`. -/
def glitchOneCounterexampleBeta (f : Nat) : Bool → Cost
  | true => Cost.finite (1 * f)
  | false => Cost.finite 0

/-- Ranked PSR glitch-safety theorem:
    With `sensorFaultRank = f > 0` and at most `g` cumulative glitches on the true hypothesis `h*`
    (`beta h* ≤ finite (g * f)`), any separation margin `M ≥ (g + 1) * f` guarantees that NO wrong
    rival `h ≠ h*` can be accepted (and under `[DecidableEq H]`, any accepted hypothesis MUST equal
    `h*`). Conversely, at margin `1 * f`, a single `g = 1` glitch causes false acceptance of a
    wrong rival. -/
theorem ranked_psr_separation_margin_glitch_safety :
    (∀ {H : Type} (beta : H → Cost) (f g M : Nat) (hStar : H),
      0 < f →
      Cost.le (beta hStar) (Cost.finite (g * f)) →
      (g + 1) * f ≤ M →
      ∀ h : H, h ≠ hStar → ¬ AcceptedWithMargin beta M h) ∧
    (∀ {H : Type} [DecidableEq H] (beta : H → Cost) (f g M : Nat) (hStar : H),
      0 < f →
      Cost.le (beta hStar) (Cost.finite (g * f)) →
      (g + 1) * f ≤ M →
      ∀ h : H, AcceptedWithMargin beta M h → h = hStar) ∧
    (∀ (f : Nat), 0 < f →
      Cost.le (glitchOneCounterexampleBeta f true) (Cost.finite (1 * f)) ∧
      AcceptedWithMargin (glitchOneCounterexampleBeta f) (1 * f) false ∧
      ¬ AcceptedWithMargin (glitchOneCounterexampleBeta f) ((1 + 1) * f) false) := by
  have hSafety :
      ∀ {H : Type} (beta : H → Cost) (f g M : Nat) (hStar : H),
        0 < f →
        Cost.le (beta hStar) (Cost.finite (g * f)) →
        (g + 1) * f ≤ M →
        ∀ h : H, h ≠ hStar → ¬ AcceptedWithMargin beta M h := by
    intro H beta f g M hStar hf hTrue hMargin h hNe hAcc
    have hBeats : Cost.le (Cost.add (beta h) (Cost.finite M)) (beta hStar) :=
      hAcc hStar (fun hEq => hNe hEq.symm)
    have hLe : Cost.le (Cost.add (beta h) (Cost.finite M)) (Cost.finite (g * f)) :=
      Cost.le_trans hBeats hTrue
    cases hBeta : beta h with
    | inf =>
      rw [hBeta] at hLe
      exact False.elim hLe
    | finite k =>
      rw [hBeta] at hLe
      change k + M ≤ g * f at hLe
      have hMul : (g + 1) * f = g * f + f := Nat.succ_mul g f
      omega
  refine ⟨hSafety, ?_, ?_⟩
  · intro H _ beta f g M hStar hf hTrue hMargin h hAcc
    by_cases hEq : h = hStar
    · exact hEq
    · exact False.elim (hSafety beta f g M hStar hf hTrue hMargin h hEq hAcc)
  · intro f hf
    refine ⟨Nat.le_refl (1 * f), ?_, ?_⟩
    · intro r hr
      cases r with
      | false => exact False.elim (hr rfl)
      | true =>
        change 0 + 1 * f ≤ 1 * f
        omega
    · intro hAcc
      have hStep := hAcc true (by decide)
      change 0 + (1 + 1) * f ≤ 1 * f at hStep
      omega

/-!
## 3. Exact Multi-Step Hamming Spohn Observation Discrepancy
-/

/-- Exact multi-step Hamming Spohn observation discrepancy `∑_k (if pred_k = obs_k then 0 else f)`. -/
def hammingDiscrepancy {O : Type} [DecidableEq O] (f : Nat) : List O → List O → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    (if x = y then 0 else f) + hammingDiscrepancy f xs ys

private theorem hammingDiscrepancy_append {O : Type} [DecidableEq O] (f : Nat) :
    ∀ (p1 o1 p2 o2 : List O), p1.length = o1.length →
      hammingDiscrepancy f (p1 ++ p2) (o1 ++ o2) =
        hammingDiscrepancy f p1 o1 + hammingDiscrepancy f p2 o2 := by
  intro p1
  induction p1 with
  | nil =>
    intro o1 p2 o2 hLen
    cases o1 with
    | nil =>
      simp [hammingDiscrepancy]
    | cons _ _ =>
      cases hLen
  | cons x xs ih =>
    intro o1 p2 o2 hLen
    cases o1 with
    | nil => cases hLen
    | cons y ys =>
      have hTailLen : xs.length = ys.length := Nat.succ.inj hLen
      simp only [List.cons_append, hammingDiscrepancy]
      rw [ih ys p2 o2 hTailLen, Nat.add_assoc]

private theorem hammingDiscrepancy_eq_zero_iff {O : Type} [DecidableEq O] (f : Nat) (hf : 0 < f) :
    ∀ (p o : List O), p.length = o.length → (hammingDiscrepancy f p o = 0 ↔ p = o) := by
  intro p
  induction p with
  | nil =>
    intro o hLen
    cases o with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => cases hLen
  | cons x xs ih =>
    intro o hLen
    cases o with
    | nil => cases hLen
    | cons y ys =>
      have hTailLen : xs.length = ys.length := Nat.succ.inj hLen
      simp only [hammingDiscrepancy]
      constructor
      · intro hZero
        have hHeadZero : (if x = y then 0 else f) = 0 := by omega
        have hTailZero : hammingDiscrepancy f xs ys = 0 := by omega
        have hxy : x = y := by
          by_cases hEq : x = y
          · exact hEq
          · simp only [hEq, ite_false] at hHeadZero
            omega
        have hTailEq : xs = ys := (ih ys hTailLen).mp hTailZero
        rw [hxy, hTailEq]
      · intro hEq
        cases hEq
        have hTailZero : hammingDiscrepancy f xs xs = 0 := (ih xs hTailLen).mpr rfl
        simp [hTailZero]

private theorem hammingDiscrepancy_symm {O : Type} [DecidableEq O] (f : Nat) :
    ∀ (p o : List O), hammingDiscrepancy f p o = hammingDiscrepancy f o p := by
  intro p
  induction p with
  | nil =>
    intro o
    cases o <;> rfl
  | cons x xs ih =>
    intro o
    cases o with
    | nil => rfl
    | cons y ys =>
      simp only [hammingDiscrepancy]
      rw [ih ys]
      by_cases hEq : x = y
      · subst hEq; simp
      · have hNe : y ≠ x := fun h => hEq h.symm
        simp [hEq, hNe]

/-- Exact multi-step Hamming Spohn observation discrepancy theorem:
    (1) additive across concatenated equal-length observation traces,
    (2) vanishes iff predicted and observed traces are identical (for `f > 0`),
    (3) symmetric,
    (4) strictly separates 0-bit, 1-bit (`f`), and 2-bit (`2 * f`) anomalies (`0 < f < 2 * f`). -/
theorem multi_step_hamming_spohn_exact :
    (∀ {O : Type} [DecidableEq O] (f : Nat) (p1 p2 o1 o2 : List O),
      p1.length = o1.length →
      hammingDiscrepancy f (p1 ++ p2) (o1 ++ o2) =
        hammingDiscrepancy f p1 o1 + hammingDiscrepancy f p2 o2) ∧
    (∀ {O : Type} [DecidableEq O] (f : Nat), 0 < f →
      ∀ (p o : List O), p.length = o.length →
        (hammingDiscrepancy f p o = 0 ↔ p = o)) ∧
    (∀ {O : Type} [DecidableEq O] (f : Nat) (p o : List O),
      hammingDiscrepancy f p o = hammingDiscrepancy f o p) ∧
    (∀ (f : Nat), 0 < f →
      f < 2 * f ∧
      hammingDiscrepancy f [false, false] [false, false] = 0 ∧
      hammingDiscrepancy f [false, false] [true, false] = f ∧
      hammingDiscrepancy f [false, false] [true, true] = 2 * f ∧
      0 < hammingDiscrepancy f [false, false] [true, false] ∧
      hammingDiscrepancy f [false, false] [true, false] <
        hammingDiscrepancy f [false, false] [true, true]) := by
  refine ⟨fun f p1 p2 o1 o2 hLen => hammingDiscrepancy_append f p1 o1 p2 o2 hLen,
    fun f hf p o hLen => hammingDiscrepancy_eq_zero_iff f hf p o hLen,
    fun f p o => hammingDiscrepancy_symm f p o, ?_⟩
  intro f hf
  have h0 : hammingDiscrepancy f [false, false] [false, false] = 0 := by
    simp [hammingDiscrepancy]
  have h1 : hammingDiscrepancy f [false, false] [true, false] = f := by
    simp [hammingDiscrepancy]
  have h2 : hammingDiscrepancy f [false, false] [true, true] = 2 * f := by
    simp [hammingDiscrepancy]
    omega
  refine ⟨by omega, h0, h1, h2, ?_, ?_⟩
  · rw [h1]; exact hf
  · rw [h1, h2]; omega

/-!
## 4. Algebraic Conservation Laws and 100% Sound Unreachability Certificates
-/

/-- Deterministic multi-step execution of an action path `γ : List A` from initial state `s : S`. -/
def execPath {S A : Type} (step : S → A → S) : List A → S → S
  | [], s => s
  | a :: rest, s => execPath step rest (step s a)

/-- Concrete 3-bit pair-flip discrete transition system: every action flips exactly two bits. -/
def pairFlipStep (s : Bool × Bool × Bool) (a : Fin 3) : Bool × Bool × Bool :=
  let (x, y, z) := s
  match a.val with
  | 0 => (!x, !y, z)
  | 1 => (x, !y, !z)
  | _ => (!x, y, !z)

/-- Mod-2 Hamming-weight parity invariant `(x + y + z) mod 2` on `Bool × Bool × Bool`. -/
def parityMod2 (s : Bool × Bool × Bool) : Nat :=
  let (x, y, z) := s
  ((if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0)) % 2

private theorem execPath_preserves_invariant {S A I : Type}
    (step : S → A → S) (φ : S → I) (hInv : ∀ s a, φ (step s a) = φ s) :
    ∀ (γ : List A) (s : S), φ (execPath step γ s) = φ s := by
  intro γ
  induction γ with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro s
    simp only [execPath]
    rw [ih (step s a), hInv s a]

private theorem pairFlipStep_preserves_parityMod2 :
    ∀ (s : Bool × Bool × Bool) (a : Fin 3), parityMod2 (pairFlipStep s a) = parityMod2 s := by
  intro ⟨x, y, z⟩ ⟨v, hv⟩
  match v, hv with
  | 0, _ => cases x <;> cases y <;> cases z <;> rfl
  | 1, _ => cases x <;> cases y <;> cases z <;> rfl
  | 2, _ => cases x <;> cases y <;> cases z <;> rfl

/-- Soundness of algebraic conservation unreachability proofs:
    (1) Any invariant `φ` conserved by every atomic transition `step` is conserved across arbitrary
        action paths `execPath step γ s`,
    (2) Consequently `φ s0 ≠ φ g` certifies unreachability of `g` from `s0` under ALL action paths,
    (3) Concrete mod-2 parity witness: `pairFlipStep` preserves `parityMod2`, reaches
        `(true, true, false)` in 1 step, and can NEVER reach `(true, false, false)` from
        `(false, false, false)`. -/
theorem algebraic_conservation_unreachability_sound :
    (∀ {S A I : Type} (step : S → A → S) (φ : S → I),
      (∀ s a, φ (step s a) = φ s) →
      ∀ (γ : List A) (s : S), φ (execPath step γ s) = φ s) ∧
    (∀ {S A I : Type} (step : S → A → S) (φ : S → I),
      (∀ s a, φ (step s a) = φ s) →
      ∀ (s0 g : S), φ s0 ≠ φ g → ∀ (γ : List A), execPath step γ s0 ≠ g) ∧
    ((∀ s a, parityMod2 (pairFlipStep s a) = parityMod2 s) ∧
     parityMod2 (false, false, false) = 0 ∧
     parityMod2 (true, false, false) = 1 ∧
     execPath pairFlipStep [⟨0, by decide⟩] (false, false, false) = (true, true, false) ∧
     ∀ γ : List (Fin 3), execPath pairFlipStep γ (false, false, false) ≠ (true, false, false)) := by
  have hUnreach :
      ∀ {S A I : Type} (step : S → A → S) (φ : S → I),
        (∀ s a, φ (step s a) = φ s) →
        ∀ (s0 g : S), φ s0 ≠ φ g → ∀ (γ : List A), execPath step γ s0 ≠ g := by
    intro S A I step φ hInv s0 g hNe γ hEq
    have hPres := execPath_preserves_invariant step φ hInv γ s0
    rw [hEq] at hPres
    exact hNe hPres.symm
  refine ⟨fun step φ hInv => execPath_preserves_invariant step φ hInv, hUnreach, ?_⟩
  refine ⟨pairFlipStep_preserves_parityMod2, rfl, rfl, rfl, ?_⟩
  exact hUnreach pairFlipStep parityMod2 pairFlipStep_preserves_parityMod2
    (false, false, false) (true, false, false) (by decide)

end Link
