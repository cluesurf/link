import Link.UntrustedProposerFirewall

/-!
# Link.ExactRationalStochasticAndCostlyVerifier: Exact Rational Noise Amplification, Costly & Imperfect Verifier Refinement, and Safe Reversible-Basin Exploration

This module proves four constructive discrete guarantees with zero floats, zero random
numbers, and zero classical choice:

1. *Exact Rational (`Q >= 0`) i.i.d. Majority Reliability Amplification & Sharp 50% Phase Transition*:
   Represents exact non-negative rational probabilities as `ExactRat` pairs `(num, den)` with
   `0 < den` and exact cross-multiplied order (`ratLe`, `ratLt`, `ratEq`). For the 3-way i.i.d.
   majority failure probability `p_3 = 3 p^2 (1 - p) + p^3 = e^2 (3D - 2e) / D^3` with
   `p = e / D`, establishes the complete exact trichotomy for all `0 < D` and `e <= D`:
   - Sub-50% amplification (`0 < e ∧ 2 * e < D`): `ratLt (maj3ErrorRat e D hD he) ⟨e, D, hD⟩`,
   - Exact 50% fixed point (`2 * e = D`): `ratEq (maj3ErrorRat e D hD he) ⟨e, D, hD⟩`,
   - Super-50% anti-amplification converse (`D < 2 * e ∧ e < D`):
     `ratLt ⟨e, D, hD⟩ (maj3ErrorRat e D hD he)`.
   Also establishes exact finite discrete distribution normalization (`distExpectation d (fun _ => 1) = 1`)
   and exact rational expectation monotonicity (`(∀ i, f i ≤ g i) → ratLe (E[f]) (E[g])`).

2. *Costly Verifier Accounting & Cheap Pre-Filter Break-Even*:
   Explicitly charges per-candidate verification cost `verifyCost` alongside cheap screening
   cost `filterCost`. Proves the exact necessary-and-sufficient break-even condition for
   `K ≤ M`: `filteredVerifyBudget M K filterCost verifyCost < rawVerifyBudget M verifyCost ↔
   M * filterCost < (M - K) * verifyCost`, together with a concrete strict-savings witness and
   the waste converse when `K = M` and `0 < filterCost`.

3. *Imperfect Proxy Verifier Monotone Refinement & Finite Convergence*:
   Over any finite state space `Fin n`, proves that excluding a confirmed false positive `fp`
   (`G_proxy fp = true ∧ G_true fp = false`) via `refineProxyVerifier G_proxy fp` preserves
   zero recall loss (`∀ s, G_true s = true → refineProxyVerifier G_proxy fp s = true`),
   strictly decrements `falsePositiveCount` by exactly `1`, and yields exact identity
   `∀ s, G_proxy s = G_true s` once `falsePositiveCount = 0`.

4. *Safe Reversible-Basin Online Exploration in Unknown Irreversible Worlds*:
   Defines `SafeReversibleBasin` certifying that every state inside `inBasin` is viable and
   has a verified viable return path back to `home`. Proves that any exploratory action
   sequence remaining inside `inBasin` preserves `V = true` at every prefix and preserves
   guaranteed viable returnability to `home`. Instantiates a 4-state unknown irreversible
   cliff-and-vault world (`home`, `probeStation`, `cliffTrap`, `vaultGoal`) where safe probing
   inside `{home, probeStation}` identifies the hidden lock before committing irreversibly to
   `vaultGoal` with 100% viability, while an unguarded probe into `cliffTrap` traps the agent
   permanently and no finite open-loop plan can safely solve both hidden lock configurations.

Scope:
- Exact integer cross-multiplied rational arithmetic (`ExactRat`), 3-way i.i.d. majority error
  polynomial `maj3ErrorRat` trichotomy, and finite discrete distribution expectation
  normalization and monotonicity over `Fin n`.
- Explicit additive screening and verification query budgets (`rawVerifyBudget`,
  `filteredVerifyBudget`) and exact break-even equivalence.
- Monotone counterexample-driven refinement of over-approximating boolean proxy verifiers
  over finite state spaces `Fin n`.
- Prefix-viable exploration inside a certified `SafeReversibleBasin` and a concrete 4-state
  unknown-lock cliff-and-vault world with open-loop impossibility and irreversible trap proof.

Does not prove:
- Continuous probability spaces, measure-theoretic sigma-algebras, or asymptotic Chernoff /
  Hoeffding tail bounds for arbitrary odd `k`-way majority voting in Lean (higher odd `k`
  binomial sums are computed exactly in `bigint` in the companion TypeScript module).
- Non-i.i.d. or correlated failure channels across redundant votes (correlation can break
  independent majority amplification).
- Under-approximating (false-negative) proxy verifier repair (Part 3 assumes an
  over-approximating proxy verifier `∀ s, G_true s = true → G_proxy s = true`).
- Autonomous discovery of an initial `SafeReversibleBasin` without prior local safety
  certification (Part 4 assumes the local basin certificate or reversible boundary is certified
  before stepping outside `home`).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Exact Non-Negative Rationals, 3-Way Majority Trichotomy, and Finite Expectations
-/

/-- Exact non-negative rational number `num / den` with strictly positive denominator `0 < den`. -/
structure ExactRat where
  num : Nat
  den : Nat
  denPos : 0 < den

/-- Exact cross-multiplied non-strict rational order `a ≤ b`. -/
def ratLe (a b : ExactRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact cross-multiplied strict rational order `a < b`. -/
def ratLt (a b : ExactRat) : Prop :=
  a.num * b.den < b.num * a.den

/-- Exact cross-multiplied rational equality `a = b`. -/
def ratEq (a b : ExactRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Exact 3-way i.i.d. majority failure probability `3 p^2 (1 - p) + p^3` for `p = e / D`,
    represented without floats as `(e * e * (3 * D - 2 * e)) / (D * D * D)`. -/
def maj3ErrorRat (e D : Nat) (hD : 0 < D) (_he : e ≤ D) : ExactRat where
  num := e * e * (3 * D - 2 * e)
  den := D * D * D
  denPos := Nat.mul_pos (Nat.mul_pos hD hD) hD

private theorem maj3_sub_half_identity (e D : Nat) (h2e : 2 * e ≤ D) :
    e * (3 * D - 2 * e) + (D - e) * (D - 2 * e) = D * D := by
  have h1 : e * (3 * D - 2 * e) = e * (3 * D) - e * (2 * e) :=
    Nat.mul_sub_left_distrib e (3 * D) (2 * e)
  have h2 : (D - e) * (D - 2 * e) = D * (D - 2 * e) - e * (D - 2 * e) :=
    Nat.mul_sub_right_distrib D e (D - 2 * e)
  have h3 : D * (D - 2 * e) = D * D - D * (2 * e) :=
    Nat.mul_sub_left_distrib D D (2 * e)
  have h4 : e * (D - 2 * e) = e * D - e * (2 * e) :=
    Nat.mul_sub_left_distrib e D (2 * e)
  have hED : e * (2 * e) ≤ e * D := Nat.mul_le_mul_left e h2e
  have hE3D : e * (2 * e) ≤ e * (3 * D) := Nat.mul_le_mul_left e (by omega)
  have hD2E : D * (2 * e) ≤ D * D := Nat.mul_le_mul_left D h2e
  have hE2 : e * D ≤ D * (D - 2 * e) + e * (2 * e) := by
    rw [h3]
    have hMulComm1 : D * (2 * e) = 2 * (e * D) := by
      rw [Nat.mul_comm D (2 * e), Nat.mul_assoc]
    have hMulComm2 : e * (3 * D) = 3 * (e * D) := by
      rw [Nat.mul_left_comm]
    have h3Le : 3 * (e * D) ≤ D * D + e * (2 * e) := by
      have hMul : 2 * e * D ≤ D * D := Nat.mul_le_mul_right D h2e
      have hSq : 2 * (e * e) ≤ e * D := by
        have hTmp := Nat.mul_le_mul_left e h2e
        rw [Nat.mul_left_comm] at hTmp
        exact hTmp
      have h2eD : 2 * e * D = 2 * (e * D) := Nat.mul_assoc 2 e D
      have h2ee : e * (2 * e) = 2 * (e * e) := Nat.mul_left_comm e 2 e
      have hStep : e * D ≤ D * D - 2 * (e * D) + 2 * (e * e) := by
        have hSub : e * D - 2 * (e * e) ≤ D * D - 2 * (e * D) := by
          have hDiff : 2 * e ≤ D := h2e
          have hProd : (D - 2 * e) * e ≤ (D - 2 * e) * D := Nat.mul_le_mul_left (D - 2 * e) (by omega)
          rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at hProd
          have hA : 2 * e * e = 2 * (e * e) := Nat.mul_assoc 2 e e
          have hB : D * e = e * D := Nat.mul_comm D e
          rw [hA, hB, h2eD] at hProd
          exact hProd
        omega
      omega
    omega
  rw [h1, h2, h3, h4]
  have hComm3 : e * (3 * D) = 3 * (e * D) := Nat.mul_left_comm e 3 D
  have hComm2 : D * (2 * e) = 2 * (e * D) := by
    rw [Nat.mul_comm D (2 * e), Nat.mul_assoc]
  rw [hComm3, hComm2]
  have hED_le : e * D - e * (2 * e) ≤ D * D - 2 * (e * D) := by
    have hProd : (D - 2 * e) * e ≤ (D - 2 * e) * D := Nat.mul_le_mul_left (D - 2 * e) (by omega)
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at hProd
    have hA : 2 * e * e = e * (2 * e) := by
      rw [Nat.mul_comm (2 * e) e]
    have hB : D * e = e * D := Nat.mul_comm D e
    have hC : 2 * e * D = 2 * (e * D) := Nat.mul_assoc 2 e D
    rw [hA, hB, hC] at hProd
    exact hProd
  have h2eD_le : 2 * (e * D) ≤ D * D := by
    rw [← hComm2]
    exact hD2E
  omega

private theorem maj3_super_half_identity (e D : Nat) (hGt : D ≤ 2 * e) (he : e ≤ D) :
    D * D + (D - e) * (2 * e - D) = e * (3 * D - 2 * e) := by
  have h1 : e * (3 * D - 2 * e) = e * (3 * D) - e * (2 * e) :=
    Nat.mul_sub_left_distrib e (3 * D) (2 * e)
  have h2 : (D - e) * (2 * e - D) = D * (2 * e - D) - e * (2 * e - D) :=
    Nat.mul_sub_right_distrib D e (2 * e - D)
  have h3 : D * (2 * e - D) = D * (2 * e) - D * D :=
    Nat.mul_sub_left_distrib D (2 * e) D
  have h4 : e * (2 * e - D) = e * (2 * e) - e * D :=
    Nat.mul_sub_left_distrib e (2 * e) D
  have hDD_le : D * D ≤ D * (2 * e) := Nat.mul_le_mul_left D hGt
  have hED_le : e * D ≤ e * (2 * e) := Nat.mul_le_mul_left e hGt
  have hE_le_D : e * (2 * e - D) ≤ D * (2 * e - D) := Nat.mul_le_mul_right (2 * e - D) he
  have hComm3 : e * (3 * D) = 3 * (e * D) := Nat.mul_left_comm e 3 D
  have hComm2 : D * (2 * e) = 2 * (e * D) := by
    rw [Nat.mul_comm D (2 * e), Nat.mul_assoc]
  rw [h1, h2, h3, h4]
  rw [h3, h4] at hE_le_D
  rw [hComm3, hComm2]
  rw [hComm2] at hDD_le hE_le_D
  have h2e_le_3D : e * (2 * e) ≤ 3 * (e * D) := by
    rw [← hComm3]
    exact Nat.mul_le_mul_left e (by omega)
  omega

private theorem maj3_sub_half_amplifies (e D : Nat) (hD : 0 < D) (hePos : 0 < e) (h2e : 2 * e < D) :
    ratLt (maj3ErrorRat e D hD (by omega)) ⟨e, D, hD⟩ := by
  unfold ratLt maj3ErrorRat
  dsimp only
  have hId := maj3_sub_half_identity e D (Nat.le_of_lt h2e)
  have hProdPos : 0 < (D - e) * (D - 2 * e) := Nat.mul_pos (by omega) (by omega)
  have hCore : e * (3 * D - 2 * e) < D * D := by omega
  have hScale : 0 < e * D := Nat.mul_pos hePos hD
  have hMul := Nat.mul_lt_mul_of_pos_left hCore hScale
  have hL : e * D * (e * (3 * D - 2 * e)) = e * e * (3 * D - 2 * e) * D := by
    calc
      e * D * (e * (3 * D - 2 * e))
        = e * (D * (e * (3 * D - 2 * e))) := Nat.mul_assoc e D _
      _ = e * (e * (3 * D - 2 * e) * D) := by rw [Nat.mul_comm D (e * (3 * D - 2 * e))]
      _ = e * (e * (3 * D - 2 * e)) * D := by rw [← Nat.mul_assoc e (e * (3 * D - 2 * e)) D]
      _ = e * e * (3 * D - 2 * e) * D := by rw [← Nat.mul_assoc e e (3 * D - 2 * e)]
  have hR : e * D * (D * D) = e * (D * D * D) := by
    calc
      e * D * (D * D) = e * (D * (D * D)) := Nat.mul_assoc e D (D * D)
      _ = e * (D * D * D) := by rw [← Nat.mul_assoc D D D]
  rw [hL, hR] at hMul
  exact hMul

private theorem maj3_half_fixed_point (e D : Nat) (hD : 0 < D) (hHalf : 2 * e = D) :
    ratEq (maj3ErrorRat e D hD (by omega)) ⟨e, D, hD⟩ := by
  unfold ratEq maj3ErrorRat
  dsimp only
  have hId := maj3_sub_half_identity e D (by omega)
  have hZero : D - 2 * e = 0 := by omega
  rw [hZero, Nat.mul_zero, Nat.add_zero] at hId
  calc
    e * e * (3 * D - 2 * e) * D
      = e * D * (e * (3 * D - 2 * e)) := by
          calc
            e * e * (3 * D - 2 * e) * D
              = e * (e * (3 * D - 2 * e)) * D := by rw [Nat.mul_assoc e e (3 * D - 2 * e)]
            _ = e * (e * (3 * D - 2 * e) * D) := Nat.mul_assoc e (e * (3 * D - 2 * e)) D
            _ = e * (D * (e * (3 * D - 2 * e))) := by rw [Nat.mul_comm (e * (3 * D - 2 * e)) D]
            _ = e * D * (e * (3 * D - 2 * e)) := (Nat.mul_assoc e D _).symm
    _ = e * D * (D * D) := by rw [hId]
    _ = e * (D * (D * D)) := Nat.mul_assoc e D (D * D)
    _ = e * (D * D * D) := by rw [← Nat.mul_assoc D D D]

private theorem maj3_super_half_anti_amplifies (e D : Nat) (hD : 0 < D) (hGt : D < 2 * e) (heLt : e < D) :
    ratLt ⟨e, D, hD⟩ (maj3ErrorRat e D hD (Nat.le_of_lt heLt)) := by
  unfold ratLt maj3ErrorRat
  dsimp only
  have hId := maj3_super_half_identity e D (Nat.le_of_lt hGt) (Nat.le_of_lt heLt)
  have hProdPos : 0 < (D - e) * (2 * e - D) := Nat.mul_pos (by omega) (by omega)
  have hCore : D * D < e * (3 * D - 2 * e) := by omega
  have hePos : 0 < e := by omega
  have hScale : 0 < e * D := Nat.mul_pos hePos hD
  have hMul := Nat.mul_lt_mul_of_pos_left hCore hScale
  have hL : e * D * (D * D) = e * (D * D * D) := by
    calc
      e * D * (D * D) = e * (D * (D * D)) := Nat.mul_assoc e D (D * D)
      _ = e * (D * D * D) := by rw [← Nat.mul_assoc D D D]
  have hR : e * D * (e * (3 * D - 2 * e)) = e * e * (3 * D - 2 * e) * D := by
    calc
      e * D * (e * (3 * D - 2 * e))
        = e * (D * (e * (3 * D - 2 * e))) := Nat.mul_assoc e D _
      _ = e * (e * (3 * D - 2 * e) * D) := by rw [Nat.mul_comm D (e * (3 * D - 2 * e))]
      _ = e * (e * (3 * D - 2 * e)) * D := by rw [← Nat.mul_assoc e (e * (3 * D - 2 * e)) D]
      _ = e * e * (3 * D - 2 * e) * D := by rw [← Nat.mul_assoc e e (3 * D - 2 * e)]
  rw [hL, hR] at hMul
  exact hMul

/-- Exact finite discrete probability distribution over `Fin n` with integer weights
    summing to `total > 0` (zero floats). -/
structure FiniteDist (n : Nat) where
  weights : Fin n → Nat
  total : Nat
  totalPos : 0 < total
  normalized : ((List.finRange n).map weights).sum = total

/-- Exact rational expectation `E_d[f] = (∑_i w_i * f_i) / total` (zero floats). -/
def distExpectation {n : Nat} (d : FiniteDist n) (f : Fin n → Nat) : ExactRat where
  num := ((List.finRange n).map (fun i => d.weights i * f i)).sum
  den := d.total
  denPos := d.totalPos

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (hLe : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hLe x) ih

private theorem list_sum_map_mul_const {α : Type} (l : List α) (w : α → Nat) (c : Nat) :
    (l.map (fun x => w x * c)).sum = (l.map w).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem distExpectation_one_eq_one {n : Nat} (d : FiniteDist n) :
    ratEq (distExpectation d (fun _ => 1)) ⟨1, 1, Nat.zero_lt_one⟩ := by
  unfold ratEq distExpectation
  dsimp only
  have hMap : (List.finRange n).map (fun i => d.weights i * 1) = (List.finRange n).map d.weights := by
    congr 1
    funext i
    exact Nat.mul_one (d.weights i)
  rw [hMap, d.normalized, Nat.mul_one, Nat.one_mul]

private theorem distExpectation_monotone {n : Nat} (d : FiniteDist n) (f g : Fin n → Nat)
    (hLe : ∀ i : Fin n, f i ≤ g i) :
    ratLe (distExpectation d f) (distExpectation d g) := by
  unfold ratLe distExpectation
  dsimp only
  have hSum :
      ((List.finRange n).map (fun i => d.weights i * f i)).sum ≤
        ((List.finRange n).map (fun i => d.weights i * g i)).sum :=
    list_sum_map_le (List.finRange n) (fun i => d.weights i * f i) (fun i => d.weights i * g i)
      (fun i => Nat.mul_le_mul_left (d.weights i) (hLe i))
  exact Nat.mul_le_mul_right d.total hSum

private theorem distExpectation_const {n : Nat} (d : FiniteDist n) (c : Nat) :
    ratEq (distExpectation d (fun _ => c)) ⟨c, 1, Nat.zero_lt_one⟩ := by
  unfold ratEq distExpectation
  dsimp only
  rw [list_sum_map_mul_const, d.normalized, Nat.mul_one, Nat.mul_comm]

/-!
## 2. Costly Verifier Accounting & Cheap Pre-Filter Break-Even
-/

/-- Total verification budget when verifying all `M` candidates directly at cost `verifyCost`. -/
def rawVerifyBudget (M verifyCost : Nat) : Nat :=
  M * verifyCost

/-- Total verification budget when screening all `M` candidates at `filterCost` and running
    the full verifier only on the `K` surviving candidates at `verifyCost`. -/
def filteredVerifyBudget (M K filterCost verifyCost : Nat) : Nat :=
  M * filterCost + K * verifyCost

private theorem prefilter_breakeven_iff (M K filterCost verifyCost : Nat) (hKM : K ≤ M) :
    filteredVerifyBudget M K filterCost verifyCost < rawVerifyBudget M verifyCost ↔
      M * filterCost < (M - K) * verifyCost := by
  unfold filteredVerifyBudget rawVerifyBudget
  have hSub : (M - K) * verifyCost = M * verifyCost - K * verifyCost :=
    Nat.mul_sub_right_distrib M K verifyCost
  have hKLe : K * verifyCost ≤ M * verifyCost := Nat.mul_le_mul_right verifyCost hKM
  rw [hSub]
  constructor
  · intro h
    omega
  · intro h
    omega

private theorem prefilter_wastes_when_all_pass (M filterCost verifyCost : Nat)
    (hM : 0 < M) (hF : 0 < filterCost) :
    rawVerifyBudget M verifyCost < filteredVerifyBudget M M filterCost verifyCost := by
  unfold rawVerifyBudget filteredVerifyBudget
  have hPos : 0 < M * filterCost := Nat.mul_pos hM hF
  omega

/-!
## 3. Imperfect Proxy Verifier Monotone Refinement & Finite Convergence
-/

/-- Refine an over-approximating proxy verifier by rejecting confirmed false positive `fp`. -/
def refineProxyVerifier {n : Nat} (G_proxy : Fin n → Bool) (fp : Fin n) : Fin n → Bool :=
  fun s => if Nat.beq s.val fp.val then false else G_proxy s

/-- Exact count of false positives (`G_proxy s = true ∧ G_true s = false`) over `Fin n`. -/
def falsePositiveCount {n : Nat} (G_true G_proxy : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun s => G_proxy s && !(G_true s))).length

private theorem refineProxyVerifier_zero_recall_loss {n : Nat}
    (G_true G_proxy : Fin n → Bool) (fp : Fin n)
    (hOver : ∀ s : Fin n, G_true s = true → G_proxy s = true)
    (hFpFalse : G_true fp = false) :
    ∀ s : Fin n, G_true s = true → refineProxyVerifier G_proxy fp s = true := by
  intro s hTrue
  unfold refineProxyVerifier
  cases hEq : Nat.beq s.val fp.val with
  | true =>
    have hValEq : s.val = fp.val := Nat.eq_of_beq_eq_true hEq
    have hSEq : s = fp := Fin.ext hValEq
    rw [hSEq, hFpFalse] at hTrue
    cases hTrue
  | false =>
    exact hOver s hTrue

private theorem filter_length_drop_one {α : Type} [DecidableEq α]
    (p q : α → Bool) (fp : α)
    (hP : p fp = true) (hQ : q fp = false)
    (hOther : ∀ x : α, x ≠ fp → q x = p x) :
    ∀ l : List α, l.Nodup → fp ∈ l →
      (l.filter q).length + 1 = (l.filter p).length
  | [], _, hMem => nomatch hMem
  | x :: xs, hNodup, hMem => by
    rcases List.nodup_cons.1 hNodup with ⟨hNotMem, hXsNodup⟩
    cases decEq x fp with
    | isTrue hEq =>
      subst hEq
      have hRestEq : xs.filter q = xs.filter p := by
        apply List.filter_congr
        intro y hy
        have hNe : y ≠ x := fun hYX => hNotMem (hYX ▸ hy)
        exact hOther y hNe
      simp only [List.filter_cons, hP, hQ, hRestEq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    | isFalse hEq =>
      have hMemXs : fp ∈ xs := by
        cases hMem with
        | head => exact False.elim (hEq rfl)
        | tail _ h => exact h
      have ih := filter_length_drop_one p q fp hP hQ hOther xs hXsNodup hMemXs
      have hQx : q x = p x := hOther x hEq
      simp only [List.filter_cons, hQx]
      cases hPx : p x with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem refineProxyVerifier_strict_progress {n : Nat}
    (G_true G_proxy : Fin n → Bool) (fp : Fin n)
    (hFpProxy : G_proxy fp = true) (hFpTrue : G_true fp = false) :
    falsePositiveCount G_true (refineProxyVerifier G_proxy fp) + 1 =
      falsePositiveCount G_true G_proxy := by
  unfold falsePositiveCount
  let p : Fin n → Bool := fun s => G_proxy s && !(G_true s)
  let q : Fin n → Bool := fun s => refineProxyVerifier G_proxy fp s && !(G_true s)
  have hP : p fp = true := by
    change (G_proxy fp && !(G_true fp)) = true
    rw [hFpProxy, hFpTrue]
    rfl
  have hQ : q fp = false := by
    change (refineProxyVerifier G_proxy fp fp && !(G_true fp)) = false
    unfold refineProxyVerifier
    have hBeq : Nat.beq fp.val fp.val = true := Nat.beq_refl fp.val
    rw [hBeq]
    rfl
  have hOther : ∀ x : Fin n, x ≠ fp → q x = p x := by
    intro x hNe
    change (refineProxyVerifier G_proxy fp x && !(G_true x)) = (G_proxy x && !(G_true x))
    unfold refineProxyVerifier
    have hValNe : x.val ≠ fp.val := fun hValEq => hNe (Fin.ext hValEq)
    have hBeq : Nat.beq x.val fp.val = false := by
      cases hB : Nat.beq x.val fp.val with
      | false => rfl
      | true => exact False.elim (hValNe (Nat.eq_of_beq_eq_true hB))
    rw [hBeq]
    rfl
  exact filter_length_drop_one p q fp hP hQ hOther (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange fp)

private theorem falsePositiveCount_zero_exact_match {n : Nat}
    (G_true G_proxy : Fin n → Bool)
    (hOver : ∀ s : Fin n, G_true s = true → G_proxy s = true)
    (hZero : falsePositiveCount G_true G_proxy = 0) :
    ∀ s : Fin n, G_proxy s = G_true s := by
  intro s
  cases hT : G_true s with
  | true =>
    exact hOver s hT
  | false =>
    cases hP : G_proxy s with
    | false => rfl
    | true =>
      have hMem : s ∈ (List.finRange n).filter (fun x => G_proxy x && !(G_true x)) := by
        refine List.mem_filter.2 ⟨List.mem_finRange s, ?_⟩
        rw [hP, hT]
        rfl
      have hNil : (List.finRange n).filter (fun x => G_proxy x && !(G_true x)) = [] :=
        List.eq_nil_of_length_eq_zero hZero
      rw [hNil] at hMem
      cases hMem

/-!
## 4. Safe Reversible-Basin Online Exploration in Unknown Irreversible Worlds
-/

/-- Certified safe reversible basin around `home` under viability predicate `V`:
    1. `home` belongs to the basin,
    2. every state in the basin is viable (`V s = true`), and
    3. every state in the basin has a verified viable return path back to `home`. -/
structure SafeReversibleBasin {S A : Type} (G : DetGraph S A) (home : S)
    (V : S → Bool) (inBasin : S → Bool) where
  homeInBasin : inBasin home = true
  basinViable : ∀ s : S, inBasin s = true → V s = true
  returnPath : S → List A
  returnReachesHome : ∀ s : S, inBasin s = true → execActions G s (returnPath s) = some home
  returnViable : ∀ s : S, inBasin s = true → isViablePlan G V s (returnPath s) = true

/-- Decidable check that executing `acts` from `s` succeeds step-by-step and keeps every
    visited state (including `s` and the final landing state) inside `inBasin`. -/
def staysInBasin {S A : Type} (G : DetGraph S A) (inBasin : S → Bool) : S → List A → Bool
  | s, [] => inBasin s
  | s, a :: rest =>
    inBasin s &&
    match G.next s a with
    | none => false
    | some s' => staysInBasin G inBasin s' rest

private theorem execActions_append_some {S A : Type} (G : DetGraph S A) :
    ∀ (s0 s1 s2 : S) (p q : List A),
      execActions G s0 p = some s1 →
      execActions G s1 q = some s2 →
      execActions G s0 (p ++ q) = some s2
  | s0, s1, s2, [], q, hp, hq => by
    simp only [execActions] at hp
    injection hp with hEq
    subst hEq
    exact hq
  | s0, s1, s2, a :: rest, q, hp, hq => by
    simp only [execActions] at hp
    cases hStep : G.next s0 a with
    | none =>
      rw [hStep] at hp
      cases hp
    | some sMid =>
      rw [hStep] at hp
      simp only [List.cons_append, execActions, hStep]
      exact execActions_append_some G sMid s1 s2 rest q hp hq

private theorem isViablePlan_append_true {S A : Type} (G : DetGraph S A) (V : S → Bool) :
    ∀ (s0 s1 : S) (p q : List A),
      execActions G s0 p = some s1 →
      isViablePlan G V s0 p = true →
      isViablePlan G V s1 q = true →
      isViablePlan G V s0 (p ++ q) = true
  | s0, s1, [], q, hp, _, hVq => by
    simp only [execActions] at hp
    injection hp with hEq
    subst hEq
    exact hVq
  | s0, s1, a :: rest, q, hp, hVp, hVq => by
    simp only [execActions] at hp
    unfold isViablePlan at hVp
    have hAnd := Bool.and_eq_true_iff.1 hVp
    cases hStep : G.next s0 a with
    | none =>
      rw [hStep] at hp
      cases hp
    | some sMid =>
      rw [hStep] at hp
      have hRestV : isViablePlan G V sMid rest = true := by
        have h2 := hAnd.2
        rw [hStep] at h2
        exact h2
      simp only [List.cons_append, isViablePlan, hAnd.1, hStep, Bool.true_and]
      exact isViablePlan_append_true G V sMid s1 rest q hp hRestV hVq

private theorem isViablePlan_prefix_viable {S A : Type} (G : DetGraph S A) (V : S → Bool) :
    ∀ (s0 : S) (acts : List A),
      isViablePlan G V s0 acts = true →
      ∀ (k : Nat), k ≤ acts.length →
        ∃ sk : S, execActions G s0 (acts.take k) = some sk ∧ V sk = true
  | s0, [], hV, _, _ => ⟨s0, by simp [execActions], hV⟩
  | s0, a :: rest, hV, k, hk => by
    unfold isViablePlan at hV
    have hAnd := Bool.and_eq_true_iff.1 hV
    cases hStep : G.next s0 a with
    | none =>
      have h2 := hAnd.2
      rw [hStep] at h2
      cases h2
    | some sMid =>
      have hRestV : isViablePlan G V sMid rest = true := by
        have h2 := hAnd.2
        rw [hStep] at h2
        exact h2
      cases k with
      | zero =>
        exact ⟨s0, rfl, hAnd.1⟩
      | succ j =>
        have hj : j ≤ rest.length := Nat.le_of_succ_le_succ hk
        rcases isViablePlan_prefix_viable G V sMid rest hRestV j hj with ⟨sk, hExec, hVsk⟩
        refine ⟨sk, ?_, hVsk⟩
        simp only [List.take_succ_cons, execActions, hStep]
        exact hExec

private theorem staysInBasin_sound {S A : Type} (G : DetGraph S A) (home : S)
    (V : S → Bool) (inBasin : S → Bool)
    (basin : SafeReversibleBasin G home V inBasin) :
    ∀ (s0 : S) (acts : List A),
      staysInBasin G inBasin s0 acts = true →
      isViablePlan G V s0 acts = true ∧
      ∃ sEnd : S,
        execActions G s0 acts = some sEnd ∧
        inBasin sEnd = true ∧
        V sEnd = true
  | s0, [], hIn => by
    unfold staysInBasin at hIn
    have hVs0 : V s0 = true := basin.basinViable s0 hIn
    exact ⟨hVs0, ⟨s0, rfl, hIn, hVs0⟩⟩
  | s0, a :: rest, hIn => by
    unfold staysInBasin at hIn
    have hAnd := Bool.and_eq_true_iff.1 hIn
    have hVs0 : V s0 = true := basin.basinViable s0 hAnd.1
    cases hStep : G.next s0 a with
    | none =>
      have h2 := hAnd.2
      rw [hStep] at h2
      cases h2
    | some s1 =>
      have hRestIn : staysInBasin G inBasin s1 rest = true := by
        have h2 := hAnd.2
        rw [hStep] at h2
        exact h2
      rcases staysInBasin_sound G home V inBasin basin s1 rest hRestIn with
        ⟨hRestV, ⟨sEnd, hExec, hEndIn, hEndV⟩⟩
      refine ⟨?_, ⟨sEnd, ?_, hEndIn, hEndV⟩⟩
      · simp only [isViablePlan, hVs0, hStep, Bool.true_and]
        exact hRestV
      · simp only [execActions, hStep]
        exact hExec

private theorem safeReversibleBasin_exploration_invariant {S A : Type}
    (G : DetGraph S A) (home : S) (V : S → Bool) (inBasin : S → Bool)
    (basin : SafeReversibleBasin G home V inBasin)
    (s0 : S) (acts : List A) (hStay : staysInBasin G inBasin s0 acts = true) :
    isViablePlan G V s0 acts = true ∧
    (∀ k : Nat, k ≤ acts.length →
      ∃ sk : S, execActions G s0 (acts.take k) = some sk ∧ V sk = true) ∧
    (∃ sEnd : S,
      execActions G s0 acts = some sEnd ∧
      inBasin sEnd = true ∧
      V sEnd = true ∧
      execActions G sEnd (basin.returnPath sEnd) = some home ∧
      isViablePlan G V sEnd (basin.returnPath sEnd) = true ∧
      execActions G s0 (acts ++ basin.returnPath sEnd) = some home ∧
      isViablePlan G V s0 (acts ++ basin.returnPath sEnd) = true) := by
  rcases staysInBasin_sound G home V inBasin basin s0 acts hStay with
    ⟨hViable, ⟨sEnd, hExec, hEndIn, hEndV⟩⟩
  have hPref := isViablePlan_prefix_viable G V s0 acts hViable
  have hRetHome := basin.returnReachesHome sEnd hEndIn
  have hRetV := basin.returnViable sEnd hEndIn
  have hRoundHome := execActions_append_some G s0 sEnd home acts (basin.returnPath sEnd) hExec hRetHome
  have hRoundV := isViablePlan_append_true G V s0 sEnd acts (basin.returnPath sEnd) hExec hViable hRetV
  exact ⟨hViable, hPref, ⟨sEnd, hExec, hEndIn, hEndV, hRetHome, hRetV, hRoundHome, hRoundV⟩⟩

/-!
## 5. Concrete 4-State Unknown Irreversible Cliff-and-Vault World Witness
-/

/-- 4-state unknown irreversible cliff-and-vault world states. -/
inductive VaultWorldState where
  | home
  | probeStation
  | cliffTrap
  | vaultGoal
  deriving DecidableEq, Repr

/-- Actions available in the 4-state unknown cliff-and-vault world. -/
inductive VaultWorldAction where
  | goProbe
  | returnHome
  | openA
  | openB
  deriving DecidableEq, Repr

/-- Observations emitted by the 4-state cliff-and-vault world. -/
inductive VaultWorldObs where
  | atHome
  | lockIsA
  | lockIsB
  | trapped
  | inVault
  deriving DecidableEq, Repr

/-- Deterministic transition dynamics parameterized by hidden lock `hiddenLock`
    (`false` = lock A opens `vaultGoal`, `true` = lock B opens `vaultGoal`).
    Both `cliffTrap` and `vaultGoal` are strictly irreversible absorbing states. -/
def vaultWorldStep (hiddenLock : Bool) : VaultWorldState → VaultWorldAction → VaultWorldState
  | .home, .goProbe => .probeStation
  | .home, .returnHome => .home
  | .home, .openA => if hiddenLock then .cliffTrap else .vaultGoal
  | .home, .openB => if hiddenLock then .vaultGoal else .cliffTrap
  | .probeStation, .goProbe => .probeStation
  | .probeStation, .returnHome => .home
  | .probeStation, .openA => if hiddenLock then .cliffTrap else .vaultGoal
  | .probeStation, .openB => if hiddenLock then .vaultGoal else .cliffTrap
  | .cliffTrap, _ => .cliffTrap
  | .vaultGoal, _ => .vaultGoal

/-- Standard `DetGraph` for the 4-state unknown cliff-and-vault world. -/
def vaultWorldGraph (hiddenLock : Bool) : DetGraph VaultWorldState VaultWorldAction where
  next s a := some (vaultWorldStep hiddenLock s a)
  cost _ _ := 1

/-- Observation channel: `home` hides `hiddenLock`, whereas safe reversible `probeStation`
    reveals whether lock A or lock B is active. -/
def vaultWorldObs (hiddenLock : Bool) : VaultWorldState → VaultWorldObs
  | .home => .atHome
  | .probeStation => if hiddenLock then .lockIsB else .lockIsA
  | .cliffTrap => .trapped
  | .vaultGoal => .inVault

/-- Viability predicate: `cliffTrap` is permanently non-viable; all other states are viable. -/
def vaultViable : VaultWorldState → Bool
  | .cliffTrap => false
  | _ => true

/-- Certified reversible basin predicate `{home, probeStation}`. -/
def vaultInBasin : VaultWorldState → Bool
  | .home => true
  | .probeStation => true
  | .cliffTrap => false
  | .vaultGoal => false

/-- Return path from each basin state back to `home`. -/
def vaultReturnPath : VaultWorldState → List VaultWorldAction
  | .probeStation => [.returnHome]
  | _ => []

/-- Constructive `SafeReversibleBasin` certificate for both hidden lock configurations. -/
def vaultSafeBasin (hiddenLock : Bool) :
    SafeReversibleBasin (vaultWorldGraph hiddenLock) .home vaultViable vaultInBasin where
  homeInBasin := rfl
  basinViable := by
    intro s h
    cases s <;> simp [vaultInBasin, vaultViable] at h ⊢
  returnPath := vaultReturnPath
  returnReachesHome := by
    intro s h
    cases s <;> simp [vaultInBasin, vaultReturnPath, execActions, vaultWorldGraph, vaultWorldStep] at h ⊢
  returnViable := by
    intro s h
    cases s <;> simp [vaultInBasin, vaultReturnPath, isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep] at h ⊢

/-- Standard Link Theory `DetProblem` for reaching `vaultGoal` from `home`. -/
def vaultGoalProblem (hiddenLock : Bool) : DetProblem VaultWorldState VaultWorldAction where
  graph := vaultWorldGraph hiddenLock
  current := .home
  desired s := decide (s = .vaultGoal)

/-- Observation-conditioned irreversible commit action chosen only after probing safely inside
    the reversible basin. -/
def vaultCommitAfterProbe (obs : VaultWorldObs) : VaultWorldAction :=
  match obs with
  | .lockIsA => .openA
  | _ => .openB

/-- Full online safe-probe-then-commit plan for hidden lock `hiddenLock`. -/
def vaultOnlinePlan (hiddenLock : Bool) : List VaultWorldAction :=
  [.goProbe, vaultCommitAfterProbe (vaultWorldObs hiddenLock .probeStation)]

private theorem vault_cliffTrap_absorbing (hiddenLock : Bool) :
    ∀ rest : List VaultWorldAction,
      execActions (vaultWorldGraph hiddenLock) .cliffTrap rest = some .cliffTrap
  | [] => rfl
  | a :: rest => by
    simp only [execActions, vaultWorldGraph, vaultWorldStep]
    exact vault_cliffTrap_absorbing hiddenLock rest

private theorem vault_open_loop_cannot_solve_both_aux :
    ∀ (acts : List VaultWorldAction) (s : VaultWorldState),
      vaultInBasin s = true →
      ¬ (isViablePlan (vaultWorldGraph false) vaultViable s acts = true ∧
         execActions (vaultWorldGraph false) s acts = some .vaultGoal ∧
         isViablePlan (vaultWorldGraph true) vaultViable s acts = true ∧
         execActions (vaultWorldGraph true) s acts = some .vaultGoal)
  | [], s, hIn => by
    intro h
    rcases h with ⟨_, hExecF, _, _⟩
    simp only [execActions] at hExecF
    injection hExecF with hEq
    subst hEq
    cases hIn
  | a :: rest, s, hIn => by
    intro h
    rcases h with ⟨hVF, hExecF, hVT, hExecT⟩
    cases s with
    | cliffTrap => cases hIn
    | vaultGoal => cases hIn
    | home =>
      cases a with
      | goProbe =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, Bool.true_and] at hVF hVT
        simp only [execActions, vaultWorldGraph, vaultWorldStep] at hExecF hExecT
        exact vault_open_loop_cannot_solve_both_aux rest .probeStation rfl ⟨hVF, hExecF, hVT, hExecT⟩
      | returnHome =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, Bool.true_and] at hVF hVT
        simp only [execActions, vaultWorldGraph, vaultWorldStep] at hExecF hExecT
        exact vault_open_loop_cannot_solve_both_aux rest .home rfl ⟨hVF, hExecF, hVT, hExecT⟩
      | openA =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, ↓reduceIte, Bool.true_and] at hVT
        cases rest with
        | nil => cases hVT
        | cons _ _ =>
          simp only [isViablePlan, vaultViable, Bool.false_and] at hVT
          cases hVT
      | openB =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hVF
        cases rest with
        | nil => cases hVF
        | cons _ _ =>
          simp only [isViablePlan, vaultViable, Bool.false_and] at hVF
          cases hVF
    | probeStation =>
      cases a with
      | goProbe =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, Bool.true_and] at hVF hVT
        simp only [execActions, vaultWorldGraph, vaultWorldStep] at hExecF hExecT
        exact vault_open_loop_cannot_solve_both_aux rest .probeStation rfl ⟨hVF, hExecF, hVT, hExecT⟩
      | returnHome =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, Bool.true_and] at hVF hVT
        simp only [execActions, vaultWorldGraph, vaultWorldStep] at hExecF hExecT
        exact vault_open_loop_cannot_solve_both_aux rest .home rfl ⟨hVF, hExecF, hVT, hExecT⟩
      | openA =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, ↓reduceIte, Bool.true_and] at hVT
        cases rest with
        | nil => cases hVT
        | cons _ _ =>
          simp only [isViablePlan, vaultViable, Bool.false_and] at hVT
          cases hVT
      | openB =>
        simp only [isViablePlan, vaultViable, vaultWorldGraph, vaultWorldStep, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hVF
        cases rest with
        | nil => cases hVF
        | cons _ _ =>
          simp only [isViablePlan, vaultViable, Bool.false_and] at hVF
          cases hVF

private theorem vault_open_loop_cannot_safely_solve_both (acts : List VaultWorldAction) :
    ¬ (isSafeValidPlan (vaultGoalProblem false) vaultViable acts = true ∧
       isSafeValidPlan (vaultGoalProblem true) vaultViable acts = true) := by
  intro h
  rcases h with ⟨hSF, hST⟩
  unfold isSafeValidPlan isValidPlan vaultGoalProblem at hSF hST
  have hAndF := Bool.and_eq_true_iff.1 hSF
  have hAndT := Bool.and_eq_true_iff.1 hST
  have hExecF : execActions (vaultWorldGraph false) .home acts = some .vaultGoal := by
    cases hE : execActions (vaultWorldGraph false) .home acts with
    | none =>
      have h2 := hAndF.2
      rw [hE] at h2
      cases h2
    | some s =>
      have h2 := hAndF.2
      rw [hE] at h2
      have hEq : s = .vaultGoal := of_decide_eq_true h2
      subst hEq
      rfl
  have hExecT : execActions (vaultWorldGraph true) .home acts = some .vaultGoal := by
    cases hE : execActions (vaultWorldGraph true) .home acts with
    | none =>
      have h2 := hAndT.2
      rw [hE] at h2
      cases h2
    | some s =>
      have h2 := hAndT.2
      rw [hE] at h2
      have hEq : s = .vaultGoal := of_decide_eq_true h2
      subst hEq
      rfl
  exact vault_open_loop_cannot_solve_both_aux acts .home rfl ⟨hAndF.1, hExecF, hAndT.1, hExecT⟩

/-!
## 6. Single Public Headline Theorem
-/

/-- **Theorem (`exact_rational_stochastic_verifier_and_safe_basin`)**:
    1. *Exact Rational 3-Way i.i.d. Majority Trichotomy & Finite Expectations*:
       For every `0 < D` and `e ≤ D`:
       - Sub-50% noise (`0 < e ∧ 2 * e < D`) strictly amplifies reliability (`p_3 < p`),
       - Exact 50% noise (`2 * e = D`) is an exact fixed point (`p_3 = p`),
       - Super-50% noise (`D < 2 * e ∧ e < D`) strictly anti-amplifies (`p < p_3`),
       paired with concrete numeric witnesses (`1/10 → 28/1000`, `1/2 → 4/8`, `3/5 → 81/125`)
       and exact finite discrete expectation normalization, constant preservation, and
       monotonicity over any `FiniteDist n`.
    2. *Costly Verifier Accounting & Cheap Pre-Filter Break-Even*:
       For all `K ≤ M`, `filteredVerifyBudget M K filterCost verifyCost < rawVerifyBudget M verifyCost ↔
       M * filterCost < (M - K) * verifyCost`, with concrete strict-savings witness
       (`600 < 10000`) and universal waste converse when `K = M`, `0 < M`, `0 < filterCost`.
    3. *Imperfect Proxy Verifier Monotone Refinement & Finite Convergence*:
       For any `Fin n` over-approximating proxy verifier `G_proxy`, excluding a confirmed false
       positive `fp` preserves zero recall loss, strictly decreases `falsePositiveCount` by `1`,
       and reaches exact point-wise equality `G_proxy = G_true` at `falsePositiveCount = 0`.
    4. *Safe Reversible-Basin Online Exploration in Unknown Irreversible Worlds*:
       Any action sequence remaining inside a certified `SafeReversibleBasin` stays viable at
       every prefix and preserves a viable return path to `home`. On the 4-state unknown
       cliff-and-vault world, safe reversible probing separates the hidden lock and enables
       100%-viable solution to `vaultGoal` for both hidden locks, whereas unguarded probing
       traps permanently in `cliffTrap` and no finite open-loop plan can safely solve both locks. -/
theorem exact_rational_stochastic_verifier_and_safe_basin :
    ((∀ (e D : Nat) (hD : 0 < D) (_hePos : 0 < e) (h2e : 2 * e < D),
        ratLt (maj3ErrorRat e D hD (by omega)) ⟨e, D, hD⟩) ∧
     (∀ (e D : Nat) (hD : 0 < D) (hHalf : 2 * e = D),
        ratEq (maj3ErrorRat e D hD (by omega)) ⟨e, D, hD⟩) ∧
     (∀ (e D : Nat) (hD : 0 < D) (_hGt : D < 2 * e) (heLt : e < D),
        ratLt ⟨e, D, hD⟩ (maj3ErrorRat e D hD (by omega))) ∧
     (ratLt (maj3ErrorRat 1 10 (by decide) (by decide)) ⟨1, 10, by decide⟩ ∧
      ratEq (maj3ErrorRat 1 2 (by decide) (by decide)) ⟨1, 2, by decide⟩ ∧
      ratLt ⟨3, 5, by decide⟩ (maj3ErrorRat 3 5 (by decide) (by decide))) ∧
     (∀ {n : Nat} (d : FiniteDist n),
        ratEq (distExpectation d (fun _ => 1)) ⟨1, 1, Nat.zero_lt_one⟩ ∧
        (∀ c : Nat, ratEq (distExpectation d (fun _ => c)) ⟨c, 1, Nat.zero_lt_one⟩) ∧
        (∀ f g : Fin n → Nat, (∀ i : Fin n, f i ≤ g i) →
          ratLe (distExpectation d f) (distExpectation d g)))) ∧
    ((∀ M K filterCost verifyCost : Nat, K ≤ M →
        (filteredVerifyBudget M K filterCost verifyCost < rawVerifyBudget M verifyCost ↔
          M * filterCost < (M - K) * verifyCost)) ∧
     filteredVerifyBudget 100 5 1 100 < rawVerifyBudget 100 100 ∧
     (∀ M filterCost verifyCost : Nat, 0 < M → 0 < filterCost →
        rawVerifyBudget M verifyCost < filteredVerifyBudget M M filterCost verifyCost)) ∧
    ((∀ {n : Nat} (G_true G_proxy : Fin n → Bool) (fp : Fin n),
        (∀ s : Fin n, G_true s = true → G_proxy s = true) →
        G_true fp = false →
        ∀ s : Fin n, G_true s = true → refineProxyVerifier G_proxy fp s = true) ∧
     (∀ {n : Nat} (G_true G_proxy : Fin n → Bool) (fp : Fin n),
        G_proxy fp = true → G_true fp = false →
        falsePositiveCount G_true (refineProxyVerifier G_proxy fp) + 1 =
          falsePositiveCount G_true G_proxy) ∧
     (∀ {n : Nat} (G_true G_proxy : Fin n → Bool),
        (∀ s : Fin n, G_true s = true → G_proxy s = true) →
        falsePositiveCount G_true G_proxy = 0 →
        ∀ s : Fin n, G_proxy s = G_true s)) ∧
    ((∀ {S A : Type} (G : DetGraph S A) (home : S) (V : S → Bool) (inBasin : S → Bool)
        (basin : SafeReversibleBasin G home V inBasin) (s0 : S) (acts : List A),
        staysInBasin G inBasin s0 acts = true →
        isViablePlan G V s0 acts = true ∧
        (∀ k : Nat, k ≤ acts.length →
          ∃ sk : S, execActions G s0 (acts.take k) = some sk ∧ V sk = true) ∧
        (∃ sEnd : S,
          execActions G s0 acts = some sEnd ∧
          inBasin sEnd = true ∧
          V sEnd = true ∧
          execActions G sEnd (basin.returnPath sEnd) = some home ∧
          isViablePlan G V sEnd (basin.returnPath sEnd) = true ∧
          execActions G s0 (acts ++ basin.returnPath sEnd) = some home ∧
          isViablePlan G V s0 (acts ++ basin.returnPath sEnd) = true)) ∧
     (vaultWorldObs false .home = vaultWorldObs true .home ∧
      vaultWorldObs false .probeStation ≠ vaultWorldObs true .probeStation ∧
      (∀ hiddenLock : Bool,
        staysInBasin (vaultWorldGraph hiddenLock) vaultInBasin .home [.goProbe] = true ∧
        execActions (vaultWorldGraph hiddenLock) .home [.goProbe, .returnHome] = some .home ∧
        isSafeValidPlan (vaultGoalProblem hiddenLock) vaultViable (vaultOnlinePlan hiddenLock) = true ∧
        isValidPlan (vaultGoalProblem hiddenLock) (vaultOnlinePlan hiddenLock) = true ∧
        execActions (vaultWorldGraph hiddenLock) .home (vaultOnlinePlan hiddenLock) = some .vaultGoal ∧
        (∀ rest : List VaultWorldAction,
          execActions (vaultWorldGraph hiddenLock) .cliffTrap rest = some .cliffTrap)) ∧
      execActions (vaultWorldGraph true) .home [.openA] = some .cliffTrap ∧
      vaultViable .cliffTrap = false ∧
      (∀ acts : List VaultWorldAction,
        ¬ (isSafeValidPlan (vaultGoalProblem false) vaultViable acts = true ∧
           isSafeValidPlan (vaultGoalProblem true) vaultViable acts = true)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e D hD hePos h2e
      exact maj3_sub_half_amplifies e D hD hePos h2e
    · intro e D hD hHalf
      exact maj3_half_fixed_point e D hD hHalf
    · intro e D hD hGt heLt
      exact maj3_super_half_anti_amplifies e D hD hGt heLt
    · refine ⟨?_, ?_, ?_⟩
      · exact maj3_sub_half_amplifies 1 10 (by decide) (by decide) (by decide)
      · exact maj3_half_fixed_point 1 2 (by decide) (by decide)
      · exact maj3_super_half_anti_amplifies 3 5 (by decide) (by decide) (by decide)
    · intro n d
      exact ⟨distExpectation_one_eq_one d, distExpectation_const d, distExpectation_monotone d⟩
  · refine ⟨prefilter_breakeven_iff, by decide, prefilter_wastes_when_all_pass⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n G_true G_proxy fp hOver hFpFalse
      exact refineProxyVerifier_zero_recall_loss G_true G_proxy fp hOver hFpFalse
    · intro n G_true G_proxy fp hFpProxy hFpTrue
      exact refineProxyVerifier_strict_progress G_true G_proxy fp hFpProxy hFpTrue
    · intro n G_true G_proxy hOver hZero
      exact falsePositiveCount_zero_exact_match G_true G_proxy hOver hZero
  · refine ⟨?_, ?_⟩
    · intro S A G home V inBasin basin s0 acts hStay
      exact safeReversibleBasin_exploration_invariant G home V inBasin basin s0 acts hStay
    · refine ⟨rfl, by decide, ?_, rfl, rfl, vault_open_loop_cannot_safely_solve_both⟩
      intro hiddenLock
      cases hiddenLock with
      | false =>
        exact ⟨rfl, rfl, rfl, rfl, rfl, vault_cliffTrap_absorbing false⟩
      | true =>
        exact ⟨rfl, rfl, rfl, rfl, rfl, vault_cliffTrap_absorbing true⟩

end Link
