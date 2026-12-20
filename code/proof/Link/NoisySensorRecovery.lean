import Link.AdaptiveRealizability

/-!
# Link.NoisySensorRecovery: Bounded-Glitch Sensor Recovery as a Scale-Invariant `DetProblem`

This module formalizes exact, purely discrete, deterministic noisy-sensor recovery over
Boolean observation channels without probabilities, floating-point weights, or PRNGs.
In line with Link Theory's scale-invariant problem-solving ontology, bounded-glitch sensor
recovery is framed directly as a standard `DetProblem` (`noisyRecoveryProblem`, whose
current state is the corrupted sensor readout `rx`, whose unit-cost actions flip individual
corrupted channel bits, and whose desired region is the valid codebook). Any generic
shortest-path `DetProblem` solver therefore recovers the unique true codeword and state
without special-case error-correction logic.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Defines exact natural-number Hamming distance `hammingDist` on Boolean observation vectors
  and proves symmetry, identity of indiscernibles on equal-length vectors, and the triangle
  inequality on equal-length vectors.
- Defines both the fail-closed bounded-glitch decoder `decodeBoundedGlitch` (returning `some s`
  ONLY when a unique codebook entry `(s, cw)` has matching length and lies within Hamming
  radius `e`, failing closed to `none` on ambiguity or out-of-radius corruption) AND the
  standard `DetProblem` formulation `noisyRecoveryProblem` (`DetGraph (List Bool) Nat`
  with unit-cost single-bit repair actions).
- Defines an exact Spohn integer anomaly classifier `classifyGlitchOrShift` and a stateful
  consecutive-mismatch shield `runSpohnShield` separating consistent transitions (`0`),
  transient glitch bursts (`1 .. e`, absorbed with `0` shift resets), and sustained regime
  shifts (`≥ e + 1` consecutive mismatches, triggering `.persistentShift`).
- Proves the four-part headline theorem `Link.bounded_glitch_majority_sensor_recovery`:
  1. Exact Hamming metric laws and triangle separation (`2 * e + 1 ≤ hammingDist cw1 cw2`
     and `hammingDist cw1 rx ≤ e` implies `e < hammingDist cw2 rx`).
  2. Unique sound zero-error recovery on every well-separated codebook (`d_H ≥ 2 * e + 1`)
     under arbitrary `≤ e`-bit fault patterns, BOTH via `decodeBoundedGlitch codebook rx e = some s`
     AND via `Link.Solution` existence and uniqueness on `noisyRecoveryProblem codebook rx`
     (an admissible bit-repair `Solution` of exact length and cost `hammingDist cw rx ≤ e`
     reaches `cw`, and EVERY `Solution` of length `≤ e` terminates at `cw`).
  3. Exact glitch absorption vs. persistent-shift separation (`0` false shift resets on
     transient bursts of length `1 .. e`; `.persistentShift` on sustained `≥ e + 1` runs).
  4. Tight optimality negative control on 3-bit repetition codewords `[false, false, false]`
     versus `[true, true, true]` (`e = 1`, `d_H = 3`): an `e + 1 = 2`-bit corruption
     `[true, true, false]` decodes to the wrong state `1 ≠ 0` and has a shorter `1`-step
     `Solution` to `cw1` in `noisyRecoveryProblem`, proving the `2 * e + 1` bound is tight.

Does not prove:
- Recovery on uncoded or under-separated raw sensors lacking the `d_H ≥ 2 * e + 1`
  separation margin (without redundant separation, single-fault corruption can land
  equidistant between distinct states and fails closed to ambiguity).
- Continuous analog signal filtering (such as Kalman, Wiener, or low-pass filtering of
  real-valued waveforms), which uses floating-point or real-analysis state estimation.
- Unbounded i.i.d. stochastic noise channels or probabilistic channel capacity theorems
  (Shannon random coding, soft-decision log-likelihood decoding, or stochastic noise
  distributions), which lie outside Link Theory's strictly discrete, deterministic model.
- Recovery against unbounded (`> e`) simultaneous channel corruptions or arbitrary Byzantine
  codeword forging that exceeds the `e`-fault Hamming ball (which Part 4 proves fails
  at `e + 1` faults for distance `2 * e + 1`).
- Automatic construction of optimal high-rate linear codes for arbitrary block lengths
  (well-separated codebooks such as `(2 * e + 1)`-channel repetition or Hadamard codebooks
  are supplied and verified by `CodebookWellSeparated`).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Exact Natural-Number Hamming Distance on Boolean Observation Vectors
-/

/-- Exact natural-number Hamming distance between two Boolean observation vectors.
    On equal-length vectors it counts the exact number of disagreeing bit positions;
    on unequal-length vectors the trailing excess length is charged identically. -/
def hammingDist : List Bool → List Bool → Nat
  | [], [] => 0
  | [], rest => rest.length
  | rest, [] => rest.length
  | x :: xs, y :: ys => (if x = y then 0 else 1) + hammingDist xs ys

private theorem hammingDist_self : ∀ (a : List Bool), hammingDist a a = 0
  | [] => rfl
  | x :: xs => by
    simp only [hammingDist, ↓reduceIte, Nat.zero_add]
    exact hammingDist_self xs

private theorem hammingDist_symm : ∀ (a b : List Bool), hammingDist a b = hammingDist b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [hammingDist]
    have hTail := hammingDist_symm xs ys
    cases x <;> cases y <;> simp [hTail]

private theorem hammingDist_eq_zero_of_eq {a b : List Bool} (h : a = b) :
    hammingDist a b = 0 := by
  subst h
  exact hammingDist_self a

private theorem eq_of_hammingDist_eq_zero :
    ∀ (a b : List Bool), a.length = b.length → hammingDist a b = 0 → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => absurd hLen (Nat.zero_ne_add_one _)
  | _ :: _, [], hLen, _ => absurd hLen (Nat.add_one_ne_zero _)
  | x :: xs, y :: ys, hLen, hZero => by
    have hHead : x = y := by
      cases x <;> cases y
      · rfl
      · change 1 + hammingDist xs ys = 0 at hZero
        omega
      · change 1 + hammingDist xs ys = 0 at hZero
        omega
      · rfl
    subst hHead
    have hTailZero : hammingDist xs ys = 0 := by
      simp only [hammingDist, ↓reduceIte, Nat.zero_add] at hZero
      exact hZero
    have hTailEq := eq_of_hammingDist_eq_zero xs ys (Nat.succ.inj hLen) hTailZero
    rw [hTailEq]

private theorem hammingDist_eq_zero_iff (a b : List Bool) (hLen : a.length = b.length) :
    hammingDist a b = 0 ↔ a = b :=
  ⟨eq_of_hammingDist_eq_zero a b hLen, hammingDist_eq_zero_of_eq⟩

private theorem hammingDist_triangle :
    ∀ (a b c : List Bool),
      a.length = b.length →
      b.length = c.length →
      hammingDist a c ≤ hammingDist a b + hammingDist b c
  | [], [], [], _, _ => Nat.le_refl 0
  | [], [], _ :: _, _, hBC => absurd hBC (Nat.zero_ne_add_one _)
  | [], _ :: _, _, hAB, _ => absurd hAB (Nat.zero_ne_add_one _)
  | _ :: _, [], _, hAB, _ => absurd hAB (Nat.add_one_ne_zero _)
  | _ :: _, _ :: _, [], _, hBC => absurd hBC (Nat.add_one_ne_zero _)
  | x :: xs, y :: ys, z :: zs, hAB, hBC => by
    have hTail := hammingDist_triangle xs ys zs (Nat.succ.inj hAB) (Nat.succ.inj hBC)
    cases x <;> cases y <;> cases z
    · change 0 + hammingDist xs zs ≤ (0 + hammingDist xs ys) + (0 + hammingDist ys zs); omega
    · change 1 + hammingDist xs zs ≤ (0 + hammingDist xs ys) + (1 + hammingDist ys zs); omega
    · change 0 + hammingDist xs zs ≤ (1 + hammingDist xs ys) + (1 + hammingDist ys zs); omega
    · change 1 + hammingDist xs zs ≤ (1 + hammingDist xs ys) + (0 + hammingDist ys zs); omega
    · change 1 + hammingDist xs zs ≤ (1 + hammingDist xs ys) + (0 + hammingDist ys zs); omega
    · change 0 + hammingDist xs zs ≤ (1 + hammingDist xs ys) + (1 + hammingDist ys zs); omega
    · change 1 + hammingDist xs zs ≤ (0 + hammingDist xs ys) + (1 + hammingDist ys zs); omega
    · change 0 + hammingDist xs zs ≤ (0 + hammingDist xs ys) + (0 + hammingDist ys zs); omega

private theorem hammingDist_triangle_separation
    (cw1 cw2 rx : List Bool) (e : Nat)
    (hLen12 : cw1.length = cw2.length)
    (hLen1r : cw1.length = rx.length)
    (hSep : 2 * e + 1 ≤ hammingDist cw1 cw2)
    (hNear : hammingDist cw1 rx ≤ e) :
    e < hammingDist cw2 rx := by
  have hTri := hammingDist_triangle cw1 rx cw2 hLen1r (hLen1r.symm.trans hLen12)
  have hSym := hammingDist_symm rx cw2
  rw [hSym] at hTri
  omega

/-!
## 2. Fail-Closed Bounded-Glitch Decoder & Scale-Invariant `DetProblem` Formulation
-/

/-- Fail-closed exact integer nearest-codeword decoder: returns `some s` ONLY when a unique
    codebook entry `(s, cw)` has `cw.length = received.length` and `hammingDist cw received ≤ e`.
    Returns `none` whenever `0` entries match (out-of-radius) or `≥ 2` entries match (ambiguous). -/
def decodeBoundedGlitch {S : Type} (codebook : List (S × List Bool))
    (received : List Bool) (e : Nat) : Option S :=
  match codebook.filter (fun entry =>
      decide (entry.2.length = received.length ∧ hammingDist entry.2 received ≤ e)) with
  | [(s, _)] => some s
  | _ => none

/-- Well-separated fixed-width codebook invariant: every entry has block length `n`, and every
    pair of distinct codebook entries is separated by Hamming distance at least `2 * e + 1`
    (which also guarantees the codebook is duplicate-free). -/
def CodebookWellSeparated {S : Type} (e n : Nat) (codebook : List (S × List Bool)) : Prop :=
  (∀ entry ∈ codebook, entry.2.length = n) ∧
  codebook.Pairwise (fun p q => 2 * e + 1 ≤ hammingDist p.2 q.2)

/-- Flip the single Boolean channel at index `i` (identity if `i` is out of bounds). -/
def flipBitAt : List Bool → Nat → List Bool
  | [], _ => []
  | x :: xs, 0 => (!x) :: xs
  | x :: xs, i + 1 => x :: flipBitAt xs i

private theorem flipBitAt_length :
    ∀ (v : List Bool) (i : Nat), (flipBitAt v i).length = v.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => congrArg (· + 1) (flipBitAt_length xs i)

private theorem hammingDist_flipBitAt_step :
    ∀ (v : List Bool) (i : Nat), i < v.length → hammingDist v (flipBitAt v i) = 1
  | [], _, hLt => by simp at hLt
  | x :: xs, 0, _ => by
    simp only [flipBitAt, hammingDist, hammingDist_self, Nat.add_zero]
    cases x <;> rfl
  | x :: xs, i + 1, hLt => by
    simp only [List.length_cons] at hLt
    simp only [flipBitAt, hammingDist, ↓reduceIte, Nat.zero_add]
    exact hammingDist_flipBitAt_step xs i (Nat.lt_of_succ_lt_succ hLt)

/-- Standard `DetGraph` for sensor bit repair: each valid action `i < v.length` flips
    channel `i` at unit integer cost `1`. -/
def noisyRecoveryGraph : DetGraph (List Bool) Nat where
  next v i := if i < v.length then some (flipBitAt v i) else none
  cost _ _ := 1

/-- Scale-invariant Link Theory `DetProblem` for noisy sensor recovery:
    - `current`: the corrupted observation vector `received`,
    - `graph`: unit-cost single-channel bit repairs (`noisyRecoveryGraph`),
    - `desired`: exact membership in `codebook`.
    Any generic shortest-path `DetProblem` solver recovers the unique true codeword within
    `≤ e` steps with zero special-case error-correction logic. -/
def noisyRecoveryProblem {S : Type} (codebook : List (S × List Bool))
    (received : List Bool) : DetProblem (List Bool) Nat where
  graph := noisyRecoveryGraph
  current := received
  desired v := codebook.any (fun entry => decide (entry.2 = v))

private theorem noisyRecoveryPath_dist_le {u v : List Bool}
    (p : ActionPath noisyRecoveryGraph.toActionGraph u v) :
    u.length = v.length ∧ hammingDist u v ≤ p.length := by
  induction p with
  | nil s =>
    exact ⟨rfl, by rw [hammingDist_self]; exact Nat.le_refl 0⟩
  | @cons u w v i hStep rest ih =>
    have hNext : noisyRecoveryGraph.next u i = some w := hStep
    unfold noisyRecoveryGraph at hNext
    dsimp only at hNext
    split at hNext
    · rename_i hLt
      injection hNext with hW
      subst hW
      have hLenStep : u.length = (flipBitAt u i).length := (flipBitAt_length u i).symm
      have hDistStep : hammingDist u (flipBitAt u i) = 1 := hammingDist_flipBitAt_step u i hLt
      have hTri := hammingDist_triangle u (flipBitAt u i) v hLenStep ih.1
      refine ⟨hLenStep.trans ih.1, ?_⟩
      show hammingDist u v ≤ rest.length + 1
      omega
    · cases hNext

private def liftConsRepairPath (x : Bool) :
    {u v : List Bool} →
    ActionPath noisyRecoveryGraph.toActionGraph u v →
    ActionPath noisyRecoveryGraph.toActionGraph (x :: u) (x :: v)
  | _, _, .nil s => .nil (x :: s)
  | u, _, .cons (v := w) i hStep rest => by
    have hNext : noisyRecoveryGraph.next u i = some w := hStep
    unfold noisyRecoveryGraph at hNext
    dsimp only at hNext
    split at hNext
    · rename_i hLt
      have hStepLift : noisyRecoveryGraph.toActionGraph.step (x :: u) (i + 1) (x :: w) := by
        show noisyRecoveryGraph.next (x :: u) (i + 1) = some (x :: w)
        injection hNext with hW
        subst hW
        simp only [noisyRecoveryGraph, List.length_cons, Nat.succ_lt_succ hLt, ↓reduceIte, flipBitAt]
      exact .cons (i + 1) hStepLift (liftConsRepairPath x rest)
    · cases hNext

private theorem liftConsRepairPath_length (x : Bool) :
    ∀ {u v : List Bool} (p : ActionPath noisyRecoveryGraph.toActionGraph u v),
      (liftConsRepairPath x p).length = p.length
  | _, _, .nil _ => rfl
  | u, _, .cons (v := w) i hStep rest => by
    have hNext : noisyRecoveryGraph.next u i = some w := hStep
    unfold noisyRecoveryGraph at hNext
    dsimp only at hNext
    split at hNext
    · rename_i hLt
      unfold liftConsRepairPath
      split
      · simp only [ActionPath.length]
        exact congrArg (· + 1) (liftConsRepairPath_length x rest)
      · rename_i hNotLt
        exact absurd hLt hNotLt
    · cases hNext

private theorem liftConsRepairPath_execCost (x : Bool) :
    ∀ {u v : List Bool} (p : ActionPath noisyRecoveryGraph.toActionGraph u v),
      (liftConsRepairPath x p).execCost = p.execCost
  | _, _, .nil _ => rfl
  | u, _, .cons (v := w) i hStep rest => by
    have hNext : noisyRecoveryGraph.next u i = some w := hStep
    unfold noisyRecoveryGraph at hNext
    dsimp only at hNext
    split at hNext
    · rename_i hLt
      unfold liftConsRepairPath
      split
      · simp only [ActionPath.execCost, DetGraph.toActionGraph, noisyRecoveryGraph]
        exact congrArg (1 + ·) (liftConsRepairPath_execCost x rest)
      · rename_i hNotLt
        exact absurd hLt hNotLt
    · cases hNext

private def buildBitRepairPath :
    (u v : List Bool) → u.length = v.length →
    ActionPath noisyRecoveryGraph.toActionGraph u v
  | [], [], _ => .nil []
  | [], _ :: _, h => absurd h (Nat.zero_ne_add_one _)
  | _ :: _, [], h => absurd h (Nat.add_one_ne_zero _)
  | x :: xs, y :: ys, hLen =>
    let tailPath := liftConsRepairPath y (buildBitRepairPath xs ys (Nat.succ.inj hLen))
    match Bool.decEq x y with
    | isTrue hEq => hEq ▸ tailPath
    | isFalse hNe =>
      have hFlip : (!x) = y := by
        cases x <;> cases y <;> first | rfl | exact absurd rfl hNe
      have hStep : noisyRecoveryGraph.toActionGraph.step (x :: xs) 0 (y :: xs) := by
        show noisyRecoveryGraph.next (x :: xs) 0 = some (y :: xs)
        simp only [noisyRecoveryGraph, List.length_cons, Nat.zero_lt_succ, ↓reduceIte, flipBitAt, hFlip]
      .cons 0 hStep tailPath

private theorem buildBitRepairPath_length :
    ∀ (u v : List Bool) (hLen : u.length = v.length),
      (buildBitRepairPath u v hLen).length = hammingDist u v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.zero_ne_add_one _)
  | _ :: _, [], h => absurd h (Nat.add_one_ne_zero _)
  | x :: xs, y :: ys, hLen => by
    unfold buildBitRepairPath
    dsimp only
    cases hDec : Bool.decEq x y with
    | isTrue hEq =>
      subst hEq
      simp only [hammingDist, ↓reduceIte, Nat.zero_add]
      rw [liftConsRepairPath_length]
      exact buildBitRepairPath_length xs ys (Nat.succ.inj hLen)
    | isFalse hNe =>
      simp only [ActionPath.length, hammingDist, hNe, ↓reduceIte]
      rw [liftConsRepairPath_length, buildBitRepairPath_length xs ys (Nat.succ.inj hLen)]
      omega

private theorem buildBitRepairPath_execCost :
    ∀ (u v : List Bool) (hLen : u.length = v.length),
      (buildBitRepairPath u v hLen).execCost = hammingDist u v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.zero_ne_add_one _)
  | _ :: _, [], h => absurd h (Nat.add_one_ne_zero _)
  | x :: xs, y :: ys, hLen => by
    unfold buildBitRepairPath
    dsimp only
    cases hDec : Bool.decEq x y with
    | isTrue hEq =>
      subst hEq
      simp only [hammingDist, ↓reduceIte, Nat.zero_add]
      rw [liftConsRepairPath_execCost]
      exact buildBitRepairPath_execCost xs ys (Nat.succ.inj hLen)
    | isFalse hNe =>
      show 1 + (liftConsRepairPath y (buildBitRepairPath xs ys (Nat.succ.inj hLen))).execCost =
        (if x = y then 0 else 1) + hammingDist xs ys
      simp only [hNe, ↓reduceIte]
      rw [liftConsRepairPath_execCost, buildBitRepairPath_execCost xs ys (Nat.succ.inj hLen)]

private theorem filter_empty_of_all_false {α : Type} (p : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, p x = false) → L.filter p = []
  | [], _ => rfl
  | hd :: tl, hAll => by
    have hHd : p hd = false := hAll hd (by simp)
    simp only [List.filter_cons, hHd]
    exact filter_empty_of_all_false p tl (fun y hy => hAll y (by simp [hy]))

private theorem decodeBoundedGlitch_filter_singleton {S : Type} (e n : Nat)
    (rx : List Bool) (hRxLen : rx.length = n) :
    ∀ (codebook : List (S × List Bool)) (s : S) (cw : List Bool),
      CodebookWellSeparated e n codebook →
      (s, cw) ∈ codebook →
      hammingDist cw rx ≤ e →
      codebook.filter (fun entry =>
        decide (entry.2.length = rx.length ∧ hammingDist entry.2 rx ≤ e)) = [(s, cw)]
  | [], _, _, _, hMem, _ => by cases hMem
  | hd :: tl, s, cw, ⟨hLens, hPair⟩, hMem, hNear => by
    rw [List.pairwise_cons] at hPair
    rcases hPair with ⟨hHeadSep, hTlPair⟩
    have hHdLen : hd.2.length = n := hLens hd (by simp)
    have hTlLens : ∀ entry ∈ tl, entry.2.length = n :=
      fun entry hIn => hLens entry (by simp [hIn])
    rcases List.mem_cons.1 hMem with hEq | hInTl
    · subst hEq
      have hPredHd : decide (cw.length = rx.length ∧ hammingDist cw rx ≤ e) = true :=
        decide_eq_true ⟨hHdLen.trans hRxLen.symm, hNear⟩
      simp only [List.filter_cons, hPredHd, ↓reduceIte]
      have hTlEmpty :
          tl.filter (fun entry =>
            decide (entry.2.length = rx.length ∧ hammingDist entry.2 rx ≤ e)) = [] := by
        apply filter_empty_of_all_false
        intro q hq
        have hQLen : q.2.length = n := hTlLens q hq
        have hSep : 2 * e + 1 ≤ hammingDist cw q.2 := hHeadSep q hq
        have hFar : e < hammingDist q.2 rx :=
          hammingDist_triangle_separation cw q.2 rx e
            (hHdLen.trans hQLen.symm) (hHdLen.trans hRxLen.symm) hSep hNear
        exact decide_eq_false (fun hBoth => Nat.not_le_of_gt hFar hBoth.2)
      rw [hTlEmpty]
    · have hCwLen : cw.length = n := hTlLens (s, cw) hInTl
      have hSepHd : 2 * e + 1 ≤ hammingDist hd.2 cw := hHeadSep (s, cw) hInTl
      have hSepSym : 2 * e + 1 ≤ hammingDist cw hd.2 := by
        rw [hammingDist_symm]
        exact hSepHd
      have hFarHd : e < hammingDist hd.2 rx :=
        hammingDist_triangle_separation cw hd.2 rx e
          (hCwLen.trans hHdLen.symm) (hCwLen.trans hRxLen.symm) hSepSym hNear
      have hPredHd : decide (hd.2.length = rx.length ∧ hammingDist hd.2 rx ≤ e) = false :=
        decide_eq_false (fun hBoth => Nat.not_le_of_gt hFarHd hBoth.2)
      simp only [List.filter_cons, hPredHd, Bool.false_eq_true, ↓reduceIte]
      exact decodeBoundedGlitch_filter_singleton e n rx hRxLen tl s cw
        ⟨hTlLens, hTlPair⟩ hInTl hNear

private theorem decodeBoundedGlitch_sound {S : Type} (e n : Nat)
    (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool)
    (hSep : CodebookWellSeparated e n codebook)
    (hMem : (s, cw) ∈ codebook)
    (hRxLen : rx.length = n)
    (hNear : hammingDist cw rx ≤ e) :
    decodeBoundedGlitch codebook rx e = some s := by
  unfold decodeBoundedGlitch
  rw [decodeBoundedGlitch_filter_singleton e n rx hRxLen codebook s cw hSep hMem hNear]

private theorem noisyRecoveryProblem_solution_exists_and_unique {S : Type} (e n : Nat)
    (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool)
    (hSep : CodebookWellSeparated e n codebook)
    (hMem : (s, cw) ∈ codebook)
    (hRxLen : rx.length = n)
    (hNear : hammingDist cw rx ≤ e) :
    (∃ sol : Solution (noisyRecoveryProblem codebook rx).toProblem,
      sol.target = cw ∧
      sol.path.length = hammingDist cw rx ∧
      sol.path.execCost = hammingDist cw rx) ∧
    (∀ sol : Solution (noisyRecoveryProblem codebook rx).toProblem,
      sol.path.length ≤ e → sol.target = cw) := by
  have hCwLen : cw.length = n := hSep.1 (s, cw) hMem
  have hLenRxCw : rx.length = cw.length := hRxLen.trans hCwLen.symm
  constructor
  · have hDes : (noisyRecoveryProblem codebook rx).toProblem.desired cw = true := by
      show codebook.any (fun entry => decide (entry.2 = cw)) = true
      rw [List.any_eq_true]
      exact ⟨(s, cw), hMem, decide_eq_true rfl⟩
    refine ⟨⟨cw, buildBitRepairPath rx cw hLenRxCw, hDes⟩, rfl, ?_, ?_⟩
    · show (buildBitRepairPath rx cw hLenRxCw).length = hammingDist cw rx
      rw [buildBitRepairPath_length rx cw hLenRxCw, hammingDist_symm]
    · show (buildBitRepairPath rx cw hLenRxCw).execCost = hammingDist cw rx
      rw [buildBitRepairPath_execCost rx cw hLenRxCw, hammingDist_symm]
  · intro sol hLenLe
    have hDes : codebook.any (fun entry => decide (entry.2 = sol.target)) = true := sol.reachesDesired
    rw [List.any_eq_true] at hDes
    rcases hDes with ⟨entry, hEntryMem, hEntryEq⟩
    have hTargetEq : entry.2 = sol.target := of_decide_eq_true hEntryEq
    have hPathBound := noisyRecoveryPath_dist_le sol.path
    have hDistEntry : hammingDist entry.2 rx ≤ e := by
      rw [hTargetEq, hammingDist_symm]
      exact Nat.le_trans hPathBound.2 hLenLe
    have hEntryLen : entry.2.length = rx.length := (hSep.1 entry hEntryMem).trans hRxLen.symm
    have hFilterEq := decodeBoundedGlitch_filter_singleton e n rx hRxLen codebook s cw hSep hMem hNear
    have hInFilter :
        entry ∈ codebook.filter (fun p =>
          decide (p.2.length = rx.length ∧ hammingDist p.2 rx ≤ e)) := by
      rw [List.mem_filter]
      exact ⟨hEntryMem, decide_eq_true ⟨hEntryLen, hDistEntry⟩⟩
    rw [hFilterEq, List.mem_singleton] at hInFilter
    rw [← hTargetEq, hInFilter]

/-!
## 3. Exact Spohn Integer Glitch-vs-Shift Classifier & Consecutive-Mismatch Shield
-/

/-- Exact discrete three-way classification of consecutive transition mismatches:
    - `.consistent`: `0` mismatches,
    - `.transientGlitch`: `1 .. e` mismatches (absorbed without wiping the learned map),
    - `.persistentShift`: `≥ e + 1` consecutive mismatches (triggers `shift_reset`). -/
inductive SensorAnomalyKind where
  | consistent : SensorAnomalyKind
  | transientGlitch : SensorAnomalyKind
  | persistentShift : SensorAnomalyKind
  deriving DecidableEq

/-- Exact integer Spohn classifier separating consistent steps, transient glitches, and
    sustained regime shifts using only natural-number comparison against `e`. -/
def classifyGlitchOrShift (consecutiveMismatches e : Nat) : SensorAnomalyKind :=
  if consecutiveMismatches = 0 then .consistent
  else if consecutiveMismatches ≤ e then .transientGlitch
  else .persistentShift

/-- Stateful integer glitch shield tracking consecutive mismatches and total triggered shifts. -/
structure SpohnShieldState where
  consecutiveMismatches : Nat
  shiftsTriggered : Nat
  deriving DecidableEq

/-- Process one exact mismatch flag (`false` = matches model, `true` = contradicts model):
    - Matching observation resets `consecutiveMismatches` to `0`.
    - Mismatch increments `consecutiveMismatches`; only once it exceeds `e` does it trigger a
      persistent shift reset and reset the streak to `0`. -/
def spohnShieldStep (e : Nat) (st : SpohnShieldState) (isMismatch : Bool) : SpohnShieldState :=
  match isMismatch with
  | false => ⟨0, st.shiftsTriggered⟩
  | true =>
    let nextStreak := st.consecutiveMismatches + 1
    match classifyGlitchOrShift nextStreak e with
    | .persistentShift => ⟨0, st.shiftsTriggered + 1⟩
    | _ => ⟨nextStreak, st.shiftsTriggered⟩

/-- Fold a finite deterministic mismatch stream through `spohnShieldStep`. -/
def runSpohnShield (e : Nat) : SpohnShieldState → List Bool → SpohnShieldState
  | st, [] => st
  | st, flag :: rest => runSpohnShield e (spohnShieldStep e st flag) rest

private theorem classifyGlitchOrShift_zero (e : Nat) :
    classifyGlitchOrShift 0 e = .consistent := by
  rfl

private theorem classifyGlitchOrShift_transient (m e : Nat) (hPos : 1 ≤ m) (hLe : m ≤ e) :
    classifyGlitchOrShift m e = .transientGlitch := by
  unfold classifyGlitchOrShift
  have hNe : m ≠ 0 := by omega
  simp only [hNe, ↓reduceIte, hLe]

private theorem classifyGlitchOrShift_persistent (m e : Nat) (hGe : e + 1 ≤ m) :
    classifyGlitchOrShift m e = .persistentShift := by
  unfold classifyGlitchOrShift
  have hNe : m ≠ 0 := by omega
  have hNotLe : ¬ (m ≤ e) := by omega
  simp only [hNe, ↓reduceIte, hNotLe]

private theorem runSpohnShield_replicate_true_bounded (e : Nat) :
    ∀ (k streak resets : Nat),
      streak + k ≤ e →
      runSpohnShield e ⟨streak, resets⟩ (List.replicate k true) = ⟨streak + k, resets⟩
  | 0, streak, resets, _ => by
    simp [List.replicate, runSpohnShield]
  | k + 1, streak, resets, hBound => by
    simp only [List.replicate, runSpohnShield, spohnShieldStep]
    have hTrans : classifyGlitchOrShift (streak + 1) e = .transientGlitch :=
      classifyGlitchOrShift_transient (streak + 1) e (by omega) (by omega)
    rw [hTrans]
    have hRec := runSpohnShield_replicate_true_bounded e k (streak + 1) resets (by omega)
    rw [hRec]
    have hArith : streak + 1 + k = streak + (k + 1) := by omega
    rw [hArith]

private theorem runSpohnShield_burst_zero_shifts (e k : Nat) (hLe : k ≤ e) :
    (runSpohnShield e ⟨0, 0⟩ (List.replicate k true)).shiftsTriggered = 0 := by
  have h := runSpohnShield_replicate_true_bounded e k 0 0 (by omega)
  rw [h]

private theorem runSpohnShield_persistent_shift_triggers (e : Nat) :
    (runSpohnShield e ⟨0, 0⟩ (List.replicate (e + 1) true)).shiftsTriggered = 1 := by
  have hSplit : List.replicate (e + 1) true = List.replicate e true ++ [true] := by
    induction e with
    | zero => rfl
    | succ r ih =>
      simp only [List.replicate, List.cons_append]
      exact congrArg (true :: ·) ih
  have hAppend : ∀ (xs ys : List Bool) (st : SpohnShieldState),
      runSpohnShield e st (xs ++ ys) = runSpohnShield e (runSpohnShield e st xs) ys := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro ys st
      simp only [List.cons_append, runSpohnShield]
      exact ih ys (spohnShieldStep e st x)
  rw [hSplit, hAppend]
  have hPref := runSpohnShield_replicate_true_bounded e e 0 0 (by omega)
  rw [hPref]
  simp only [Nat.zero_add, runSpohnShield, spohnShieldStep]
  have hPers : classifyGlitchOrShift (e + 1) e = .persistentShift :=
    classifyGlitchOrShift_persistent (e + 1) e (Nat.le_refl (e + 1))
  rw [hPers]

/-!
## 4. Concrete Tight-Optimality Negative Control (`e + 1` Breakdown)
-/

/-- 3-bit repetition codeword for state `0` (`e = 1`, `d_H = 3 = 2 * 1 + 1`). -/
def repCodewordZero : List Bool := [false, false, false]

/-- 3-bit repetition codeword for state `1` (`e = 1`, `d_H = 3 = 2 * 1 + 1`). -/
def repCodewordOne : List Bool := [true, true, true]

/-- `e + 1 = 2`-bit corrupted readout of `repCodewordZero` that falls inside the radius-`1`
    decoding ball of the wrong codeword `repCodewordOne`. -/
def repCorruptedReadout : List Bool := [true, true, false]

/-!
## 5. Headline Theorem (`Link.bounded_glitch_majority_sensor_recovery`)
-/

/-- **Theorem (`Link.bounded_glitch_majority_sensor_recovery`)**:
    1. *Exact Hamming Geometry & Triangle Separation (`2e + 1` margin)*:
       `hammingDist` is symmetric, obeys identity of indiscernibles and the triangle
       inequality on equal-length observation vectors, and whenever two equal-length
       codewords satisfy `2 * e + 1 ≤ hammingDist cw1 cw2`, any readout `rx` within
       `hammingDist cw1 rx ≤ e` strictly satisfies `e < hammingDist cw2 rx`.
    2. *Unique Sound Recovery & Scale-Invariant `DetProblem` / `Solution` Equivalence*:
       For every well-separated codebook (`CodebookWellSeparated e n codebook`), every
       entry `(s, cw) ∈ codebook`, and every `≤ e`-bit fault pattern `rx` of length `n`:
       - `decodeBoundedGlitch codebook rx e = some s` (exact zero-error decoding),
       - `noisyRecoveryProblem codebook rx` has an explicit `Link.Solution` reaching `cw`
         in exact length and execution cost `hammingDist cw rx ≤ e`, and
       - EVERY `Link.Solution` of `noisyRecoveryProblem codebook rx` of length `≤ e` ends at
         `cw` uniquely (so one generic shortest-path `DetProblem` solver suffices with zero
         special-case error-correction solver logic).
    3. *Glitch Absorption vs. Persistent Shift Separation*:
       `classifyGlitchOrShift` maps `0` to `.consistent`, every transient burst `1 ≤ m ≤ e`
       to `.transientGlitch`, and every sustained run `m ≥ e + 1` to `.persistentShift`;
       moreover `runSpohnShield` incurs `0` shift resets on every transient burst of length
       `k ≤ e` and triggers `1` shift reset on a sustained run of `e + 1` mismatches.
    4. *Non-Vacuity & Tight Optimality Negative Control (`e + 1` Breakdown)*:
       The concrete 3-bit repetition codebook `[(0, [false, false, false]), (1, [true, true, true])]`
       explicitly satisfies `CodebookWellSeparated 1 3` (`e = 1`, `d_H = 3 = 2 * 1 + 1`,
       witnessing non-vacuity of Part 2), while the `2`-bit corrupted readout `[true, true, false]`
       has distance `2` from `cw0` and distance `1 ≤ 1` from `cw1`, causing
       `decodeBoundedGlitch` to return `some 1` (`1 ≠ 0`) and yielding a `1`-step `Solution`
       to `cw1` in `noisyRecoveryProblem`, proving the `2 * e + 1` bound is tight. -/
theorem bounded_glitch_majority_sensor_recovery :
    ((∀ a b : List Bool, hammingDist a b = hammingDist b a) ∧
     (∀ a b : List Bool, a.length = b.length → (hammingDist a b = 0 ↔ a = b)) ∧
     (∀ a b c : List Bool, a.length = b.length → b.length = c.length →
       hammingDist a c ≤ hammingDist a b + hammingDist b c) ∧
     (∀ cw1 cw2 rx : List Bool, ∀ e : Nat,
       cw1.length = cw2.length →
       cw1.length = rx.length →
       2 * e + 1 ≤ hammingDist cw1 cw2 →
       hammingDist cw1 rx ≤ e →
       e < hammingDist cw2 rx)) ∧
    (∀ (S : Type) (e n : Nat) (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool),
      CodebookWellSeparated e n codebook →
      (s, cw) ∈ codebook →
      rx.length = n →
      hammingDist cw rx ≤ e →
      decodeBoundedGlitch codebook rx e = some s ∧
      (∃ sol : Solution (noisyRecoveryProblem codebook rx).toProblem,
        sol.target = cw ∧
        sol.path.length = hammingDist cw rx ∧
        sol.path.execCost = hammingDist cw rx) ∧
      (∀ sol : Solution (noisyRecoveryProblem codebook rx).toProblem,
        sol.path.length ≤ e → sol.target = cw)) ∧
    ((∀ e : Nat, classifyGlitchOrShift 0 e = .consistent) ∧
     (∀ m e : Nat, 1 ≤ m → m ≤ e → classifyGlitchOrShift m e = .transientGlitch) ∧
     (∀ m e : Nat, e + 1 ≤ m → classifyGlitchOrShift m e = .persistentShift) ∧
     (∀ e k : Nat, k ≤ e → (runSpohnShield e ⟨0, 0⟩ (List.replicate k true)).shiftsTriggered = 0) ∧
     (∀ e : Nat, (runSpohnShield e ⟨0, 0⟩ (List.replicate (e + 1) true)).shiftsTriggered = 1)) ∧
    (CodebookWellSeparated 1 3 [(0, repCodewordZero), (1, repCodewordOne)] ∧
     hammingDist repCodewordZero repCodewordOne = 3 ∧
     hammingDist repCodewordZero repCorruptedReadout = 2 ∧
     hammingDist repCodewordOne repCorruptedReadout = 1 ∧
     decodeBoundedGlitch [(0, repCodewordZero), (1, repCodewordOne)] repCorruptedReadout 1 = some 1 ∧
     (∃ sol : Solution (noisyRecoveryProblem [(0, repCodewordZero), (1, repCodewordOne)] repCorruptedReadout).toProblem,
       sol.target = repCodewordOne ∧ sol.path.length = 1)) := by
  have hRepWellSep : CodebookWellSeparated 1 3 [(0, repCodewordZero), (1, repCodewordOne)] := by
    refine ⟨?_, ?_⟩
    · intro entry hMem
      rcases List.mem_cons.1 hMem with rfl | hTl
      · rfl
      · rcases List.mem_cons.1 hTl with rfl | hNil
        · rfl
        · cases hNil
    · exact List.Pairwise.cons
        (fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hNil
          · exact Nat.le_refl 3
          · cases hNil)
        (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
  refine ⟨⟨hammingDist_symm, hammingDist_eq_zero_iff, hammingDist_triangle,
           fun cw1 cw2 rx e h12 h1r hSep hNear =>
             hammingDist_triangle_separation cw1 cw2 rx e h12 h1r hSep hNear⟩,
          fun S e n codebook s cw rx hSep hMem hRxLen hNear =>
            let hProb := noisyRecoveryProblem_solution_exists_and_unique e n codebook s cw rx hSep hMem hRxLen hNear
            ⟨decodeBoundedGlitch_sound e n codebook s cw rx hSep hMem hRxLen hNear, hProb.1, hProb.2⟩,
          ⟨classifyGlitchOrShift_zero,
           classifyGlitchOrShift_transient,
           classifyGlitchOrShift_persistent,
           runSpohnShield_burst_zero_shifts,
           runSpohnShield_persistent_shift_triggers⟩,
          ⟨hRepWellSep, rfl, rfl, rfl, rfl, ?_⟩⟩
  have hDesOne : (noisyRecoveryProblem [(0, repCodewordZero), (1, repCodewordOne)] repCorruptedReadout).toProblem.desired repCodewordOne = true := by
    decide
  exact ⟨⟨repCodewordOne, buildBitRepairPath repCorruptedReadout repCodewordOne rfl, hDesOne⟩, rfl, rfl⟩

end Link
