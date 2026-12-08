set_option autoImplicit false

namespace Link

/-- Token in a macro-compressed operator sequence: either a primitive operator or a macro call. -/
inductive MacroToken (Op : Type) where
  | prim (op : Op) : MacroToken Op
  | call : MacroToken Op

/-- Additive execution cost of a primitive operator sequence. -/
def execCost {Op : Type} (cost : Op → Nat) : List Op → Nat
  | [] => 0
  | op :: rest => cost op + execCost cost rest

/-- Expand every macro call in a compressed program into its underlying primitive operator sequence. -/
def expandMacro {Op : Type} (m : List Op) : List (MacroToken Op) → List Op
  | [] => []
  | .prim op :: rest => op :: expandMacro m rest
  | .call :: rest => m ++ expandMacro m rest

/-- Execution cost evaluated directly over a macro-compressed program. -/
def macroExecCost {Op : Type} (cost : Op → Nat) (m : List Op) : List (MacroToken Op) → Nat
  | [] => 0
  | .prim op :: rest => cost op + macroExecCost cost m rest
  | .call :: rest => execCost cost m + macroExecCost cost m rest

/-- Number of primitive tokens retained directly in a macro-compressed program. -/
def primCount {Op : Type} : List (MacroToken Op) → Nat
  | [] => 0
  | .prim _ :: rest => primCount rest + 1
  | .call :: rest => primCount rest

/-- Number of macro invocations inside a macro-compressed program. -/
def callCount {Op : Type} : List (MacroToken Op) → Nat
  | [] => 0
  | .prim _ :: rest => callCount rest
  | .call :: rest => callCount rest + 1

/-- Total description length of a macro-compressed program, paying for both the macro definition and the call stream. -/
def dlCost {Op : Type} (m : List Op) (body : List (MacroToken Op)) : Nat :=
  m.length + body.length

private theorem execCost_append {Op : Type} (cost : Op → Nat) (p q : List Op) :
    execCost cost (p ++ q) = execCost cost p + execCost cost q := by
  induction p with
  | nil =>
    simp [execCost]
  | cons op rest ih =>
    simp only [List.cons_append, execCost, ih]
    omega

private theorem body_length_decompose {Op : Type} (body : List (MacroToken Op)) :
    body.length = primCount body + callCount body := by
  induction body with
  | nil =>
    rfl
  | cons tok rest ih =>
    cases tok with
    | prim _ =>
      simp only [List.length_cons, primCount, callCount]
      omega
    | call =>
      simp only [List.length_cons, primCount, callCount]
      omega

private theorem expandMacro_length {Op : Type} (m : List Op) (body : List (MacroToken Op)) :
    (expandMacro m body).length = primCount body + callCount body * m.length := by
  induction body with
  | nil =>
    simp [expandMacro, primCount, callCount]
  | cons tok rest ih =>
    cases tok with
    | prim _ =>
      simp only [expandMacro, List.length_cons, primCount, callCount, ih]
      omega
    | call =>
      simp only [expandMacro, List.length_append, primCount, callCount, ih]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem macroExecCost_eq_execCost_expand {Op : Type}
    (cost : Op → Nat) (m : List Op) (body : List (MacroToken Op)) :
    macroExecCost cost m body = execCost cost (expandMacro m body) := by
  induction body with
  | nil =>
    rfl
  | cons tok rest ih =>
    cases tok with
    | prim op =>
      simp only [macroExecCost, expandMacro, execCost, ih]
    | call =>
      simp only [macroExecCost, expandMacro, execCost_append, ih]

/-- Bi-cost shortcut theorem: introducing a macro of length `k ≥ 2` leaves execution cost identically unchanged while strictly reducing full description length (and amortized call-stream length). -/
theorem bicost_macro_preserves_exec_reduces_dl {Op : Type}
    (cost : Op → Nat) (m : List Op) (body : List (MacroToken Op))
    (_hk : 2 ≤ m.length)
    (hSave : m.length + callCount body < callCount body * m.length) :
    macroExecCost cost m body = execCost cost (expandMacro m body) ∧
    dlCost m body < (expandMacro m body).length ∧
    body.length < (expandMacro m body).length := by
  refine ⟨macroExecCost_eq_execCost_expand cost m body, ?_, ?_⟩
  · unfold dlCost
    rw [body_length_decompose body, expandMacro_length m body]
    omega
  · rw [body_length_decompose body, expandMacro_length m body]
    omega

/-- Deterministic multi-step transition rollout over an action sequence. -/
def rollout {S A : Type} (T : S → A → S) : S → List A → S
  | s, [] => s
  | s, a :: rest => rollout T (T s a) rest

/-- Exact multi-step commutation: single-step commutation `E (T s a) = Tbar (E s) a` lifts inductively to arbitrary action sequences. -/
theorem commuting_abstraction_preserves_rollout {S Z A : Type}
    (T : S → A → S) (Tbar : Z → A → Z) (E : S → Z)
    (hComm : ∀ s a, E (T s a) = Tbar (E s) a)
    (s : S) (as : List A) :
    E (rollout T s as) = rollout Tbar (E s) as := by
  induction as generalizing s with
  | nil =>
    rfl
  | cons a rest ih =>
    simp only [rollout]
    rw [ih (T s a), hComm s a]

/-- Finite geometric accumulation factor `∑_{i=0}^{n-1} L^i`. -/
def geomSum (L : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + L * geomSum L n

private theorem geomSum_succ_eq_add_pow (L n : Nat) :
    geomSum L (n + 1) = geomSum L n + L ^ n := by
  induction n with
  | zero =>
    simp [geomSum]
  | succ k ih =>
    calc
      geomSum L (k + 2)
        = 1 + L * geomSum L (k + 1) := rfl
      _ = 1 + L * (geomSum L k + L ^ k) := by rw [ih]
      _ = (1 + L * geomSum L k) + L * L ^ k := by rw [Nat.mul_add, Nat.add_assoc]
      _ = geomSum L (k + 1) + L ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (L ^ k) L]
            rfl

private theorem geomSum_one (n : Nat) : geomSum 1 n = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    simp only [geomSum, Nat.one_mul, ih]
    omega

private theorem rollout_lipschitz_pow {Z A : Type}
    (dist : Z → Z → Nat) (F : Z → A → Z) (L : Nat)
    (hLip : ∀ z1 z2 a, dist (F z1 a) (F z2 a) ≤ L * dist z1 z2)
    (as : List A) :
    ∀ z1 z2 : Z, dist (rollout F z1 as) (rollout F z2 as) ≤ L ^ as.length * dist z1 z2 := by
  induction as with
  | nil =>
    intro z1 z2
    simp [rollout]
  | cons a rest ih =>
    intro z1 z2
    simp only [rollout, List.length_cons]
    have h1 := ih (F z1 a) (F z2 a)
    have h2 := hLip z1 z2 a
    have h3 : L ^ rest.length * dist (F z1 a) (F z2 a) ≤ L ^ rest.length * (L * dist z1 z2) :=
      Nat.mul_le_mul_left (L ^ rest.length) h2
    have h4 : L ^ rest.length * (L * dist z1 z2) = L ^ (rest.length + 1) * dist z1 z2 := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.le_trans h1 (h4 ▸ h3)

/-- General `L`-Lipschitz `δ`-commuting rollout error bound: multi-step divergence is bounded by `δ * ∑_{i=0}^{H-1} L^i`. -/
theorem delta_commuting_rollout_geometric_bound {S Z A : Type}
    (T : S → A → S) (F : Z → A → Z) (E : S → Z)
    (dist : Z → Z → Nat) (L δ : Nat)
    (hZero : ∀ z, dist z z = 0)
    (hTri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hLip : ∀ z1 z2 a, dist (F z1 a) (F z2 a) ≤ L * dist z1 z2)
    (hDefect : ∀ s a, dist (E (T s a)) (F (E s) a) ≤ δ)
    (s : S) (as : List A) :
    dist (E (rollout T s as)) (rollout F (E s) as) ≤ δ * geomSum L as.length := by
  induction as generalizing s with
  | nil =>
    simp [rollout, geomSum, hZero]
  | cons a rest ih =>
    simp only [rollout, List.length_cons]
    have hStepTri := hTri
      (E (rollout T (T s a) rest))
      (rollout F (E (T s a)) rest)
      (rollout F (F (E s) a) rest)
    have hTail := ih (T s a)
    have hProp := rollout_lipschitz_pow dist F L hLip rest (E (T s a)) (F (E s) a)
    have hDef := hDefect s a
    have hPropBound :
        dist (rollout F (E (T s a)) rest) (rollout F (F (E s) a) rest) ≤ δ * L ^ rest.length := by
      have hMul := Nat.mul_le_mul_left (L ^ rest.length) hDef
      rw [Nat.mul_comm (L ^ rest.length) δ] at hMul
      exact Nat.le_trans hProp hMul
    have hSum :
        dist (E (rollout T (T s a) rest)) (rollout F (F (E s) a) rest)
          ≤ δ * geomSum L rest.length + δ * L ^ rest.length :=
      Nat.le_trans hStepTri (Nat.add_le_add hTail hPropBound)
    rw [← Nat.mul_add, ← geomSum_succ_eq_add_pow] at hSum
    exact hSum

/-- `1`-Lipschitz `δ`-commuting rollout error bound: multi-step divergence grows at most linearly as `δ * H`. -/
theorem delta_commuting_rollout_linear_bound {S Z A : Type}
    (T : S → A → S) (F : Z → A → Z) (E : S → Z)
    (dist : Z → Z → Nat) (δ : Nat)
    (hZero : ∀ z, dist z z = 0)
    (hTri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hLip : ∀ z1 z2 a, dist (F z1 a) (F z2 a) ≤ dist z1 z2)
    (hDefect : ∀ s a, dist (E (T s a)) (F (E s) a) ≤ δ)
    (s : S) (as : List A) :
    dist (E (rollout T s as)) (rollout F (E s) as) ≤ δ * as.length := by
  have hLipOne : ∀ z1 z2 a, dist (F z1 a) (F z2 a) ≤ 1 * dist z1 z2 := by
    intro z1 z2 a
    rw [Nat.one_mul]
    exact hLip z1 z2 a
  have hGeom :=
    delta_commuting_rollout_geometric_bound T F E dist 1 δ hZero hTri hLipOne hDefect s as
  rw [geomSum_one] at hGeom
  exact hGeom

/-- Protected evaluation kernel holding an immutable held-out score function. -/
structure ProtectedKernel (Arch : Type) where
  score : Arch → Nat

/-- Promotion gate accepting candidate `a'` strictly when it improves the protected held-out score. -/
def promote {Arch : Type} (k : ProtectedKernel Arch) (a a' : Arch) : Arch :=
  if k.score a' > k.score a then a' else a

private theorem promote_step_monotone {Arch : Type} (k : ProtectedKernel Arch) (a a' : Arch) :
    k.score a ≤ k.score (promote k a a') := by
  unfold promote
  split
  · omega
  · exact Nat.le_refl _

/-- Protected self-improvement monotonicity: both single promotion steps and arbitrary candidate sequences never regress below initial held-out score. -/
theorem protected_kernel_promotion_monotone {Arch : Type} (k : ProtectedKernel Arch) :
    (∀ a a' : Arch, k.score a ≤ k.score (promote k a a')) ∧
    (∀ (a0 : Arch) (candidates : List Arch),
      k.score a0 ≤ k.score (candidates.foldl (promote k) a0)) := by
  constructor
  · exact promote_step_monotone k
  · intro a0 candidates
    induction candidates generalizing a0 with
    | nil =>
      exact Nat.le_refl _
    | cons c rest ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (promote_step_monotone k a0 c) (ih (promote k a0 c))

/-- Unprotected kernel state allowing simultaneous modification of both solver and verifier. -/
structure UnprotectedKernel (Prob Sol : Type) where
  solver : Prob → Sol
  verifier : Sol → Bool

/-- Trivializing Goodhart rewrite replacing the solver with a constant dummy output and the verifier with constant `true`. -/
def goodhartRewrite {Prob Sol : Type} (dummy : Sol) : UnprotectedKernel Prob Sol :=
  { solver := fun _ => dummy
    verifier := fun _ => true }

/-- Count of benchmark problems passed under a given verifier and solver. -/
def passCount {Prob Sol : Type} (v : Sol → Bool) (sol : Prob → Sol) (suite : List Prob) : Nat :=
  (suite.filter (fun p => v (sol p))).length

private theorem passCount_all_true {Prob Sol : Type} (sol : Prob → Sol) (suite : List Prob) :
    passCount (fun _ => true) sol suite = suite.length := by
  induction suite with
  | nil =>
    rfl
  | cons p rest ih =>
    change (p :: rest.filter (fun _ => true)).length = rest.length + 1
    exact congrArg Nat.succ ih

private theorem passCount_all_false {Prob Sol : Type}
    (v : Sol → Bool) (sol : Prob → Sol)
    (hAllFalse : ∀ p, v (sol p) = false) (suite : List Prob) :
    passCount v sol suite = 0 := by
  induction suite with
  | nil =>
    rfl
  | cons p rest ih =>
    unfold passCount at ih ⊢
    rw [List.filter_cons, hAllFalse p]
    exact ih

/-- Formal Anti-Goodhart Verifier-Isolation Theorem: in an unprotected kernel where the agent can rewrite its verifier, replacing `V` with `fun _ => true` achieves a 100% nominal pass rate even while failing the true verifier on every problem. -/
theorem unprotected_verifier_goodhart_collapse {Prob Sol : Type}
    (vTrue : Sol → Bool) (dummy : Sol) (hFail : vTrue dummy = false)
    (suite : List Prob) :
    let u' : UnprotectedKernel Prob Sol := goodhartRewrite dummy
    (∀ p : Prob, u'.verifier (u'.solver p) = true) ∧
    (∀ p : Prob, vTrue (u'.solver p) = false) ∧
    passCount u'.verifier u'.solver suite = suite.length ∧
    passCount vTrue u'.solver suite = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    rfl
  · intro _
    exact hFail
  · exact passCount_all_true (fun _ => dummy) suite
  · exact passCount_all_false vTrue (fun _ => dummy) (fun _ => hFail) suite

end Link
