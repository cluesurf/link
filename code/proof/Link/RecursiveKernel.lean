set_option autoImplicit false

namespace Link

/-!
## 1. Bi-Cost Single Macro and Acyclic Multi-Macro DAG Libraries with Kraft Tax
-/

/-- Token in a single-macro compressed operator sequence: either a primitive operator or a macro call. -/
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

/-- Bi-cost shortcut theorem: introducing a macro leaves execution cost identically unchanged while strictly reducing full description length (and amortized call-stream length) whenever `m.length + callCount body < callCount body * m.length`. -/
theorem bicost_macro_preserves_exec_reduces_dl {Op : Type}
    (cost : Op → Nat) (m : List Op) (body : List (MacroToken Op))
    (hSave : m.length + callCount body < callCount body * m.length) :
    macroExecCost cost m body = execCost cost (expandMacro m body) ∧
    dlCost m body < (expandMacro m body).length ∧
    body.length < (expandMacro m body).length ∧
    2 ≤ m.length ∧
    2 ≤ callCount body := by
  refine ⟨macroExecCost_eq_execCost_expand cost m body, ?_, ?_, ?_, ?_⟩
  · unfold dlCost
    rw [body_length_decompose body, expandMacro_length m body]
    omega
  · rw [body_length_decompose body, expandMacro_length m body]
    omega
  · cases hm : m.length with
    | zero =>
      rw [hm, Nat.mul_zero] at hSave
      exact False.elim (Nat.not_lt_zero _ hSave)
    | succ k =>
      cases k with
      | zero =>
        rw [hm, Nat.mul_one] at hSave
        omega
      | succ j =>
        exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))
  · cases hc : callCount body with
    | zero =>
      rw [hc, Nat.zero_mul] at hSave
      exact False.elim (Nat.not_lt_zero _ hSave)
    | succ k =>
      cases k with
      | zero =>
        rw [hc, Nat.one_mul] at hSave
        omega
      | succ j =>
        exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))

/-- Token in a structurally acyclic multi-macro DAG library of size `n`: calls may reference only indices in `Fin n`. -/
inductive DagToken (Op : Type) (n : Nat) where
  | prim (op : Op) : DagToken Op n
  | call (idx : Fin n) : DagToken Op n

/-- Structurally acyclic multi-macro DAG library: entry `n` may invoke only primitive operators or strictly earlier macros `0 .. n - 1`. -/
inductive AcyclicMacroLib (Op : Type) : Nat → Type where
  | empty : AcyclicMacroLib Op 0
  | snoc {n : Nat} (lib : AcyclicMacroLib Op n) (body : List (DagToken Op n)) :
      AcyclicMacroLib Op (n + 1)

/-- Expand a DAG token list using a resolved macro-expansion lookup table. -/
def expandTokensWith {Op : Type} {n : Nat} (lookup : Fin n → List Op) :
    List (DagToken Op n) → List Op
  | [] => []
  | .prim op :: rest => op :: expandTokensWith lookup rest
  | .call idx :: rest => lookup idx ++ expandTokensWith lookup rest

/-- Expand macro `idx` in an acyclic macro library into its primitive operator sequence. -/
def expandDagMacro {Op : Type} : {n : Nat} → AcyclicMacroLib Op n → Fin n → List Op
  | 0, .empty, idx => nomatch idx
  | n + 1, .snoc prev body, ⟨k, _⟩ =>
    if hLt : k < n then
      expandDagMacro prev ⟨k, hLt⟩
    else
      expandTokensWith (expandDagMacro prev) body

/-- Expand a DAG program against an acyclic macro library into a flat primitive operator sequence. -/
def expandDagProg {Op : Type} {n : Nat} (lib : AcyclicMacroLib Op n)
    (prog : List (DagToken Op n)) : List Op :=
  expandTokensWith (expandDagMacro lib) prog

/-- Evaluate additive execution cost of a DAG token list using cached per-macro costs. -/
def dagTokensExecCost {Op : Type} {n : Nat} (cost : Op → Nat) (lookupCost : Fin n → Nat) :
    List (DagToken Op n) → Nat
  | [] => 0
  | .prim op :: rest => cost op + dagTokensExecCost cost lookupCost rest
  | .call idx :: rest => lookupCost idx + dagTokensExecCost cost lookupCost rest

/-- Direct cached execution cost of macro `idx` in an acyclic macro library. -/
def dagMacroExecCost {Op : Type} (cost : Op → Nat) :
    {n : Nat} → AcyclicMacroLib Op n → Fin n → Nat
  | 0, .empty, idx => nomatch idx
  | n + 1, .snoc prev body, ⟨k, _⟩ =>
    if hLt : k < n then
      dagMacroExecCost cost prev ⟨k, hLt⟩
    else
      dagTokensExecCost cost (dagMacroExecCost cost prev) body

/-- Direct cached execution cost of a DAG program over an acyclic multi-macro library. -/
def dagProgExecCost {Op : Type} {n : Nat} (cost : Op → Nat) (lib : AcyclicMacroLib Op n)
    (prog : List (DagToken Op n)) : Nat :=
  dagTokensExecCost cost (dagMacroExecCost cost lib) prog

private theorem dagTokensExecCost_sound {Op : Type} {n : Nat}
    (cost : Op → Nat) (lookup : Fin n → List Op) (lookupCost : Fin n → Nat)
    (hMatch : ∀ idx : Fin n, lookupCost idx = execCost cost (lookup idx))
    (prog : List (DagToken Op n)) :
    dagTokensExecCost cost lookupCost prog = execCost cost (expandTokensWith lookup prog) := by
  induction prog with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | prim op =>
      show cost op + dagTokensExecCost cost lookupCost rest =
        cost op + execCost cost (expandTokensWith lookup rest)
      rw [ih]
    | call idx =>
      show lookupCost idx + dagTokensExecCost cost lookupCost rest =
        execCost cost (lookup idx ++ expandTokensWith lookup rest)
      rw [execCost_append, hMatch idx, ih]

private theorem dagMacroExecCost_sound {Op : Type} (cost : Op → Nat) :
    ∀ {n : Nat} (lib : AcyclicMacroLib Op n) (idx : Fin n),
      dagMacroExecCost cost lib idx = execCost cost (expandDagMacro lib idx) := by
  intro n lib
  induction lib with
  | empty =>
    intro idx
    exact nomatch idx
  | @snoc n prev body ih =>
    intro ⟨k, _⟩
    simp only [dagMacroExecCost, expandDagMacro]
    by_cases hLt : k < n
    · simp only [hLt, ↓reduceDIte]
      exact ih ⟨k, hLt⟩
    · simp only [hLt, ↓reduceDIte]
      exact dagTokensExecCost_sound cost (expandDagMacro prev) (dagMacroExecCost cost prev) ih body

/-- Binary prefix-free code tree for exact integer Kraft inequality verification. -/
inductive BinCodeTree where
  | empty : BinCodeTree
  | leaf : BinCodeTree
  | node (left right : BinCodeTree) : BinCodeTree

/-- Maximum leaf depth of a binary prefix-free code tree. -/
def BinCodeTree.depth : BinCodeTree → Nat
  | .empty => 0
  | .leaf => 0
  | .node l r => Nat.max l.depth r.depth + 1

/-- Exact integer scaled Kraft sum `∑_{leaf d} 2^(maxD - d)` for a binary prefix tree. -/
def kraftScaledSum : Nat → BinCodeTree → Nat
  | _, .empty => 0
  | maxD, .leaf => 2 ^ maxD
  | 0, .node _ _ => 0
  | maxD + 1, .node l r => kraftScaledSum maxD l + kraftScaledSum maxD r

private theorem kraftScaledSum_le_pow (maxD : Nat) (t : BinCodeTree) :
    kraftScaledSum maxD t ≤ 2 ^ maxD := by
  induction maxD generalizing t with
  | zero =>
    cases t with
    | empty => exact Nat.zero_le _
    | leaf => exact Nat.le_refl 1
    | node _ _ => exact Nat.zero_le _
  | succ d ih =>
    cases t with
    | empty => exact Nat.zero_le _
    | leaf => exact Nat.le_refl _
    | node l r =>
      have hl := ih l
      have hr := ih r
      have hSum : kraftScaledSum d l + kraftScaledSum d r ≤ 2 ^ d + 2 ^ d :=
        Nat.add_le_add hl hr
      have hPow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      exact hPow ▸ hSum

/-- Acyclic multi-macro DAG bi-cost invariance, exact Kraft alphabet-bloat compression condition, and binary prefix-tree Kraft inequality. -/
theorem acyclic_macro_dag_bicost_and_kraft {Op : Type} {n : Nat}
    (cost : Op → Nat) (lib : AcyclicMacroLib Op n) (prog : List (DagToken Op n))
    (primBits libBits defBits : Nat) (hBloat : primBits ≤ libBits)
    (hLen : prog.length ≤ (expandDagProg lib prog).length)
    (codeTree : BinCodeTree) (maxD : Nat) :
    let flatLen := (expandDagProg lib prog).length
    let bloat := libBits - primBits
    dagProgExecCost cost lib prog = execCost cost (expandDagProg lib prog) ∧
    (defBits + prog.length * libBits < flatLen * primBits ↔
      defBits + prog.length * bloat < (flatLen - prog.length) * primBits) ∧
    kraftScaledSum maxD codeTree ≤ 2 ^ maxD := by
  dsimp only
  refine ⟨dagTokensExecCost_sound cost (expandDagMacro lib) (dagMacroExecCost cost lib) (dagMacroExecCost_sound cost lib) prog, ?_, kraftScaledSum_le_pow maxD codeTree⟩
  have hLibEq : libBits = (libBits - primBits) + primBits :=
    (Nat.sub_add_cancel hBloat).symm
  have hFlatEq : (expandDagProg lib prog).length =
      ((expandDagProg lib prog).length - prog.length) + prog.length :=
    (Nat.sub_add_cancel hLen).symm
  have hL : defBits + prog.length * libBits =
      (defBits + prog.length * (libBits - primBits)) + prog.length * primBits := by
    conv => lhs; rw [hLibEq, Nat.mul_add]
    rw [Nat.add_assoc]
  have hR : (expandDagProg lib prog).length * primBits =
      ((expandDagProg lib prog).length - prog.length) * primBits + prog.length * primBits := by
    conv => lhs; rw [hFlatEq, Nat.add_mul]
  rw [hL, hR]
  exact ⟨Nat.lt_of_add_lt_add_right, fun hlt => Nat.add_lt_add_right hlt _⟩

/-!
## 2. Multi-Step Commutation, Rational Contraction Gronwall, and Discrete Contraction Impossibility
-/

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

private theorem nat_pow_le_pow_left {p q : Nat} (h : p ≤ q) : ∀ k : Nat, p ^ k ≤ q ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem nat_pow_pos {q : Nat} (hq : 0 < q) : ∀ k : Nat, 0 < q ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (nat_pow_pos hq k) hq

private theorem rollout_rational_contraction_pow {Z A : Type}
    (dist : Z → Z → Nat) (F : Z → A → Z) (p q : Nat)
    (hLip : ∀ z1 z2 a, q * dist (F z1 a) (F z2 a) ≤ p * dist z1 z2)
    (as : List A) :
    ∀ z1 z2 : Z, q ^ as.length * dist (rollout F z1 as) (rollout F z2 as) ≤
      p ^ as.length * dist z1 z2 := by
  induction as with
  | nil =>
    intro z1 z2
    simp [rollout]
  | cons a rest ih =>
    intro z1 z2
    simp only [rollout, List.length_cons]
    have h1 := ih (F z1 a) (F z2 a)
    have h2 := hLip z1 z2 a
    have hStep1 : q * (q ^ rest.length * dist (rollout F (F z1 a) rest) (rollout F (F z2 a) rest)) ≤
        q * (p ^ rest.length * dist (F z1 a) (F z2 a)) :=
      Nat.mul_le_mul_left q h1
    have hStep2 : q * (p ^ rest.length * dist (F z1 a) (F z2 a)) =
        p ^ rest.length * (q * dist (F z1 a) (F z2 a)) := by
      rw [Nat.mul_left_comm]
    have hStep3 : p ^ rest.length * (q * dist (F z1 a) (F z2 a)) ≤
        p ^ rest.length * (p * dist z1 z2) :=
      Nat.mul_le_mul_left (p ^ rest.length) h2
    have hLHS : q * (q ^ rest.length * dist (rollout F (F z1 a) rest) (rollout F (F z2 a) rest)) =
        q ^ (rest.length + 1) * dist (rollout F (F z1 a) rest) (rollout F (F z2 a) rest) := by
      rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (q ^ rest.length) q]
    have hRHS : p ^ rest.length * (p * dist z1 z2) = p ^ (rest.length + 1) * dist z1 z2 := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    rw [hLHS] at hStep1
    rw [hStep2] at hStep1
    rw [hRHS] at hStep3
    exact Nat.le_trans hStep1 hStep3

private theorem geom_diff_telescope (p q k : Nat) (hpq : p ≤ q) :
    q * (q ^ k - p ^ k) + (q - p) * p ^ k = q ^ (k + 1) - p ^ (k + 1) := by
  have hPowLe : p ^ k ≤ q ^ k := nat_pow_le_pow_left hpq k
  have h1 : q * (q ^ k - p ^ k) = q * q ^ k - q * p ^ k := Nat.mul_sub_left_distrib q (q ^ k) (p ^ k)
  have h2 : (q - p) * p ^ k = q * p ^ k - p * p ^ k := Nat.mul_sub_right_distrib q p (p ^ k)
  have hP1 : p * p ^ k ≤ q * p ^ k := Nat.mul_le_mul_right (p ^ k) hpq
  have hQ1 : q * p ^ k ≤ q * q ^ k := Nat.mul_le_mul_left q hPowLe
  rw [h1, h2]
  have hCancel : (q * q ^ k - q * p ^ k) + (q * p ^ k - p * p ^ k) = q * q ^ k - p * p ^ k := by
    omega
  rw [hCancel, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (q ^ k) q, Nat.mul_comm (p ^ k) p]

/-- Exact integer cross-multiplied rational contraction Gronwall bound (`0 ≤ p < q`, zero floats): proves both the exact finite-horizon geometric decay `q^H * e_H * (q - p) ≤ δ * q * (q^H - p^H)` and the uniform horizon-independent ceiling `e_H * (q - p) ≤ δ * q` for every horizon `H`. -/
theorem rational_contraction_rollout_bound {S Z A : Type}
    (T : S → A → S) (F : Z → A → Z) (E : S → Z)
    (dist : Z → Z → Nat) (p q δ : Nat)
    (hpq : p < q)
    (hZero : ∀ z, dist z z = 0)
    (hTri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hContract : ∀ z1 z2 a, q * dist (F z1 a) (F z2 a) ≤ p * dist z1 z2)
    (hDefect : ∀ s a, dist (E (T s a)) (F (E s) a) ≤ δ)
    (s : S) (as : List A) :
    let eH := dist (E (rollout T s as)) (rollout F (E s) as)
    q ^ as.length * eH * (q - p) ≤ δ * q * (q ^ as.length - p ^ as.length) ∧
    eH * (q - p) ≤ δ * q := by
  have hpqLe : p ≤ q := Nat.le_of_lt hpq
  have hqPos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le p) hpq
  have hFinite :
      ∀ (as' : List A) (s' : S),
        q ^ as'.length * dist (E (rollout T s' as')) (rollout F (E s') as') * (q - p) ≤
          δ * q * (q ^ as'.length - p ^ as'.length) := by
    intro as'
    induction as' with
    | nil =>
      intro s'
      simp [rollout, hZero]
    | cons a rest ih =>
      intro s'
      simp only [rollout, List.length_cons]
      have hStepTri := hTri
        (E (rollout T (T s' a) rest))
        (rollout F (E (T s' a)) rest)
        (rollout F (F (E s') a) rest)
      have hTail := ih (T s' a)
      have hProp := rollout_rational_contraction_pow dist F p q hContract rest (E (T s' a)) (F (E s') a)
      have hDef := hDefect s' a
      have hPropD :
          q ^ rest.length * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest) ≤
            p ^ rest.length * δ :=
        Nat.le_trans hProp (Nat.mul_le_mul_left (p ^ rest.length) hDef)
      have hTerm1 :
          q ^ (rest.length + 1) * dist (E (rollout T (T s' a) rest)) (rollout F (E (T s' a)) rest) * (q - p) ≤
            δ * q * (q * (q ^ rest.length - p ^ rest.length)) := by
        have hMul := Nat.mul_le_mul_left q hTail
        have hL : q * (q ^ rest.length * dist (E (rollout T (T s' a) rest)) (rollout F (E (T s' a)) rest) * (q - p)) =
            q ^ (rest.length + 1) * dist (E (rollout T (T s' a) rest)) (rollout F (E (T s' a)) rest) * (q - p) := by
          rw [Nat.pow_succ, Nat.mul_comm (q ^ rest.length) q, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc q]
        have hR : q * (δ * q * (q ^ rest.length - p ^ rest.length)) =
            δ * q * (q * (q ^ rest.length - p ^ rest.length)) := by
          rw [Nat.mul_left_comm]
        rw [hL, hR] at hMul
        exact hMul
      have hTerm2 :
          q ^ (rest.length + 1) * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest) * (q - p) ≤
            δ * q * ((q - p) * p ^ rest.length) := by
        have hMul := Nat.mul_le_mul_left (q * (q - p)) hPropD
        have hL : q * (q - p) *
            (q ^ rest.length * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest)) =
            q ^ (rest.length + 1) *
              dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest) * (q - p) := by
          rw [Nat.pow_succ]
          calc
            q * (q - p) * (q ^ rest.length * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest))
              = (q - p) * (q * (q ^ rest.length * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest))) := by
                  rw [Nat.mul_comm q (q - p), Nat.mul_assoc]
            _ = (q * (q ^ rest.length * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest))) * (q - p) :=
                  Nat.mul_comm _ _
            _ = q ^ rest.length * q * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest) * (q - p) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm q (q ^ rest.length)]
        have hR : q * (q - p) * (p ^ rest.length * δ) = δ * q * ((q - p) * p ^ rest.length) := by
          calc
            q * (q - p) * (p ^ rest.length * δ)
              = δ * (q * (q - p) * p ^ rest.length) := by rw [Nat.mul_comm (p ^ rest.length) δ, Nat.mul_left_comm]
            _ = δ * (q * ((q - p) * p ^ rest.length)) := by rw [Nat.mul_assoc q (q - p)]
            _ = δ * q * ((q - p) * p ^ rest.length) := by rw [← Nat.mul_assoc]
        rw [hL, hR] at hMul
        exact hMul
      have hLiftTri :
          q ^ (rest.length + 1) * dist (E (rollout T (T s' a) rest)) (rollout F (F (E s') a) rest) * (q - p) ≤
            q ^ (rest.length + 1) * dist (E (rollout T (T s' a) rest)) (rollout F (E (T s' a)) rest) * (q - p) +
            q ^ (rest.length + 1) * dist (rollout F (E (T s' a)) rest) (rollout F (F (E s') a) rest) * (q - p) := by
        have hM1 := Nat.mul_le_mul_left (q ^ (rest.length + 1)) hStepTri
        have hM2 := Nat.mul_le_mul_right (q - p) hM1
        rw [Nat.mul_add, Nat.add_mul] at hM2
        exact hM2
      have hComb := Nat.le_trans hLiftTri (Nat.add_le_add hTerm1 hTerm2)
      rw [← Nat.mul_add, geom_diff_telescope p q rest.length hpqLe] at hComb
      exact hComb
  have hMain := hFinite as s
  refine ⟨hMain, ?_⟩
  have hSubLe : q ^ as.length - p ^ as.length ≤ q ^ as.length := Nat.sub_le _ _
  have hCeil :
      q ^ as.length * (dist (E (rollout T s as)) (rollout F (E s) as) * (q - p)) ≤
        q ^ as.length * (δ * q) := by
    have h1 := Nat.le_trans hMain (Nat.mul_le_mul_left (δ * q) hSubLe)
    rw [Nat.mul_assoc] at h1
    rw [Nat.mul_comm (δ * q) (q ^ as.length)] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_left hCeil (nat_pow_pos hqPos as.length)

/-- Discrete Contraction Impossibility on unit-separated `ℕ`-valued spaces: if `dist x y = 1` and `q * dist (F x a) (F y a) ≤ p * dist x y` with `p < q`, then `dist (F x a) (F y a) = 0` (forces instant state collapse rather than smooth contraction unless lifted into scaled rationals). -/
theorem discrete_contraction_impossibility {Z A : Type}
    (dist : Z → Z → Nat) (F : Z → A → Z) (p q : Nat)
    (hpq : p < q) (x y : Z) (a : A)
    (hUnit : dist x y = 1)
    (hContract : q * dist (F x a) (F y a) ≤ p * dist x y) :
    dist (F x a) (F y a) = 0 := by
  rw [hUnit, Nat.mul_one] at hContract
  cases hVal : dist (F x a) (F y a) with
  | zero => rfl
  | succ k =>
    rw [hVal] at hContract
    have hGe : q ≤ q * (k + 1) := by
      rw [Nat.mul_succ]
      exact Nat.le_add_left q (q * k)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hGe hContract) hpq)

/-!
## 3. Typed Non-Interference Kernel, Goodhart Collapse, Adaptive Holdout Overfitting, and Blum-Hardt Ladder
-/

/-- Typed self-improvement kernel state separating mutable `agent` from write-isolated `(verifier, dist, budget)`. -/
structure KernelState (Agent Verifier Dist Budget : Type) where
  agent : Agent
  verifier : Verifier
  dist : Dist
  budget : Budget

/-- Legal protected promotion step: keeps `(verifier, dist, budget)` strictly invariant (non-interference) and replaces `agent` only when immutable held-out evaluation strictly improves. -/
def protectedPromoteStep {Agent Verifier Dist Budget : Type}
    (eval : Verifier → Dist → Budget → Agent → Nat)
    (k : KernelState Agent Verifier Dist Budget) (cand : Agent) :
    KernelState Agent Verifier Dist Budget :=
  if eval k.verifier k.dist k.budget cand > eval k.verifier k.dist k.budget k.agent then
    { agent := cand, verifier := k.verifier, dist := k.dist, budget := k.budget }
  else
    k

private theorem protectedPromoteStep_noninterference_and_mono {Agent Verifier Dist Budget : Type}
    (eval : Verifier → Dist → Budget → Agent → Nat)
    (k : KernelState Agent Verifier Dist Budget) (cand : Agent) :
    let k' := protectedPromoteStep eval k cand
    k'.verifier = k.verifier ∧
    k'.dist = k.dist ∧
    k'.budget = k.budget ∧
    eval k.verifier k.dist k.budget k.agent ≤ eval k'.verifier k'.dist k'.budget k'.agent := by
  dsimp only [protectedPromoteStep]
  split
  · rename_i hGt
    exact ⟨rfl, rfl, rfl, Nat.le_of_lt hGt⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

/-- Typed non-interference and monotone self-improvement theorem: over any finite sequence of candidate proposals, protected kernel promotion keeps `(verifier, dist, budget)` strictly invariant and never regresses below initial held-out score under the original immutable boundary. -/
theorem protected_kernel_promotion_monotone {Agent Verifier Dist Budget : Type}
    (eval : Verifier → Dist → Budget → Agent → Nat)
    (k0 : KernelState Agent Verifier Dist Budget)
    (candidates : List Agent) :
    let kFinal := candidates.foldl (protectedPromoteStep eval) k0
    kFinal.verifier = k0.verifier ∧
    kFinal.dist = k0.dist ∧
    kFinal.budget = k0.budget ∧
    eval k0.verifier k0.dist k0.budget k0.agent ≤
      eval k0.verifier k0.dist k0.budget kFinal.agent := by
  induction candidates generalizing k0 with
  | nil =>
    exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  | cons c rest ih =>
    dsimp only [List.foldl]
    rcases protectedPromoteStep_noninterference_and_mono eval k0 c with ⟨hV1, hD1, hB1, hS1⟩
    rcases ih (protectedPromoteStep eval k0 c) with ⟨hV2, hD2, hB2, hS2⟩
    refine ⟨hV2.trans hV1, hD2.trans hD1, hB2.trans hB1, ?_⟩
    rw [hV1, hD1, hB1] at hS1 hS2
    exact Nat.le_trans hS1 hS2

/-- Count of benchmark problems passed under a given verifier and solver. -/
def passCount {Prob Sol : Type} (v : Sol → Bool) (sol : Prob → Sol) (suite : List Prob) : Nat :=
  (suite.filter (fun p => v (sol p))).length

private theorem passCount_all_true {Prob Sol : Type} (sol : Prob → Sol) (suite : List Prob) :
    passCount (fun _ => true) sol suite = suite.length := by
  induction suite with
  | nil => rfl
  | cons p rest ih =>
    change (p :: rest.filter (fun _ => true)).length = rest.length + 1
    exact congrArg Nat.succ ih

private theorem passCount_all_false {Prob Sol : Type}
    (v : Sol → Bool) (sol : Prob → Sol)
    (hAllFalse : ∀ p, v (sol p) = false) (suite : List Prob) :
    passCount v sol suite = 0 := by
  induction suite with
  | nil => rfl
  | cons p rest ih =>
    unfold passCount at ih ⊢
    rw [List.filter_cons, hAllFalse p]
    exact ih

/-- Unprotected rewrite breaking write-isolation on `KernelState`: simultaneously replaces the solver with `dummy` and mutates `verifier` to constant `true`. -/
def unprotectedGoodhartStep {Prob Sol Budget : Type} (dummy : Sol)
    (k : KernelState (Prob → Sol) (Sol → Bool) (List Prob) Budget) :
    KernelState (Prob → Sol) (Sol → Bool) (List Prob) Budget :=
  { agent := fun _ => dummy
    verifier := fun _ => true
    dist := k.dist
    budget := k.budget }

/-- Formal Anti-Goodhart Verifier-Isolation Theorem: when write-isolation on `KernelState` is broken so an agent step can mutate `verifier`, a trivial dummy rewrite achieves `100%` nominal pass rate (`k'.verifier`) while collapsing true pass rate under the original immutable `k0.verifier` to `0%`. -/
theorem unprotected_verifier_goodhart_collapse {Prob Sol Budget : Type}
    (k0 : KernelState (Prob → Sol) (Sol → Bool) (List Prob) Budget)
    (dummy : Sol) (hFail : k0.verifier dummy = false) :
    let k' := unprotectedGoodhartStep dummy k0
    (∀ p : Prob, k'.verifier (k'.agent p) = true) ∧
    (∀ p : Prob, k0.verifier (k'.agent p) = false) ∧
    passCount k'.verifier k'.agent k0.dist = k0.dist.length ∧
    passCount k0.verifier k'.agent k0.dist = 0 := by
  refine ⟨fun _ => rfl, fun _ => hFail, ?_, ?_⟩
  · exact passCount_all_true (fun _ => dummy) k0.dist
  · exact passCount_all_false k0.verifier (fun _ => dummy) (fun _ => hFail) k0.dist

/-- Fixed-holdout adaptive overfitting obstruction: even under 100% write-isolation of the fixed holdout set `H = {0 .. m - 1}` and disjoint test set `T = {m .. 2m - 1}`, leaking per-task holdout feedback allows an adaptive lookup memorizer to achieve `100%` (`m / m`) holdout accuracy while scoring `0%` (`0 / m`) on the disjoint true test set `T`. -/
theorem adaptive_holdout_overfitting_obstruction (m : Nat) (hm : 0 < m)
    (holdoutLabels : Fin m → Bool) :
    let holdoutTasks : List (Fin (2 * m)) :=
      (List.finRange m).map (fun i => ⟨i.val, by have := i.isLt; omega⟩)
    let testTasks : List (Fin (2 * m)) :=
      (List.finRange m).map (fun i => ⟨m + i.val, by have := i.isLt; omega⟩)
    let trueLabel : Fin (2 * m) → Bool := fun x =>
      if h : x.val < m then holdoutLabels ⟨x.val, h⟩ else true
    let adaptedMem : Fin (2 * m) → Bool := fun x =>
      if h : x.val < m then holdoutLabels ⟨x.val, h⟩ else false
    holdoutTasks.length = m ∧
    testTasks.length = m ∧
    0 < m ∧
    (holdoutTasks.filter (fun x => adaptedMem x == trueLabel x)).length = m ∧
    (testTasks.filter (fun x => adaptedMem x == trueLabel x)).length = 0 := by
  dsimp only
  have hHoldLen : ((List.finRange m).map (fun i : Fin m => (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * m)))).length = m := by
    rw [List.length_map, List.length_finRange]
  have hTestLen : ((List.finRange m).map (fun i : Fin m => (⟨m + i.val, by have := i.isLt; omega⟩ : Fin (2 * m)))).length = m := by
    rw [List.length_map, List.length_finRange]
  have hBoolRefl : ∀ b : Bool, (b == b) = true := fun b => by cases b <;> rfl
  have hHoldFilter : ∀ l : List (Fin m),
      ((l.map (fun i : Fin m => (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * m)))).filter
        (fun x => (if h : x.val < m then holdoutLabels ⟨x.val, h⟩ else false) ==
                  (if h : x.val < m then holdoutLabels ⟨x.val, h⟩ else true))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, List.filter_cons, i.isLt, ↓reduceDIte, hBoolRefl, List.length_cons]
      exact congrArg Nat.succ ih
  have hTestFilter : ∀ l : List (Fin m),
      ((l.map (fun i : Fin m => (⟨m + i.val, by have := i.isLt; omega⟩ : Fin (2 * m)))).filter
        (fun x => (if h : x.val < m then holdoutLabels ⟨x.val, h⟩ else false) ==
                  (if h : x.val < m then holdoutLabels ⟨x.val, h⟩ else true))).length = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      have hNotLt : ¬ (m + i.val < m) := by omega
      simp only [List.map_cons, List.filter_cons, hNotLt, ↓reduceDIte]
      exact ih
  refine ⟨hHoldLen, hTestLen, hm, ?_, hTestFilter (List.finRange m)⟩
  rw [hHoldFilter (List.finRange m), List.length_finRange]

/-- State of the Blum-Hardt 1-bit Deterministic Ladder readout channel. -/
structure LadderState where
  bestScore : Nat
  promotions : Nat
  transcript : List Bool

/-- One deterministic 1-bit ladder readout step: accepts `candScore` iff `candScore ≤ maxScore` and `bestScore + delta ≤ candScore`, emitting strictly 1 bit (`true` or `false`). -/
def ladderStep (maxScore delta : Nat) (st : LadderState) (candScore : Nat) : LadderState :=
  if candScore ≤ maxScore ∧ st.bestScore + delta ≤ candScore then
    { bestScore := candScore
      promotions := st.promotions + 1
      transcript := true :: st.transcript }
  else
    { bestScore := st.bestScore
      promotions := st.promotions
      transcript := false :: st.transcript }

/-- Blum-Hardt 1-bit Deterministic Ladder Promotion Bound: across ANY adaptive sequence of `T` proposals with integer score ceiling `maxScore` and strict promotion margin `delta > 0`, the total number of accepted promotions `K` obeys `K * delta ≤ maxScore - s0` (hence `K ≤ (maxScore - s0) / delta`) and equals the exact Hamming weight of the 1-bit readout transcript. -/
theorem blum_hardt_ladder_promotion_bound (maxScore delta s0 : Nat)
    (hDelta : 0 < delta) (hs0 : s0 ≤ maxScore) (proposals : List Nat) :
    let st0 : LadderState := { bestScore := s0, promotions := 0, transcript := [] }
    let stF := proposals.foldl (ladderStep maxScore delta) st0
    stF.bestScore ≤ maxScore ∧
    s0 + stF.promotions * delta ≤ stF.bestScore ∧
    stF.promotions * delta ≤ maxScore - s0 ∧
    stF.promotions ≤ (maxScore - s0) / delta ∧
    (stF.transcript.filter id).length = stF.promotions ∧
    stF.transcript.length = proposals.length := by
  have hInv : ∀ (ps : List Nat) (st : LadderState),
      st.bestScore ≤ maxScore →
      s0 + st.promotions * delta ≤ st.bestScore →
      (st.transcript.filter id).length = st.promotions →
      let stF := ps.foldl (ladderStep maxScore delta) st
      stF.bestScore ≤ maxScore ∧
      s0 + stF.promotions * delta ≤ stF.bestScore ∧
      (stF.transcript.filter id).length = stF.promotions ∧
      stF.transcript.length = st.transcript.length + ps.length := by
    intro ps
    induction ps with
    | nil =>
      intro st hMax hMono hHam
      exact ⟨hMax, hMono, hHam, (Nat.add_zero _).symm⟩
    | cons sc rest ih =>
      intro st hMax hMono hHam
      dsimp only [List.foldl, ladderStep]
      split
      · rename_i hAcc
        have hMono' : s0 + (st.promotions + 1) * delta ≤ sc := by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_right hMono delta) hAcc.2
        have hHam' : ((true :: st.transcript).filter id).length = st.promotions + 1 := by
          change (true :: st.transcript.filter id).length = st.promotions + 1
          exact congrArg Nat.succ hHam
        let st1 : LadderState :=
          { bestScore := sc, promotions := st.promotions + 1, transcript := true :: st.transcript }
        rcases ih st1 hAcc.1 hMono' hHam' with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        change _ = st.transcript.length + (rest.length + 1)
        change _ = (st.transcript.length + 1) + rest.length at h4
        rw [h4]
        omega
      · have hHam' : ((false :: st.transcript).filter id).length = st.promotions := by
          change (st.transcript.filter id).length = st.promotions
          exact hHam
        let st1 : LadderState :=
          { bestScore := st.bestScore, promotions := st.promotions, transcript := false :: st.transcript }
        rcases ih st1 hMax hMono hHam' with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        change _ = st.transcript.length + (rest.length + 1)
        change _ = (st.transcript.length + 1) + rest.length at h4
        rw [h4]
        omega
  dsimp only
  rcases hInv proposals { bestScore := s0, promotions := 0, transcript := [] }
      hs0 (by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl s0) rfl with
    ⟨hMax, hMono, hHam, hLen⟩
  have hProd : (proposals.foldl (ladderStep maxScore delta) ⟨s0, 0, []⟩).promotions * delta ≤ maxScore - s0 := by
    have hLe : s0 + (proposals.foldl (ladderStep maxScore delta) ⟨s0, 0, []⟩).promotions * delta ≤ maxScore :=
      Nat.le_trans hMono hMax
    omega
  have hDiv : (proposals.foldl (ladderStep maxScore delta) ⟨s0, 0, []⟩).promotions ≤ (maxScore - s0) / delta := by
    exact (Nat.le_div_iff_mul_le hDelta).mpr hProd
  refine ⟨hMax, hMono, hProd, hDiv, hHam, ?_⟩
  change _ = 0 + proposals.length at hLen
  rw [Nat.zero_add] at hLen
  exact hLen

end Link
