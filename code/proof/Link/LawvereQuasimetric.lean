set_option autoImplicit false

namespace Link

/-- Extended natural cost `ℕ ∪ {∞}` forming the discrete Lawvere quantale `(ℕ ∪ {∞}, ≥, +, 0)`. -/
inductive Cost where
  | finite (n : Nat) : Cost
  | inf : Cost
  deriving DecidableEq, Repr

/-- Monoidal addition on extended natural costs. -/
def Cost.add : Cost → Cost → Cost
  | .finite a, .finite b => .finite (a + b)
  | _, _ => .inf

/-- Order relation `a ≤ b` on extended natural costs with `∞` as top element. -/
def Cost.le : Cost → Cost → Prop
  | .finite a, .finite b => a ≤ b
  | .finite _, .inf => True
  | .inf, .finite _ => False
  | .inf, .inf => True

/-- Lawvere internal Hom (truncated subtraction `a ∸ b`) on extended natural costs. -/
def Cost.monus : Cost → Cost → Cost
  | .inf, .inf => .finite 0
  | .inf, .finite _ => .inf
  | .finite _, .inf => .finite 0
  | .finite a, .finite b => .finite (a - b)

/-- Minimum of two extended natural costs in `ℕ ∪ {∞}`. -/
def Cost.min : Cost → Cost → Cost
  | .finite a, .finite b => .finite (Nat.min a b)
  | .finite a, .inf => .finite a
  | .inf, .finite b => .finite b
  | .inf, .inf => .inf

/-- Maximum of two extended natural costs in `ℕ ∪ {∞}`. -/
def Cost.max : Cost → Cost → Cost
  | .finite a, .finite b => .finite (Nat.max a b)
  | .finite _, .inf => .inf
  | .inf, _ => .inf

/-- Reflexivity of `Cost.le`. -/
theorem Cost.le_refl (a : Cost) : Cost.le a a := by
  cases a with
  | finite n => exact Nat.le_refl n
  | inf => trivial

/-- Transitivity of `Cost.le`. -/
theorem Cost.le_trans {a b c : Cost}
    (hab : Cost.le a b) (hbc : Cost.le b c) : Cost.le a c := by
  cases a with
  | finite m =>
    cases b with
    | finite n =>
      cases c with
      | finite k => exact Nat.le_trans hab hbc
      | inf => trivial
    | inf =>
      cases c with
      | finite _ => exact False.elim hbc
      | inf => trivial
  | inf =>
    cases b with
    | finite _ => exact False.elim hab
    | inf => exact hbc

/-- Antisymmetry of `Cost.le`. -/
theorem Cost.le_antisymm {a b : Cost}
    (hab : Cost.le a b) (hba : Cost.le b a) : a = b := by
  cases a with
  | finite m =>
    cases b with
    | finite n => exact congrArg Cost.finite (Nat.le_antisymm hab hba)
    | inf => exact False.elim hba
  | inf =>
    cases b with
    | finite _ => exact False.elim hab
    | inf => rfl

/-- Zero is the least element of `Cost`. -/
theorem Cost.zero_le (a : Cost) : Cost.le (.finite 0) a := by
  cases a with
  | finite n => exact Nat.zero_le n
  | inf => trivial

/-- Infinity is the top element of `Cost`. -/
theorem Cost.le_inf (a : Cost) : Cost.le a .inf := by
  cases a with
  | finite _ => trivial
  | inf => trivial

/-- Any cost `≤ 0` equals `0`. -/
theorem Cost.le_zero_eq {a : Cost} (h : Cost.le a (.finite 0)) : a = .finite 0 := by
  cases a with
  | finite n => exact congrArg Cost.finite (Nat.eq_zero_of_le_zero h)
  | inf => exact False.elim h

/-- Commutativity of `Cost.add`. -/
theorem Cost.add_comm (a b : Cost) : Cost.add a b = Cost.add b a := by
  cases a with
  | finite m =>
    cases b with
    | finite n => exact congrArg Cost.finite (Nat.add_comm m n)
    | inf => rfl
  | inf =>
    cases b with
    | finite _ => rfl
    | inf => rfl

/-- Associativity of `Cost.add`. -/
theorem Cost.add_assoc (a b c : Cost) :
    Cost.add (Cost.add a b) c = Cost.add a (Cost.add b c) := by
  cases a <;> cases b <;> cases c <;> simp [Cost.add, Nat.add_assoc]

/-- Left identity `0 + a = a`. -/
theorem Cost.add_zero_left (a : Cost) : Cost.add (.finite 0) a = a := by
  cases a with
  | finite n => exact congrArg Cost.finite (Nat.zero_add n)
  | inf => rfl

/-- Right identity `a + 0 = a`. -/
theorem Cost.add_zero_right (a : Cost) : Cost.add a (.finite 0) = a := by
  cases a with
  | finite n => exact congrArg Cost.finite (Nat.add_zero n)
  | inf => rfl

/-- Monotonicity of `Cost.add`. -/
theorem Cost.add_le_add {a1 a2 b1 b2 : Cost}
    (ha : Cost.le a1 a2) (hb : Cost.le b1 b2) :
    Cost.le (Cost.add a1 b1) (Cost.add a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp only [Cost.add, Cost.le] at ha hb ⊢
  all_goals first | trivial | exact False.elim ha | exact False.elim hb | exact Nat.add_le_add ha hb

/-- `a ≤ a + b`. -/
theorem Cost.le_add_right (a b : Cost) : Cost.le a (Cost.add a b) := by
  cases a with
  | finite m =>
    cases b with
    | finite n => exact Nat.le_add_right m n
    | inf => trivial
  | inf =>
    cases b <;> trivial

/-- `b ≤ a + b`. -/
theorem Cost.le_add_left (a b : Cost) : Cost.le b (Cost.add a b) := by
  rw [Cost.add_comm]
  exact Cost.le_add_right b a

/-- `a ∸ 0 = a`. -/
theorem Cost.monus_zero (a : Cost) : Cost.monus a (.finite 0) = a := by
  cases a with
  | finite n => exact congrArg Cost.finite (Nat.sub_zero n)
  | inf => rfl

/-- `a ∸ a = 0`. -/
theorem Cost.monus_self (a : Cost) : Cost.monus a a = .finite 0 := by
  cases a with
  | finite n => exact congrArg Cost.finite (Nat.sub_self n)
  | inf => rfl

/-- `a ∸ b ≤ a`. -/
theorem Cost.monus_le_self (a b : Cost) : Cost.le (Cost.monus a b) a := by
  cases a with
  | finite m =>
    cases b with
    | finite n => exact Nat.sub_le m n
    | inf => exact Nat.zero_le m
  | inf =>
    cases b <;> trivial

/-- Left monotonicity of `Cost.monus`. -/
theorem Cost.monus_le_monus_left {a1 a2 : Cost} (b : Cost)
    (h : Cost.le a1 a2) : Cost.le (Cost.monus a1 b) (Cost.monus a2 b) := by
  cases a1 <;> cases a2 <;> cases b <;> simp only [Cost.monus, Cost.le] at h ⊢
  all_goals first | trivial | exact False.elim h | exact Nat.sub_le_sub_right h _ | exact Nat.zero_le _

/-- `min a b ≤ a`. -/
theorem Cost.min_le_left (a b : Cost) : Cost.le (Cost.min a b) a := by
  cases a <;> cases b <;> simp only [Cost.min, Cost.le]
  all_goals first | trivial | exact Nat.min_le_left _ _ | exact Nat.le_refl _

/-- `min a b ≤ b`. -/
theorem Cost.min_le_right (a b : Cost) : Cost.le (Cost.min a b) b := by
  cases a <;> cases b <;> simp only [Cost.min, Cost.le]
  all_goals first | trivial | exact Nat.min_le_right _ _ | exact Nat.le_refl _

/-- Greatest lower bound property of `Cost.min`. -/
theorem Cost.le_min {x a b : Cost} (ha : Cost.le x a) (hb : Cost.le x b) :
    Cost.le x (Cost.min a b) := by
  cases x <;> cases a <;> cases b <;> simp only [Cost.min, Cost.le] at ha hb ⊢
  all_goals first | trivial | exact False.elim ha | exact False.elim hb | exact Nat.le_min.mpr ⟨ha, hb⟩

/-- Every `Cost.min a b` equals either `a` or `b`. -/
theorem Cost.min_cases (a b : Cost) : Cost.min a b = a ∨ Cost.min a b = b := by
  cases a with
  | inf =>
    cases b with
    | inf => exact Or.inl rfl
    | finite _ => exact Or.inr rfl
  | finite m =>
    cases b with
    | inf => exact Or.inl rfl
    | finite n =>
      cases Nat.le_total m n with
      | inl h => exact Or.inl (congrArg Cost.finite (Nat.min_eq_left h))
      | inr h => exact Or.inr (congrArg Cost.finite (Nat.min_eq_right h))

/-- `a ≤ max a b`. -/
theorem Cost.le_max_left (a b : Cost) : Cost.le a (Cost.max a b) := by
  cases a <;> cases b <;> simp only [Cost.max, Cost.le]
  all_goals first | trivial | exact Nat.le_max_left _ _

/-- `b ≤ max a b`. -/
theorem Cost.le_max_right (a b : Cost) : Cost.le b (Cost.max a b) := by
  cases a <;> cases b <;> simp only [Cost.max, Cost.le]
  all_goals first | trivial | exact Nat.le_max_right _ _

/-- Least upper bound property of `Cost.max`. -/
theorem Cost.max_le {a b x : Cost} (ha : Cost.le a x) (hb : Cost.le b x) :
    Cost.le (Cost.max a b) x := by
  cases a <;> cases b <;> cases x <;> simp only [Cost.max, Cost.le] at ha hb ⊢
  all_goals first | trivial | exact False.elim ha | exact False.elim hb | exact Nat.max_le.mpr ⟨ha, hb⟩

/-- Every `Cost.max a b` equals either `a` or `b`. -/
theorem Cost.max_cases (a b : Cost) : Cost.max a b = a ∨ Cost.max a b = b := by
  cases a with
  | inf => exact Or.inl rfl
  | finite m =>
    cases b with
    | inf => exact Or.inr rfl
    | finite n =>
      cases Nat.le_total m n with
      | inl h => exact Or.inr (congrArg Cost.finite (Nat.max_eq_right h))
      | inr h => exact Or.inl (congrArg Cost.finite (Nat.max_eq_left h))

/-- Exact Lawvere internal Hom adjunction: `(a ∸ b) ≤ c ↔ a ≤ b + c` across `ℕ ∪ {∞}`. -/
theorem lawvere_monus_adjunction (a b c : Cost) :
    Cost.le (Cost.monus a b) c ↔ Cost.le a (Cost.add b c) := by
  cases a with
  | finite m =>
    cases b with
    | finite n =>
      cases c with
      | finite k => exact Nat.sub_le_iff_le_add'
      | inf => exact Iff.rfl
    | inf =>
      cases c with
      | finite k => exact ⟨fun _ => trivial, fun _ => Nat.zero_le k⟩
      | inf => exact Iff.rfl
  | inf =>
    cases b with
    | finite n =>
      cases c with
      | finite k => exact Iff.rfl
      | inf => exact Iff.rfl
    | inf =>
      cases c with
      | finite k => exact ⟨fun _ => trivial, fun _ => Nat.zero_le k⟩
      | inf => exact Iff.rfl

/-- Lawvere extended directed quasimetric space `(S, d)` over `Cost = ℕ ∪ {∞}`. -/
structure LawvereSpace (S : Type) where
  dist : S → S → Cost
  zero_self : ∀ x : S, dist x x = Cost.finite 0
  triangle : ∀ x y z : S, Cost.le (dist x z) (Cost.add (dist x y) (dist y z))

/-- Lawvere-Yoneda lower bound: for every witness `z`, `d(z, y) ∸ d(z, x) ≤ d(x, y)`. -/
theorem lawvere_yoneda_lower_bound {S : Type} (M : LawvereSpace S) (x y z : S) :
    Cost.le (Cost.monus (M.dist z y) (M.dist z x)) (M.dist x y) :=
  (lawvere_monus_adjunction (M.dist z y) (M.dist z x) (M.dist x y)).mpr (M.triangle z x y)

/-- Lawvere-Yoneda exact attainment at `z = x`: `d(x, y) ∸ d(x, x) = d(x, y)` unconditionally, including `∞`. -/
theorem lawvere_yoneda_exact_attainment {S : Type} (M : LawvereSpace S) (x y : S) :
    Cost.monus (M.dist x y) (M.dist x x) = M.dist x y := by
  rw [M.zero_self x]
  exact Cost.monus_zero (M.dist x y)

/-- Additive potential quasimetric induced by a finite list of monotone state potentials. -/
def potDist {S : Type} (fs : List (S → Nat)) (x y : S) : Nat :=
  (fs.map (fun f => f y - f x)).sum

/-- Any finite list of state potentials induces a valid directed quasimetric with zero self-distance and directed triangle inequality. -/
theorem additive_potential_quasimetric {S : Type} (fs : List (S → Nat)) :
    (∀ x : S, potDist fs x x = 0) ∧
    (∀ x y z : S, potDist fs x z ≤ potDist fs x y + potDist fs y z) := by
  constructor
  · intro x
    induction fs with
    | nil =>
      rfl
    | cons f rest ih =>
      simp only [potDist, List.map_cons, List.sum_cons] at ih ⊢
      rw [Nat.sub_self, Nat.zero_add]
      exact ih
  · intro x y z
    induction fs with
    | nil =>
      exact Nat.le_refl 0
    | cons f rest ih =>
      simp only [potDist, List.map_cons, List.sum_cons] at ih ⊢
      have hSub : f z - f x ≤ (f y - f x) + (f z - f y) := by omega
      have hSum := Nat.add_le_add hSub ih
      omega

/-- Concrete potential witness on `Bool` for strict directional asymmetry. -/
def stepPotential (b : Bool) : Nat :=
  if b then 1 else 0

/-- Constructive witness showing `potDist` permits strict directional asymmetry `potDist fs a b ≠ potDist fs b a`. -/
theorem additive_potential_strict_asymmetry :
    ∃ (fs : List (Bool → Nat)) (a b : Bool),
      potDist fs a b = 1 ∧ potDist fs b a = 0 ∧ potDist fs a b ≠ potDist fs b a := by
  refine ⟨[stepPotential], false, true, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- A `1`-Lipschitz abstraction (Lawvere-enriched functor) `E : (S, d_S) → (Z, d_Z)`. -/
def IsOneLipschitz {S Z : Type} (MS : LawvereSpace S) (MZ : LawvereSpace Z) (E : S → Z) : Prop :=
  ∀ x y : S, Cost.le (MZ.dist (E x) (E y)) (MS.dist x y)

/-- Total extended cost accumulated along a finite chain of states starting at `s`. -/
def chainCost {S : Type} (d : S → S → Cost) : S → List S → Cost
  | _, [] => Cost.finite 0
  | s, t :: rest => Cost.add (d s t) (chainCost d t rest)

/-- Terminal state reached by a finite chain of states starting at `s`. -/
def chainEnd {S : Type} : S → List S → S
  | s, [] => s
  | _, t :: rest => chainEnd t rest

private theorem chain_dist_le_chainCost {S : Type} (M : LawvereSpace S)
    (s : S) (steps : List S) :
    Cost.le (M.dist s (chainEnd s steps)) (chainCost M.dist s steps) := by
  induction steps generalizing s with
  | nil =>
    simp only [chainEnd, chainCost]
    rw [M.zero_self s]
    exact Cost.le_refl _
  | cons t rest ih =>
    simp only [chainEnd, chainCost]
    have hRest := ih t
    have hTri := M.triangle s t (chainEnd t rest)
    have hLift := Cost.add_le_add (Cost.le_refl (M.dist s t)) hRest
    exact Cost.le_trans hTri hLift

/-- Any `1`-Lipschitz abstraction functor yields a consistent admissible lower-bound heuristic and certifies concrete unreachability whenever the abstract distance is `∞`. -/
theorem lipschitz_functor_admissible_and_unreachability {S Z : Type}
    (MS : LawvereSpace S) (MZ : LawvereSpace Z) (E : S → Z)
    (hLip : IsOneLipschitz MS MZ E) :
    (∀ g : S, MZ.dist (E g) (E g) = Cost.finite 0) ∧
    (∀ g u v : S,
      Cost.le (MZ.dist (E u) (E g)) (Cost.add (MS.dist u v) (MZ.dist (E v) (E g)))) ∧
    (∀ (s g : S) (steps : List S),
      chainEnd s steps = g →
      Cost.le (MZ.dist (E s) (E g)) (chainCost MS.dist s steps)) ∧
    (∀ x y : S, MZ.dist (E x) (E y) = Cost.inf → MS.dist x y = Cost.inf) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact MZ.zero_self (E g)
  · intro g u v
    have hTri := MZ.triangle (E u) (E v) (E g)
    have hStep := Cost.add_le_add (hLip u v) (Cost.le_refl (MZ.dist (E v) (E g)))
    exact Cost.le_trans hTri hStep
  · intro s g steps hEnd
    rw [← hEnd]
    exact Cost.le_trans (hLip s (chainEnd s steps)) (chain_dist_le_chainCost MS s steps)
  · intro x y hInf
    have hBound := hLip x y
    rw [hInf] at hBound
    cases hS : MS.dist x y with
    | finite n =>
      rw [hS] at hBound
      exact False.elim hBound
    | inf =>
      rfl

end Link
