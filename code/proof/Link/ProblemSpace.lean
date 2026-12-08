set_option autoImplicit false

namespace Link

/-- Directed transition graph over an arbitrary state space `α`. -/
structure TransitionSystem (α : Type) where
  edge : α → α → Prop

/-- Admissible path of transitions from `a` to `b`. -/
inductive AdmissiblePath {α : Type} (G : TransitionSystem α) : α → α → Type where
  | nil (s : α) : AdmissiblePath G s s
  | cons {a b c : α} (h : G.edge a b) (rest : AdmissiblePath G b c) : AdmissiblePath G a c

/-- Number of admissible steps along a path. -/
def AdmissiblePath.length {α : Type} {G : TransitionSystem α} {a b : α} :
    AdmissiblePath G a b → Nat
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

/-- Concatenation (sequential composition) of compatible admissible paths. -/
def AdmissiblePath.append {α : Type} {G : TransitionSystem α} {a b c : α} :
    AdmissiblePath G a b → AdmissiblePath G b c → AdmissiblePath G a c
  | .nil _, q => q
  | .cons h rest, q => .cons h (rest.append q)

/-- Exact weighted cost accumulated along an admissible path. -/
def AdmissiblePath.cost {α : Type} {G : TransitionSystem α} (w : α → α → Nat) {a b : α} :
    AdmissiblePath G a b → Nat
  | .nil _ => 0
  | .cons (a := u) (b := v) _ rest => w u v + rest.cost w

/-- `d` is the exact shortest-path transformational distance `d_T(a, b)`. -/
def IsShortestDist {α : Type} (G : TransitionSystem α) (a b : α) (d : Nat) : Prop :=
  (Nonempty { p : AdmissiblePath G a b // p.length = d }) ∧
  (∀ p : AdmissiblePath G a b, d ≤ p.length)

/-- Admissible path concatenation adds lengths exactly. -/
theorem path_append_length {α : Type} {G : TransitionSystem α} {a b c : α}
    (p : AdmissiblePath G a b) (q : AdmissiblePath G b c) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ =>
    simp [AdmissiblePath.append, AdmissiblePath.length]
  | cons _ rest ih =>
    simp [AdmissiblePath.append, AdmissiblePath.length, ih]
    omega

/-- Admissible path composition is strictly associative. -/
theorem path_append_assoc {α : Type} {G : TransitionSystem α} {a b c d : α}
    (p : AdmissiblePath G a b) (q : AdmissiblePath G b c) (r : AdmissiblePath G c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ =>
    rfl
  | cons _ rest ih =>
    simp [AdmissiblePath.append, ih]

/-- Shortest-path transformational distance obeys the directed triangle inequality. -/
theorem path_triangle_inequality {α : Type} (G : TransitionSystem α)
    {a b c : α} {dab dbc dac : Nat}
    (hab : IsShortestDist G a b dab)
    (hbc : IsShortestDist G b c dbc)
    (hac : IsShortestDist G a c dac) :
    dac ≤ dab + dbc := by
  rcases hab.1 with ⟨pab, hpab⟩
  rcases hbc.1 with ⟨pbc, hpbc⟩
  have hle := hac.2 (pab.append pbc)
  rw [path_append_length, hpab, hpbc] at hle
  exact hle

/-- Consistent admissible heuristic lower-bounds exact path cost for every path to `g`. -/
theorem admissible_heuristic_lower_bound {α : Type} (G : TransitionSystem α)
    (w : α → α → Nat) (h : α → Nat) (g : α)
    (hGoal : h g = 0)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    {s : α} (p : AdmissiblePath G s g) :
    h s ≤ p.cost w := by
  induction p with
  | nil _ =>
    simp [AdmissiblePath.cost, hGoal]
  | cons hEdge rest ih =>
    have hStep := hConsistent _ _ hEdge
    simp only [AdmissiblePath.cost]
    omega

/-- Structural 3-bit representation for the 6-state constrained transition graph. -/
def chainBits (s : Fin 6) : Bool × Bool × Bool :=
  match s.val with
  | 0 => (false, false, false)
  | 1 => (false, false, true)
  | 2 => (false, true, true)
  | 3 => (true, true, true)
  | 4 => (true, true, false)
  | _ => (true, false, false)

/-- Hamming structural distance `d_S` on 3-bit state representations. -/
def hammingDist3 (a b : Bool × Bool × Bool) : Nat :=
  (if a.1 ≠ b.1 then 1 else 0) +
  (if a.2.1 ≠ b.2.1 then 1 else 0) +
  (if a.2.2 ≠ b.2.2 then 1 else 0)

/-- Constrained 6-state transition system where only forward unit transitions are admissible. -/
def chainSystem : TransitionSystem (Fin 6) where
  edge u v := u.val + 1 = v.val

private theorem chain_path_length_exact {u v : Fin 6} (p : AdmissiblePath chainSystem u v) :
    u.val + p.length = v.val := by
  induction p with
  | nil _ =>
    simp [AdmissiblePath.length]
  | cons hEdge rest ih =>
    have hStep : _ = _ := hEdge
    simp only [AdmissiblePath.length]
    omega

private def s0 : Fin 6 := ⟨0, by decide⟩
private def s1 : Fin 6 := ⟨1, by decide⟩
private def s2 : Fin 6 := ⟨2, by decide⟩
private def s3 : Fin 6 := ⟨3, by decide⟩
private def s4 : Fin 6 := ⟨4, by decide⟩
private def s5 : Fin 6 := ⟨5, by decide⟩

private def chainPath05 : AdmissiblePath chainSystem s0 s5 :=
  .cons (b := s1) rfl
    (.cons (b := s2) rfl
      (.cons (b := s3) rfl
        (.cons (b := s4) rfl
          (.cons (b := s5) rfl
            (.nil s5)))))

/-- Certified three-distance separation witness: `d_S = 1 < 5 = d_T`. -/
theorem three_distance_strict_separation :
    hammingDist3 (chainBits s0) (chainBits s5) = 1 ∧
    IsShortestDist chainSystem s0 s5 5 ∧
    hammingDist3 (chainBits s0) (chainBits s5) < 5 := by
  refine ⟨by decide, ?_, by decide⟩
  refine ⟨⟨⟨chainPath05, rfl⟩⟩, ?_⟩
  intro p
  have hEq := chain_path_length_exact p
  change (0 : Nat) + p.length = 5 at hEq
  omega

end Link
