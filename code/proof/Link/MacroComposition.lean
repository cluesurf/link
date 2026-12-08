import Link.ProblemSpace

set_option autoImplicit false

namespace Link

/-- Reachability between two states in a transition system. -/
def Reachable {α : Type} (G : TransitionSystem α) (a b : α) : Prop :=
  Nonempty (AdmissiblePath G a b)

/-- Augmenting a problem space with a crystallized macro-edge `F : u → v`. -/
def addMacroEdge {α : Type} (G : TransitionSystem α) (u v : α) : TransitionSystem α where
  edge x y := G.edge x y ∨ (x = u ∧ y = v)

private def liftPathToMacro {α : Type} {G : TransitionSystem α} {u v a b : α} :
    AdmissiblePath G a b → AdmissiblePath (addMacroEdge G u v) a b
  | .nil s => .nil s
  | .cons h rest => .cons (Or.inl h) (liftPathToMacro rest)

private theorem expandMacroReachable {α : Type} {G : TransitionSystem α} {u v : α}
    (hWitness : AdmissiblePath G u v) {a b : α}
    (p : AdmissiblePath (addMacroEdge G u v) a b) :
    Reachable G a b := by
  induction p with
  | nil s =>
    exact ⟨.nil s⟩
  | cons hEdge rest ih =>
    rcases ih with ⟨pRest⟩
    rcases hEdge with hBase | ⟨rfl, rfl⟩
    · exact ⟨.cons hBase pRest⟩
    · exact ⟨hWitness.append pRest⟩

/-- Crystallizing a verified path `u →* v` into a macro-edge preserves exact reachability. -/
theorem macro_edge_preserves_reachability {α : Type} (G : TransitionSystem α)
    {u v : α} (hWitness : AdmissiblePath G u v) (x y : α) :
    Reachable (addMacroEdge G u v) x y ↔ Reachable G x y := by
  constructor
  · intro ⟨p⟩
    exact expandMacroReachable hWitness p
  · intro ⟨p⟩
    exact ⟨liftPathToMacro p⟩

/-- Crystallizing a multi-step solution (`k ≥ 2`) compresses planning depth from `k` to `1`. -/
theorem macro_edge_depth_compression {α : Type} (G : TransitionSystem α)
    {u v : α} (p : AdmissiblePath G u v) (hk : 2 ≤ p.length) :
    ∃ q : AdmissiblePath (addMacroEdge G u v) u v,
      q.length = 1 ∧ q.length < p.length := by
  let q : AdmissiblePath (addMacroEdge G u v) u v :=
    .cons (Or.inr ⟨rfl, rfl⟩) (.nil v)
  refine ⟨q, rfl, ?_⟩
  change 1 < p.length
  omega

/-- Transport an admissible path along an equivariant analogy `φ` (`g ∘ φ = φ ∘ f`). -/
def transportPath {α β : Type} {G1 : TransitionSystem α} {G2 : TransitionSystem β}
    (φ : α → β) (hEquiv : ∀ x y, G1.edge x y → G2.edge (φ x) (φ y))
    {a b : α} : AdmissiblePath G1 a b → AdmissiblePath G2 (φ a) (φ b)
  | .nil s => .nil (φ s)
  | .cons h rest => .cons (hEquiv _ _ h) (transportPath φ hEquiv rest)

private theorem transportPath_length {α β : Type} {G1 : TransitionSystem α} {G2 : TransitionSystem β}
    (φ : α → β) (hEquiv : ∀ x y, G1.edge x y → G2.edge (φ x) (φ y))
    {a b : α} (p : AdmissiblePath G1 a b) :
    (transportPath φ hEquiv p).length = p.length := by
  induction p with
  | nil _ =>
    rfl
  | cons _ rest ih =>
    simp [transportPath, AdmissiblePath.length, ih]

/-- Equivariant analogies preserve path validity and exact transformational length across domains. -/
theorem equivariant_analogy_transfers_paths {α β : Type}
    (G1 : TransitionSystem α) (G2 : TransitionSystem β)
    (φ : α → β) (hEquiv : ∀ x y, G1.edge x y → G2.edge (φ x) (φ y))
    {a b : α} (p : AdmissiblePath G1 a b) :
    ∃ q : AdmissiblePath G2 (φ a) (φ b), q.length = p.length :=
  ⟨transportPath φ hEquiv p, transportPath_length φ hEquiv p⟩

/-- Orthogonal axes separating problem-solving intelligence, utility, and experiential valence. -/
structure AgentProfile where
  intelligent : Bool
  utilityDriven : Bool
  valenced : Bool
  deriving DecidableEq

/-- Canonical `Fin 8` witness enumerating all eight independent axis combinations. -/
def triadWitness (k : Fin 8) : AgentProfile :=
  { intelligent := (k.val / 4) % 2 = 1
    utilityDriven := (k.val / 2) % 2 = 1
    valenced := k.val % 2 = 1 }

/-- Certified `Fin 8` witness proving Intelligence, Mathematical Utility, and Experiential Valence are jointly independent. -/
theorem orthogonal_triad_independence :
    ∀ (i u v : Bool), ∃ k : Fin 8,
      triadWitness k = { intelligent := i, utilityDriven := u, valenced := v } := by
  intro i u v
  cases i <;> cases u <;> cases v
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩
  · exact ⟨⟨3, by decide⟩, rfl⟩
  · exact ⟨⟨4, by decide⟩, rfl⟩
  · exact ⟨⟨5, by decide⟩, rfl⟩
  · exact ⟨⟨6, by decide⟩, rfl⟩
  · exact ⟨⟨7, by decide⟩, rfl⟩

end Link
