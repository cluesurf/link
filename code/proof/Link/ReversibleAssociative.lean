set_option autoImplicit false

namespace Link

/-- Addition modulo 3 on `Fin 3`. -/
def mod3Add (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Subtraction modulo 3 on `Fin 3`. -/
def mod3Sub (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + (3 - b.val)) % 3, Nat.mod_lt _ (by decide)⟩

/-- Multiplication modulo 3 on `Fin 3`. -/
def mod3Mul (a b : Fin 3) : Fin 3 :=
  ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Reversible ternary associative embedding `U_R(x, y) = (x, (y + R(x)) mod 3)`. -/
def reversibleEmbed {α : Type} (R : α → Fin 3) (p : α × Fin 3) : α × Fin 3 :=
  (p.1, mod3Add p.2 (R p.1))

/-- Explicit inverse `U_R⁻¹(x, y) = (x, (y - R(x)) mod 3)`. -/
def reversibleEmbedInv {α : Type} (R : α → Fin 3) (p : α × Fin 3) : α × Fin 3 :=
  (p.1, mod3Sub p.2 (R p.1))

/-- Pure Lean-core injectivity predicate. -/
def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ a b, f a = f b → a = b

/-- Pure Lean-core surjectivity predicate. -/
def IsSurjective {α β : Type} (f : α → β) : Prop :=
  ∀ y, ∃ x, f x = y

/-- Pure Lean-core bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  IsInjective f ∧ IsSurjective f

/-- Exact left inverse of `U_R` for any (possibly non-injective) retrieval map `R`. -/
theorem reversibleEmbed_left_inverse {α : Type} (R : α → Fin 3) (p : α × Fin 3) :
    reversibleEmbedInv R (reversibleEmbed R p) = p := by
  rcases p with ⟨x, y⟩
  dsimp only [reversibleEmbed, reversibleEmbedInv]
  apply congrArg (Prod.mk x)
  apply Fin.ext
  dsimp [mod3Add, mod3Sub]
  have hy : y.val < 3 := y.isLt
  have hr : (R x).val < 3 := (R x).isLt
  omega

/-- Exact right inverse of `U_R` for any retrieval map `R`. -/
theorem reversibleEmbed_right_inverse {α : Type} (R : α → Fin 3) (p : α × Fin 3) :
    reversibleEmbed R (reversibleEmbedInv R p) = p := by
  rcases p with ⟨x, y⟩
  dsimp only [reversibleEmbed, reversibleEmbedInv]
  apply congrArg (Prod.mk x)
  apply Fin.ext
  dsimp [mod3Add, mod3Sub]
  have hy : y.val < 3 := y.isLt
  have hr : (R x).val < 3 := (R x).isLt
  omega

/-- Order-3 periodicity `U_R³ = I` for every retrieval map `R`. -/
theorem reversibleEmbed_order_three {α : Type} (R : α → Fin 3) (p : α × Fin 3) :
    reversibleEmbed R (reversibleEmbed R (reversibleEmbed R p)) = p := by
  rcases p with ⟨x, y⟩
  dsimp only [reversibleEmbed]
  apply congrArg (Prod.mk x)
  apply Fin.ext
  dsimp [mod3Add]
  have hy : y.val < 3 := y.isLt
  have hr : (R x).val < 3 := (R x).isLt
  omega

/-- Strictly non-injective many-to-one retrieval witness on `Fin 3`. -/
def manyToOneRetrieval (x : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

/-- A strictly non-injective retrieval map embeds into a strict bijection `U_R`. -/
theorem reversibleEmbed_bijective_for_noninjective_R :
    (¬ IsInjective manyToOneRetrieval) ∧
    IsBijective (reversibleEmbed manyToOneRetrieval) := by
  constructor
  · intro hInj
    have hEq : manyToOneRetrieval ⟨0, by decide⟩ = manyToOneRetrieval ⟨1, by decide⟩ := rfl
    have h01 : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := hInj _ _ hEq
    cases h01
  · constructor
    · intro a b hEq
      have hInv := congrArg (reversibleEmbedInv manyToOneRetrieval) hEq
      rw [reversibleEmbed_left_inverse, reversibleEmbed_left_inverse] at hInv
      exact hInv
    · intro y
      exact ⟨reversibleEmbedInv manyToOneRetrieval y, reversibleEmbed_right_inverse manyToOneRetrieval y⟩

/-- Slow weight-adaptation gate triggered only when working state and memory align at `(2, 2)`. -/
def slowWeightDelta (x m : Fin 3) : Fin 3 :=
  if x.val = 2 ∧ m.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Effective fast computation `C_w(x, m)` realized by coupling parameter `w`. -/
def effectiveCompute (x m w : Fin 3) : Fin 3 :=
  mod3Add x (mod3Mul w (mod3Add m ⟨1, by decide⟩))

/-- Single immutable global tripartite update `F(x, m, w) = (x', m', w')`. -/
def fixedLawTripartite (s : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  let (x, m, w) := s
  let x' := effectiveCompute x m w
  let m' := mod3Add m (mod3Mul w x')
  let w' := mod3Add w (slowWeightDelta x' m')
  (x', m', w')

/-- Exact explicit inverse `F⁻¹(x', m', w')` recovering `(x, m, w)`. -/
def fixedLawTripartiteInv (s : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  let (x', m', w') := s
  let w := mod3Sub w' (slowWeightDelta x' m')
  let m := mod3Sub m' (mod3Mul w x')
  let x := mod3Sub x' (mod3Mul w (mod3Add m ⟨1, by decide⟩))
  (x, m, w)

private theorem mod3Sub_mod3Add (a b : Fin 3) : mod3Sub (mod3Add a b) b = a := by
  apply Fin.ext
  dsimp [mod3Add, mod3Sub]
  have ha : a.val < 3 := a.isLt
  have hb : b.val < 3 := b.isLt
  omega

private theorem mod3Add_mod3Sub (a b : Fin 3) : mod3Add (mod3Sub a b) b = a := by
  apply Fin.ext
  dsimp [mod3Add, mod3Sub]
  have ha : a.val < 3 := a.isLt
  have hb : b.val < 3 := b.isLt
  omega

/-- The immutable tripartite law `F(x, m, w)` is globally bijective. -/
theorem fixedLaw_tripartite_bijective :
    IsBijective fixedLawTripartite := by
  have hLeft : ∀ s, fixedLawTripartiteInv (fixedLawTripartite s) = s := by
    intro ⟨x, m, w⟩
    dsimp only [fixedLawTripartite, fixedLawTripartiteInv, effectiveCompute]
    simp only [mod3Sub_mod3Add]
  have hRight : ∀ s, fixedLawTripartite (fixedLawTripartiteInv s) = s := by
    intro ⟨x', m', w'⟩
    dsimp only [fixedLawTripartite, fixedLawTripartiteInv, effectiveCompute]
    simp only [mod3Add_mod3Sub]
  constructor
  · intro a b hEq
    have hInv := congrArg fixedLawTripartiteInv hEq
    rw [hLeft, hLeft] at hInv
    exact hInv
  · intro y
    exact ⟨fixedLawTripartiteInv y, hRight y⟩

/-- Changing only slow coupling `w` under fixed `F` realizes distinct effective behaviors `C_{w₁} ≠ C_{w₂}`. -/
theorem fixedLaw_tripartite_realizes_distinct_behaviors :
    ∃ (x m w1 w2 : Fin 3),
      w1 ≠ w2 ∧
      (fixedLawTripartite (x, m, w1)).1 ≠ (fixedLawTripartite (x, m, w2)).1 := by
  refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ?_, ?_⟩
  · decide
  · decide

/-- Deterministic global bijection on `Fin 4`. -/
def globalShift4 (s : Fin 4) : Fin 4 :=
  ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Explicit inverse of `globalShift4`. -/
def globalShift4Inv (s : Fin 4) : Fin 4 :=
  ⟨(s.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

/-- Coarse partial observation collapsing 4 microscopic states into 2 macro observations. -/
def coarseObserve4 (s : Fin 4) : Fin 2 :=
  ⟨s.val / 2, by
    have hs : s.val < 4 := s.isLt
    omega⟩

/-- Globally deterministic bijective dynamics paired with partial observation yields local branching. -/
theorem deterministic_global_partial_observation_branching :
    IsBijective globalShift4 ∧
    ∃ (s1 s2 : Fin 4),
      coarseObserve4 s1 = coarseObserve4 s2 ∧
      coarseObserve4 (globalShift4 s1) ≠ coarseObserve4 (globalShift4 s2) := by
  constructor
  · have hL : ∀ s, globalShift4Inv (globalShift4 s) = s := by
      intro s
      apply Fin.ext
      dsimp [globalShift4, globalShift4Inv]
      have hs : s.val < 4 := s.isLt
      omega
    have hR : ∀ s, globalShift4 (globalShift4Inv s) = s := by
      intro s
      apply Fin.ext
      dsimp [globalShift4, globalShift4Inv]
      have hs : s.val < 4 := s.isLt
      omega
    constructor
    · intro a b hEq
      have hInv := congrArg globalShift4Inv hEq
      rw [hL, hL] at hInv
      exact hInv
    · intro y
      exact ⟨globalShift4Inv y, hR y⟩
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩

end Link
