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
  exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hk

/-!
## Labeled Equivariant Analogy with Action Labels, Costs, and Goal Preservation
-/

/-- Weighted labeled transition system with explicit action labels, step costs, and goal predicate. -/
structure LabeledSystem (S A : Type) where
  step : S → A → S → Prop
  cost : S → A → Nat
  goal : S → Bool

/-- Action-labeled admissible path from `a` to `b` in a `LabeledSystem`. -/
inductive LabeledPath {S A : Type} (L : LabeledSystem S A) : S → S → Type where
  | nil (s : S) : LabeledPath L s s
  | cons {u v w : S} (act : A) (hStep : L.step u act v) (rest : LabeledPath L v w) : LabeledPath L u w

/-- Sequence of action labels executed along a `LabeledPath`. -/
def LabeledPath.actions {S A : Type} {L : LabeledSystem S A} {a b : S} :
    LabeledPath L a b → List A
  | .nil _ => []
  | .cons act _ rest => act :: rest.actions

/-- Number of steps in a `LabeledPath`. -/
def LabeledPath.length {S A : Type} {L : LabeledSystem S A} {a b : S} :
    LabeledPath L a b → Nat
  | .nil _ => 0
  | .cons _ _ rest => rest.length + 1

/-- Exact additive execution cost along a `LabeledPath`. -/
def LabeledPath.totalCost {S A : Type} {L : LabeledSystem S A} {a b : S} :
    LabeledPath L a b → Nat
  | .nil _ => 0
  | .cons (u := u) act _ rest => L.cost u act + rest.totalCost

/-- Transport a labeled path across an equivariant state-and-action morphism `(φ, ψ)`. -/
def transportLabeledPath {S1 A1 S2 A2 : Type}
    {L1 : LabeledSystem S1 A1} {L2 : LabeledSystem S2 A2}
    (φ : S1 → S2) (ψ : A1 → A2)
    (hStepEquiv : ∀ s a s', L1.step s a s' → L2.step (φ s) (ψ a) (φ s'))
    {a b : S1} : LabeledPath L1 a b → LabeledPath L2 (φ a) (φ b)
  | .nil s => .nil (φ s)
  | .cons act h rest =>
    .cons (ψ act) (hStepEquiv _ _ _ h) (transportLabeledPath φ ψ hStepEquiv rest)

private theorem transportLabeledPath_actions {S1 A1 S2 A2 : Type}
    {L1 : LabeledSystem S1 A1} {L2 : LabeledSystem S2 A2}
    (φ : S1 → S2) (ψ : A1 → A2)
    (hStepEquiv : ∀ s a s', L1.step s a s' → L2.step (φ s) (ψ a) (φ s'))
    {a b : S1} (p : LabeledPath L1 a b) :
    (transportLabeledPath φ ψ hStepEquiv p).actions = p.actions.map ψ := by
  induction p with
  | nil _ => rfl
  | cons act _ rest ih =>
    show ψ act :: (transportLabeledPath φ ψ hStepEquiv rest).actions = ψ act :: rest.actions.map ψ
    exact congrArg (List.cons (ψ act)) ih

private theorem transportLabeledPath_length {S1 A1 S2 A2 : Type}
    {L1 : LabeledSystem S1 A1} {L2 : LabeledSystem S2 A2}
    (φ : S1 → S2) (ψ : A1 → A2)
    (hStepEquiv : ∀ s a s', L1.step s a s' → L2.step (φ s) (ψ a) (φ s'))
    {a b : S1} (p : LabeledPath L1 a b) :
    (transportLabeledPath φ ψ hStepEquiv p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ rest ih =>
    show (transportLabeledPath φ ψ hStepEquiv rest).length + 1 = rest.length + 1
    exact congrArg Nat.succ ih

private theorem transportLabeledPath_cost {S1 A1 S2 A2 : Type}
    {L1 : LabeledSystem S1 A1} {L2 : LabeledSystem S2 A2}
    (φ : S1 → S2) (ψ : A1 → A2)
    (hStepEquiv : ∀ s a s', L1.step s a s' → L2.step (φ s) (ψ a) (φ s'))
    (hCostEquiv : ∀ s a, L2.cost (φ s) (ψ a) = L1.cost s a)
    {a b : S1} (p : LabeledPath L1 a b) :
    (transportLabeledPath φ ψ hStepEquiv p).totalCost = p.totalCost := by
  induction p with
  | nil _ => rfl
  | @cons u _ _ act _ rest ih =>
    show L2.cost (φ u) (ψ act) + (transportLabeledPath φ ψ hStepEquiv rest).totalCost =
      L1.cost u act + rest.totalCost
    rw [hCostEquiv u act, ih]

/-- Equivariant analogies `(φ, ψ)` preserve labeled transition validity, action-sequence equivariance (`q.actions = p.actions.map ψ`), exact step length, exact additive execution cost, and goal satisfaction (`L2.goal (φ g) = true`). -/
theorem equivariant_analogy_transfers_paths {S1 A1 S2 A2 : Type}
    (L1 : LabeledSystem S1 A1) (L2 : LabeledSystem S2 A2)
    (φ : S1 → S2) (ψ : A1 → A2)
    (hStepEquiv : ∀ s a s', L1.step s a s' → L2.step (φ s) (ψ a) (φ s'))
    (hCostEquiv : ∀ s a, L2.cost (φ s) (ψ a) = L1.cost s a)
    (hGoalEquiv : ∀ s, L1.goal s = true → L2.goal (φ s) = true)
    {a g : S1} (p : LabeledPath L1 a g) (hGoal : L1.goal g = true) :
    L2.goal (φ g) = true ∧
    ∃ q : LabeledPath L2 (φ a) (φ g),
      q.actions = p.actions.map ψ ∧
      q.length = p.length ∧
      q.totalCost = p.totalCost :=
  ⟨hGoalEquiv g hGoal,
   transportLabeledPath φ ψ hStepEquiv p,
   transportLabeledPath_actions φ ψ hStepEquiv p,
   transportLabeledPath_length φ ψ hStepEquiv p,
   transportLabeledPath_cost φ ψ hStepEquiv hCostEquiv p⟩

/-!
## Operationally Grounded Triad Independence (Intelligence vs Scalar Utility vs Valence)
-/

/-- Concrete finite dynamical system pairing a deterministic transition policy on `Fin 4` with an experiential valence channel `Fin 4 → Int`. -/
structure OperationalAgent where
  policy : Fin 4 → Fin 4
  valence : Fin 4 → Int

/-- Benchmark goal predicate on `Fin 4` targeting state `1`. -/
def triadGoal (s : Fin 4) : Bool :=
  s.val == 1

/-- Iterate a deterministic policy for `t` steps from `s`. -/
def iterPolicy (pol : Fin 4 → Fin 4) : Nat → Fin 4 → Fin 4
  | 0, s => s
  | t + 1, s => iterPolicy pol t (pol s)

/-- Reachability from initial state `0` along the orbit of policy `pol`. -/
def PolicyReachable (pol : Fin 4 → Fin 4) (s : Fin 4) : Prop :=
  ∃ t : Nat, iterPolicy pol t ⟨0, by decide⟩ = s

/-- Operational intelligence `I_B`: the policy reaches a verified goal from start state `0` within budget `B = 2`. -/
def SolvesBenchmark (pol : Fin 4 → Fin 4) : Prop :=
  ∃ t : Nat, t ≤ 2 ∧ triadGoal (iterPolicy pol t ⟨0, by decide⟩) = true

/-- Strict scalar utility maximization restricted strictly to REACHABLE states: there exists a scalar
    utility function `U : Fin 4 → Nat` strictly increased by every non-fixed policy step along the
    reachable orbit from start state `0` (so unreachable dead cycles can never falsify utility). -/
def AdmitsStrictScalarUtility (pol : Fin 4 → Fin 4) : Prop :=
  ∃ U : Fin 4 → Nat, ∀ s : Fin 4, PolicyReachable pol s → pol s ≠ s → U s < U (pol s)

/-- Non-trivial experiential valence channel containing both negative (pain) and positive (pleasure) states. -/
def HasNontrivialValence (val : Fin 4 → Int) : Prop :=
  (∃ s1 : Fin 4, val s1 < 0) ∧ (∃ s2 : Fin 4, 0 < val s2)

private def f0 : Fin 4 := ⟨0, by decide⟩
private def f1 : Fin 4 := ⟨1, by decide⟩
private def f2 : Fin 4 := ⟨2, by decide⟩
private def f3 : Fin 4 := ⟨3, by decide⟩

/-- Policy solving benchmark (`0 → 1 → 1`) with strict scalar utility (`U 0 = 0 < U 1 = 1`). -/
private def polTT (s : Fin 4) : Fin 4 :=
  match s.val with
  | 1 => f1
  | _ => f1

/-- Policy solving benchmark (`0 → 1` at `t = 1 ≤ 2`) while cycling between reachable patrol states (`1 ↔ 2`: `0 → 1 → 2 → 1 → ...`),
    differing from `polTT` on reachable state `t = 2` (`f2 ≠ f1`) and refuting strict scalar utility directly on reachable states. -/
private def polTF (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => f1
  | 1 => f2
  | 2 => f1
  | _ => f1

/-- Policy failing benchmark (`0 → 2 → 3 → 3`) while maximizing strict scalar utility (`U 0 = 0 < U 2 = 1 < U 3 = 2`). -/
private def polFT (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => f2
  | 1 => f3
  | 2 => f3
  | _ => f3

/-- Policy failing both benchmark and scalar utility via a reachable off-goal 2-cycle (`0 ↔ 2`). -/
private def polFF (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => f2
  | 2 => f0
  | _ => s

private def neutralValence (_ : Fin 4) : Int := 0

private def signedValence (s : Fin 4) : Int :=
  match s.val with
  | 0 => -1
  | 1 => 1
  | _ => 0

private theorem polTT_solves : SolvesBenchmark polTT :=
  ⟨1, Nat.le_succ 1, rfl⟩

private theorem polTT_utility : AdmitsStrictScalarUtility polTT := by
  refine ⟨fun s => if s.val = 1 then 1 else 0, ?_⟩
  intro s _ hne
  match s with
  | ⟨0, _⟩ => exact Nat.zero_lt_one
  | ⟨1, _⟩ => exact False.elim (hne rfl)
  | ⟨2, _⟩ => exact Nat.zero_lt_one
  | ⟨3, _⟩ => exact Nat.zero_lt_one

private theorem polTF_solves : SolvesBenchmark polTF :=
  ⟨1, Nat.le_succ 1, rfl⟩

private theorem polTF_no_utility : ¬ AdmitsStrictScalarUtility polTF := by
  intro ⟨U, hU⟩
  have hReach1 : PolicyReachable polTF f1 := ⟨1, rfl⟩
  have hReach2 : PolicyReachable polTF f2 := ⟨2, rfl⟩
  have h12 : U f1 < U f2 := hU f1 hReach1 (by decide)
  have h21 : U f2 < U f1 := hU f2 hReach2 (by decide)
  exact Nat.lt_irrefl (U f1) (Nat.lt_trans h12 h21)

private theorem polFT_no_solves : ¬ SolvesBenchmark polFT := by
  intro ⟨t, ht, hG⟩
  match t with
  | 0 => cases hG
  | 1 => cases hG
  | 2 => cases hG
  | _ + 3 =>
    have hBad : ¬ (3 ≤ 2) := by decide
    exact hBad (Nat.le_trans (Nat.le_add_left 3 _) ht)

private theorem polFT_utility : AdmitsStrictScalarUtility polFT := by
  refine ⟨fun s => match s.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2, ?_⟩
  intro s _ hne
  match s with
  | ⟨0, _⟩ => exact Nat.zero_lt_one
  | ⟨1, _⟩ => exact Nat.lt_succ_self 1
  | ⟨2, _⟩ => exact Nat.lt_succ_self 1
  | ⟨3, _⟩ => exact False.elim (hne rfl)

private theorem polFF_no_solves : ¬ SolvesBenchmark polFF := by
  intro ⟨t, ht, hG⟩
  match t with
  | 0 => cases hG
  | 1 => cases hG
  | 2 => cases hG
  | _ + 3 =>
    have hBad : ¬ (3 ≤ 2) := by decide
    exact hBad (Nat.le_trans (Nat.le_add_left 3 _) ht)

private theorem polFF_no_utility : ¬ AdmitsStrictScalarUtility polFF := by
  intro ⟨U, hU⟩
  have hReach0 : PolicyReachable polFF f0 := ⟨0, rfl⟩
  have hReach2 : PolicyReachable polFF f2 := ⟨1, rfl⟩
  have h02 : U f0 < U f2 := hU f0 hReach0 (by decide)
  have h20 : U f2 < U f0 := hU f2 hReach2 (by decide)
  exact Nat.lt_irrefl (U f0) (Nat.lt_trans h02 h20)

private theorem neutralValence_false : ¬ HasNontrivialValence neutralValence := by
  intro ⟨⟨_, hNeg⟩, _⟩
  exact (by decide : ¬ ((0 : Int) < 0)) hNeg

private theorem signedValence_true : HasNontrivialValence signedValence :=
  ⟨⟨f0, by decide⟩, ⟨f1, by decide⟩⟩

/-- Operationally grounded triad independence theorem: explicit finite dynamical systems `(policy, valence)` inhabit all 8 combinations of operational problem-solving intelligence (`SolvesBenchmark`), reachable-orbit strict scalar utility maximization (`AdmitsStrictScalarUtility`, refuted directly on reachable patrol cycles `0 → 1 ↔ 2` rather than unreachable dead states), and non-trivial experiential valence (`HasNontrivialValence`). -/
theorem orthogonal_triad_independence :
    ∀ (i u v : Bool), ∃ sys : OperationalAgent,
      (SolvesBenchmark sys.policy ↔ i = true) ∧
      (AdmitsStrictScalarUtility sys.policy ↔ u = true) ∧
      (HasNontrivialValence sys.valence ↔ v = true) := by
  intro i u v
  cases i <;> cases u <;> cases v
  · exact ⟨⟨polFF, neutralValence⟩,
      ⟨fun h => False.elim (polFF_no_solves h), fun h => by cases h⟩,
      ⟨fun h => False.elim (polFF_no_utility h), fun h => by cases h⟩,
      ⟨fun h => False.elim (neutralValence_false h), fun h => by cases h⟩⟩
  · exact ⟨⟨polFF, signedValence⟩,
      ⟨fun h => False.elim (polFF_no_solves h), fun h => by cases h⟩,
      ⟨fun h => False.elim (polFF_no_utility h), fun h => by cases h⟩,
      ⟨fun _ => rfl, fun _ => signedValence_true⟩⟩
  · exact ⟨⟨polFT, neutralValence⟩,
      ⟨fun h => False.elim (polFT_no_solves h), fun h => by cases h⟩,
      ⟨fun _ => rfl, fun _ => polFT_utility⟩,
      ⟨fun h => False.elim (neutralValence_false h), fun h => by cases h⟩⟩
  · exact ⟨⟨polFT, signedValence⟩,
      ⟨fun h => False.elim (polFT_no_solves h), fun h => by cases h⟩,
      ⟨fun _ => rfl, fun _ => polFT_utility⟩,
      ⟨fun _ => rfl, fun _ => signedValence_true⟩⟩
  · exact ⟨⟨polTF, neutralValence⟩,
      ⟨fun _ => rfl, fun _ => polTF_solves⟩,
      ⟨fun h => False.elim (polTF_no_utility h), fun h => by cases h⟩,
      ⟨fun h => False.elim (neutralValence_false h), fun h => by cases h⟩⟩
  · exact ⟨⟨polTF, signedValence⟩,
      ⟨fun _ => rfl, fun _ => polTF_solves⟩,
      ⟨fun h => False.elim (polTF_no_utility h), fun h => by cases h⟩,
      ⟨fun _ => rfl, fun _ => signedValence_true⟩⟩
  · exact ⟨⟨polTT, neutralValence⟩,
      ⟨fun _ => rfl, fun _ => polTT_solves⟩,
      ⟨fun _ => rfl, fun _ => polTT_utility⟩,
      ⟨fun h => False.elim (neutralValence_false h), fun h => by cases h⟩⟩
  · exact ⟨⟨polTT, signedValence⟩,
      ⟨fun _ => rfl, fun _ => polTT_solves⟩,
      ⟨fun _ => rfl, fun _ => polTT_utility⟩,
      ⟨fun _ => rfl, fun _ => signedValence_true⟩⟩

end Link
