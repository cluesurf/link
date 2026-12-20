import Link.ProblemSpace
import Link.GameAndPolicy

set_option autoImplicit false

namespace Link

/-!
# Formal Foundation of Problem, Solution, and Intelligence

Canonical top-level ontology for Link Theory:
1. `Problem`: difference between a current state and a desired state region inside a
   directed state-and-transformation graph (`HasGap P := P.desired P.current = false`).
2. `Solution`: finite admissible path connecting the current state to a desired state
   (generalizing to a contingent feedback `PolicyTree` under partial observability).
3. `Intelligence`: resource-bounded capability (`I_B`) to construct, compress, revise,
   and traverse problem spaces under integer budgets `B = (B_steps, B_mem, B_dl)`.

Note on metering architecture:
`BoundedSolver` defines the abstract foundation record over `DetProblem`, while the
concrete witness theorems below derive `descriptionBits`, `discoverySteps`, and
`peakMemory` directly from explicit data structures (lookup tables, `natBitWidth`,
and executing BFS / quotient-walk / map-revision loops). Unbypassable runtime VM
metering for arbitrary external programs is enforced in Structure II (`Link.MinimalKernel`).
-/

/-!
## 0. Exact Prefix-Free Integer Bit-Width Helper
-/

/-- Exact minimum bit-width needed to encode any element of `Fin n` (`n ≤ 2 ^ natBitWidth n`). -/
def natBitWidth (n : Nat) : Nat :=
  if n ≤ 1 then 1 else Nat.log2 (n - 1) + 1

theorem natBitWidth_pos (n : Nat) : 1 ≤ natBitWidth n := by
  unfold natBitWidth
  split
  · exact Nat.le_refl 1
  · exact Nat.succ_le_succ (Nat.zero_le _)

theorem natBitWidth_capacity (n : Nat) : n ≤ 2 ^ natBitWidth n := by
  unfold natBitWidth
  split
  · have h2 : (2 ^ 1 : Nat) = 2 := by decide
    omega
  · rename_i h
    have hPos : n - 1 ≠ 0 := by omega
    have hLt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
      (Nat.log2_lt hPos).1 (Nat.lt_succ_self (Nat.log2 (n - 1)))
    omega

theorem natBitWidth_ge_two {m : Nat} (hm : 4 ≤ m) : 2 ≤ natBitWidth m := by
  unfold natBitWidth
  have hNot : ¬ m ≤ 1 := by omega
  simp only [hNot, ↓reduceIte]
  have hLog : 1 ≤ Nat.log2 (m - 1) := by
    have h2 : 2 ≤ m - 1 := by omega
    exact (Nat.le_log2 (by omega : m - 1 ≠ 0)).2 (by simpa using h2 : 2 ^ 1 ≤ m - 1)
  omega

theorem natBitWidth_rule_beats_table {m : Nat} (hm : 4 ≤ m) :
    natBitWidth m + 1 < (m - 1) * natBitWidth m := by
  have hW : 2 ≤ natBitWidth m := natBitWidth_ge_two hm
  have hM : 3 ≤ m - 1 := by omega
  have hMul : 3 * natBitWidth m ≤ (m - 1) * natBitWidth m := Nat.mul_le_mul_right _ hM
  omega

/-!
## 1. Core Definitions: ActionGraph, ActionPath, Problem, Solution, Solver, Budget
-/

/-- Directed state-and-transformation graph with primitive actions and exact integer step costs. -/
structure ActionGraph (S A : Type) where
  step : S → A → S → Prop
  cost : S → A → Nat

/-- Finite admissible path of action-labeled transitions inside an `ActionGraph`. -/
inductive ActionPath {S A : Type} (G : ActionGraph S A) : S → S → Type where
  | nil (s : S) : ActionPath G s s
  | cons {u v w : S} (act : A) (hStep : G.step u act v) (rest : ActionPath G v w) : ActionPath G u w

/-- Number of primitive action transitions along an `ActionPath`. -/
def ActionPath.length {S A : Type} {G : ActionGraph S A} {u v : S} :
    ActionPath G u v → Nat
  | .nil _ => 0
  | .cons _ _ rest => rest.length + 1

/-- Exact additive execution cost accumulated along an `ActionPath`. -/
def ActionPath.execCost {S A : Type} {G : ActionGraph S A} {u v : S} :
    ActionPath G u v → Nat
  | .nil _ => 0
  | .cons (u := u) act _ rest => G.cost u act + rest.execCost

/-- Action label sequence along an `ActionPath`. -/
def ActionPath.actions {S A : Type} {G : ActionGraph S A} {u v : S} :
    ActionPath G u v → List A
  | .nil _ => []
  | .cons act _ rest => act :: rest.actions

/-- Sequential composition of compatible admissible action paths. -/
def ActionPath.append {S A : Type} {G : ActionGraph S A} {u v w : S} :
    ActionPath G u v → ActionPath G v w → ActionPath G u w
  | .nil _, q => q
  | .cons act hStep rest, q => .cons act hStep (rest.append q)

theorem actionPath_append_length {S A : Type} {G : ActionGraph S A} {u v w : S}
    (p : ActionPath G u v) (q : ActionPath G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => exact (Nat.zero_add q.length).symm
  | cons _ _ rest ih =>
    show (rest.append q).length + 1 = (rest.length + 1) + q.length
    rw [ih, Nat.add_right_comm]

theorem actionPath_append_cost {S A : Type} {G : ActionGraph S A} {u v w : S}
    (p : ActionPath G u v) (q : ActionPath G v w) :
    (p.append q).execCost = p.execCost + q.execCost := by
  induction p with
  | nil _ => exact (Nat.zero_add q.execCost).symm
  | cons act _ rest ih =>
    show G.cost _ act + (rest.append q).execCost = (G.cost _ act + rest.execCost) + q.execCost
    rw [ih, Nat.add_assoc]

private def castPathStart {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) : ActionPath G u' v :=
  h ▸ p

private def castPathEnd {S A : Type} {G : ActionGraph S A} {u v v' : S}
    (h : v = v') (p : ActionPath G u v) : ActionPath G u v' :=
  h ▸ p

private theorem castPathStart_length {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) :
    (castPathStart h p).length = p.length := by
  subst h; rfl

private theorem castPathStart_execCost {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) :
    (castPathStart h p).execCost = p.execCost := by
  subst h; rfl

private theorem castPathStart_actions {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) :
    (castPathStart h p).actions = p.actions := by
  subst h; rfl

private theorem castPathEnd_length {S A : Type} {G : ActionGraph S A} {u v v' : S}
    (h : v = v') (p : ActionPath G u v) :
    (castPathEnd h p).length = p.length := by
  subst h; rfl

private theorem castPathEnd_actions {S A : Type} {G : ActionGraph S A} {u v v' : S}
    (h : v = v') (p : ActionPath G u v) :
    (castPathEnd h p).actions = p.actions := by
  subst h; rfl

/-- A formal `Problem`: a state-and-transformation graph, a current state, and a desired state region. -/
structure Problem (S A : Type) where
  graph : ActionGraph S A
  current : S
  desired : S → Bool

/-- Non-trivial problem gap: the current state does not yet satisfy the desired state predicate. -/
def HasGap {S A : Type} (P : Problem S A) : Prop :=
  P.desired P.current = false

/-- A formal `Solution` to `P`: an admissible path from `P.current` to a state satisfying `P.desired`. -/
structure Solution {S A : Type} (P : Problem S A) where
  target : S
  path : ActionPath P.graph P.current target
  reachesDesired : P.desired target = true

/-- A problem is solvable iff there exists at least one valid `Solution`. -/
def Solvable {S A : Type} (P : Problem S A) : Prop :=
  Nonempty (Solution P)

/-- Deterministic partial transition graph with exact integer step costs. -/
structure DetGraph (S A : Type) where
  next : S → A → Option S
  cost : S → A → Nat

/-- View a deterministic partial graph as an `ActionGraph`. -/
def DetGraph.toActionGraph {S A : Type} (G : DetGraph S A) : ActionGraph S A where
  step s a s' := G.next s a = some s'
  cost := G.cost

/-- Execute a finite action list deterministically from state `s`. -/
def execActions {S A : Type} (G : DetGraph S A) : S → List A → Option S
  | s, [] => some s
  | s, a :: rest =>
    match G.next s a with
    | none => none
    | some s' => execActions G s' rest

/-- Constructively lift any successful deterministic execution into an `ActionPath`. -/
def execActionsToPath {S A : Type} (G : DetGraph S A) :
    (s t : S) → (acts : List A) → execActions G s acts = some t →
    ActionPath G.toActionGraph s t
  | s, t, [], h => by
    simp only [execActions] at h
    injection h with hEq
    subst hEq
    exact .nil s
  | s, t, a :: rest, h => by
    simp only [execActions] at h
    cases hStep : G.next s a with
    | none =>
      rw [hStep] at h
      cases h
    | some s' =>
      rw [hStep] at h
      exact .cons a hStep (execActionsToPath G s' t rest h)

/-- Deterministic problem over a partial deterministic action graph. -/
structure DetProblem (S A : Type) where
  graph : DetGraph S A
  current : S
  desired : S → Bool

/-- View a deterministic problem as a relational `Problem`. -/
def DetProblem.toProblem {S A : Type} (P : DetProblem S A) : Problem S A where
  graph := P.graph.toActionGraph
  current := P.current
  desired := P.desired

/-- Constructively lift a verified deterministic action plan into a formal `Solution`. -/
def detSolution {S A : Type} (P : DetProblem S A) (acts : List A) (t : S)
    (hExec : execActions P.graph P.current acts = some t)
    (hGoal : P.desired t = true) : Solution P.toProblem where
  target := t
  path := execActionsToPath P.graph P.current t acts hExec
  reachesDesired := hGoal

/-- Explicit integer multi-resource budget `B = (B_steps, B_mem, B_dl)`. -/
structure ResourceBudget where
  maxSteps : Nat
  maxMemory : Nat
  maxDescriptionBits : Nat

/-- Componentwise partial order on multi-resource budgets (`B1 ≤ B2`). -/
def ResourceBudget.le (B1 B2 : ResourceBudget) : Prop :=
  B1.maxSteps ≤ B2.maxSteps ∧
  B1.maxMemory ≤ B2.maxMemory ∧
  B1.maxDescriptionBits ≤ B2.maxDescriptionBits

/-- Metered deterministic solver on a class of deterministic problems. -/
structure BoundedSolver (S A : Type) where
  descriptionBits : Nat
  solve : DetProblem S A → List A
  discoverySteps : DetProblem S A → Nat
  peakMemory : DetProblem S A → Nat

/-- Decidable check that solver `Ag` solves problem `P` within resource budget `B`. -/
def solvesWithinBudgetBool {S A : Type} (Ag : BoundedSolver S A) (B : ResourceBudget)
    (P : DetProblem S A) : Bool :=
  if Ag.descriptionBits ≤ B.maxDescriptionBits &&
     Ag.discoverySteps P ≤ B.maxSteps &&
     Ag.peakMemory P ≤ B.maxMemory then
    match execActions P.graph P.current (Ag.solve P) with
    | none => false
    | some t => P.desired t
  else
    false

/-- Propositional statement that solver `Ag` solves `P` within budget `B`. -/
def SolvesWithinBudget {S A : Type} (Ag : BoundedSolver S A) (B : ResourceBudget)
    (P : DetProblem S A) : Prop :=
  Ag.descriptionBits ≤ B.maxDescriptionBits ∧
  Ag.discoverySteps P ≤ B.maxSteps ∧
  Ag.peakMemory P ≤ B.maxMemory ∧
  ∃ t : S, execActions P.graph P.current (Ag.solve P) = some t ∧ P.desired t = true

theorem solvesWithinBudgetBool_eq_true_iff {S A : Type}
    (Ag : BoundedSolver S A) (B : ResourceBudget) (P : DetProblem S A) :
    solvesWithinBudgetBool Ag B P = true ↔ SolvesWithinBudget Ag B P := by
  unfold solvesWithinBudgetBool SolvesWithinBudget
  by_cases h1 : Ag.descriptionBits ≤ B.maxDescriptionBits
  · by_cases h2 : Ag.discoverySteps P ≤ B.maxSteps
    · by_cases h3 : Ag.peakMemory P ≤ B.maxMemory
      · have hCond : (Ag.descriptionBits ≤ B.maxDescriptionBits &&
            Ag.discoverySteps P ≤ B.maxSteps &&
            Ag.peakMemory P ≤ B.maxMemory) = true := by
          simp [h1, h2, h3]
        simp only [hCond, ↓reduceIte]
        cases hExec : execActions P.graph P.current (Ag.solve P) with
        | none =>
          constructor
          · intro hF; cases hF
          · rintro ⟨_, _, _, t, hEq, _⟩; cases hEq
        | some t =>
          constructor
          · intro hG
            exact ⟨h1, h2, h3, t, rfl, hG⟩
          · rintro ⟨_, _, _, t', hEq, hG⟩
            injection hEq with ht
            subst ht
            exact hG
      · have hCond : (Ag.descriptionBits ≤ B.maxDescriptionBits &&
            Ag.discoverySteps P ≤ B.maxSteps &&
            Ag.peakMemory P ≤ B.maxMemory) = false := by
          simp [h1, h2, h3]
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hF; cases hF
        · rintro ⟨_, _, h3', _⟩; exact absurd h3' h3
    · have hCond : (Ag.descriptionBits ≤ B.maxDescriptionBits &&
          Ag.discoverySteps P ≤ B.maxSteps &&
          Ag.peakMemory P ≤ B.maxMemory) = false := by
        simp [h1, h2]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hF; cases hF
      · rintro ⟨_, h2', _⟩; exact absurd h2' h2
  · have hCond : (Ag.descriptionBits ≤ B.maxDescriptionBits &&
        Ag.discoverySteps P ≤ B.maxSteps &&
        Ag.peakMemory P ≤ B.maxMemory) = false := by
      simp [h1]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hF; cases hF
    · rintro ⟨h1', _⟩; exact absurd h1' h1

/-- Exact integer numerator of resource-bounded capability `I_B(Ag, F) = capabilityCount / |F|` (for `|F| ≥ 1`). -/
def capabilityCount {S A : Type} (Ag : BoundedSolver S A) (B : ResourceBudget)
    (family : List (DetProblem S A)) : Nat :=
  (family.filter (solvesWithinBudgetBool Ag B)).length

theorem capabilityCount_le_length {S A : Type} (Ag : BoundedSolver S A) (B : ResourceBudget)
    (family : List (DetProblem S A)) :
    capabilityCount Ag B family ≤ family.length :=
  List.length_filter_le _ _

/-- Computable quotient/macro compression morphism between concrete and abstract action graphs. -/
structure SpaceCompression {S A Q AAbs : Type}
    (G : ActionGraph S A) (GAbs : ActionGraph Q AAbs)
    (GDes : S → Bool) (GDesAbs : Q → Bool) where
  project : S → Q
  goalSound : ∀ s : S, GDesAbs (project s) = true → GDes s = true
  liftStep : ∀ (s : S) (aAbs : AAbs) (qMid : Q),
    GAbs.step (project s) aAbs qMid →
    Σ s' : S, ActionPath G s s' × PLift (project s' = qMid)

/-- Computably lift any abstract action path through a `SpaceCompression` into a concrete `ActionPath`. -/
def liftAbstractPath {S A Q AAbs : Type}
    {G : ActionGraph S A} {GAbs : ActionGraph Q AAbs}
    {GDes : S → Bool} {GDesAbs : Q → Bool}
    (C : SpaceCompression G GAbs GDes GDesAbs) :
    ∀ {q1 q2 : Q}, ActionPath GAbs q1 q2 → (s : S) →
      C.project s = q1 →
      Σ sEnd : S, ActionPath G s sEnd × PLift (C.project sEnd = q2)
  | _, _, .nil _, s, hProj =>
    ⟨s, .nil s, ⟨hProj⟩⟩
  | _, _, .cons aAbs hStep rest, s, hProj =>
    let hStep' : GAbs.step (C.project s) aAbs _ := hProj.symm ▸ hStep
    let ⟨sMid, p1, ⟨hMid⟩⟩ := C.liftStep s aAbs _ hStep'
    let ⟨sEnd, p2, ⟨hEnd⟩⟩ := liftAbstractPath C rest sMid hMid
    ⟨sEnd, p1.append p2, ⟨hEnd⟩⟩

/-- Computably lift an abstract `Solution` into a concrete `Solution` via `SpaceCompression`. -/
def liftAbstractSolution {S A Q AAbs : Type}
    {P : Problem S A} {PAbs : Problem Q AAbs}
    (C : SpaceCompression P.graph PAbs.graph P.desired PAbs.desired)
    (hCurr : C.project P.current = PAbs.current)
    (solAbs : Solution PAbs) : Solution P :=
  let ⟨sEnd, pConc, ⟨hEnd⟩⟩ := liftAbstractPath C solAbs.path P.current hCurr
  { target := sEnd
    path := pConc
    reachesDesired := C.goalSound sEnd (hEnd.symm ▸ solAbs.reachesDesired) }

private theorem liftAbstractPath_castPathEnd_length {S A Q AAbs : Type}
    {G : ActionGraph S A} {GAbs : ActionGraph Q AAbs}
    {GDes : S → Bool} {GDesAbs : Q → Bool}
    (C : SpaceCompression G GAbs GDes GDesAbs)
    {q1 q2 q2' : Q} (h : q2 = q2') (p : ActionPath GAbs q1 q2) (s : S) (hProj : C.project s = q1) :
    (liftAbstractPath C (castPathEnd h p) s hProj).2.1.length =
      (liftAbstractPath C p s hProj).2.1.length := by
  subst h; rfl

/-!
## 2. Theorem 1: Substrate-Independence (Problem & Solution Isomorphism Invariance)
-/

/-- Exact structural isomorphism between two `Problem` instances over arbitrary state/action carriers. -/
structure ProblemIso {S1 A1 S2 A2 : Type} (P1 : Problem S1 A1) (P2 : Problem S2 A2) where
  mapState : S1 → S2
  invState : S2 → S1
  invLeft : ∀ s : S1, invState (mapState s) = s
  invRight : ∀ s : S2, mapState (invState s) = s
  mapAction : A1 → A2
  invAction : A2 → A1
  actLeft : ∀ a : A1, invAction (mapAction a) = a
  actRight : ∀ a : A2, mapAction (invAction a) = a
  presCurrent : mapState P1.current = P2.current
  presDesired : ∀ s : S1, P2.desired (mapState s) = P1.desired s
  presStepFwd : ∀ u a v, P1.graph.step u a v → P2.graph.step (mapState u) (mapAction a) (mapState v)
  presStepBwd : ∀ u a v, P2.graph.step u a v → P1.graph.step (invState u) (invAction a) (invState v)
  presCostFwd : ∀ u a, P2.graph.cost (mapState u) (mapAction a) = P1.graph.cost u a

/-- Transport an admissible `ActionPath` forward across a `ProblemIso`. -/
def transportActionPath {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S1} :
    ActionPath P1.graph u v → ActionPath P2.graph (iso.mapState u) (iso.mapState v)
  | .nil s => .nil (iso.mapState s)
  | .cons act hStep rest =>
    .cons (iso.mapAction act) (iso.presStepFwd _ act _ hStep) (transportActionPath iso rest)

theorem transportActionPath_length {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S1} (p : ActionPath P1.graph u v) :
    (transportActionPath iso p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ rest ih =>
    show (transportActionPath iso rest).length + 1 = rest.length + 1
    rw [ih]

theorem transportActionPath_execCost {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S1} (p : ActionPath P1.graph u v) :
    (transportActionPath iso p).execCost = p.execCost := by
  induction p with
  | nil _ => rfl
  | cons act _ rest ih =>
    show P2.graph.cost (iso.mapState _) (iso.mapAction act) + (transportActionPath iso rest).execCost =
         P1.graph.cost _ act + rest.execCost
    rw [iso.presCostFwd, ih]

theorem transportActionPath_actions {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S1} (p : ActionPath P1.graph u v) :
    (transportActionPath iso p).actions = p.actions.map iso.mapAction := by
  induction p with
  | nil _ => rfl
  | cons act _ rest ih =>
    show iso.mapAction act :: (transportActionPath iso rest).actions =
         iso.mapAction act :: rest.actions.map iso.mapAction
    rw [ih]

/-- Transport an admissible `ActionPath` backward across a `ProblemIso`. -/
def untransportActionPath {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S2} :
    ActionPath P2.graph u v → ActionPath P1.graph (iso.invState u) (iso.invState v)
  | .nil s => .nil (iso.invState s)
  | .cons act hStep rest =>
    .cons (iso.invAction act) (iso.presStepBwd _ act _ hStep) (untransportActionPath iso rest)

theorem untransportActionPath_length {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S2} (p : ActionPath P2.graph u v) :
    (untransportActionPath iso p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ rest ih =>
    show (untransportActionPath iso rest).length + 1 = rest.length + 1
    rw [ih]

theorem untransportActionPath_execCost {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S2} (p : ActionPath P2.graph u v) :
    (untransportActionPath iso p).execCost = p.execCost := by
  induction p with
  | nil _ => rfl
  | @cons x _ _ act _ rest ih =>
    show P1.graph.cost (iso.invState x) (iso.invAction act) + (untransportActionPath iso rest).execCost =
         P2.graph.cost x act + rest.execCost
    have hCost : P1.graph.cost (iso.invState x) (iso.invAction act) = P2.graph.cost x act := by
      have h := iso.presCostFwd (iso.invState x) (iso.invAction act)
      rw [iso.invRight x, iso.actRight act] at h
      exact h.symm
    rw [hCost, ih]

theorem untransportActionPath_actions {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) {u v : S2} (p : ActionPath P2.graph u v) :
    (untransportActionPath iso p).actions = p.actions.map iso.invAction := by
  induction p with
  | nil _ => rfl
  | cons act _ rest ih =>
    show iso.invAction act :: (untransportActionPath iso rest).actions =
         iso.invAction act :: rest.actions.map iso.invAction
    rw [ih]

/-- Transport a `Solution` forward across a `ProblemIso`. -/
def transportSolution {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) (sol : Solution P1) : Solution P2 where
  target := iso.mapState sol.target
  path := castPathStart iso.presCurrent (transportActionPath iso sol.path)
  reachesDesired := by
    rw [iso.presDesired]
    exact sol.reachesDesired

/-- Transport a `Solution` backward across a `ProblemIso`. -/
def untransportSolution {S1 A1 S2 A2 : Type} {P1 : Problem S1 A1} {P2 : Problem S2 A2}
    (iso : ProblemIso P1 P2) (sol : Solution P2) : Solution P1 where
  target := iso.invState sol.target
  path := castPathStart
    (by rw [← iso.presCurrent, iso.invLeft])
    (untransportActionPath iso sol.path)
  reachesDesired := by
    have h := iso.presDesired (iso.invState sol.target)
    rw [iso.invRight] at h
    rw [← h]
    exact sol.reachesDesired

/-- **Theorem 1 (`problem_solution_isomorphism_invariance`)**:
    Under any structural `ProblemIso` between arbitrary state/action carriers (silicon,
    biological, or abstract discrete structures), `HasGap` and `Solvable` are strictly
    invariant, solutions transport bijectively in both directions with identical path
    length, execution cost, mapped action lists, and round-trip target/action identity. -/
theorem problem_solution_isomorphism_invariance
    {S1 A1 S2 A2 : Type} (P1 : Problem S1 A1) (P2 : Problem S2 A2)
    (iso : ProblemIso P1 P2) :
    (HasGap P1 ↔ HasGap P2) ∧
    (Solvable P1 ↔ Solvable P2) ∧
    (∀ sol1 : Solution P1,
      let sol2 := transportSolution iso sol1
      let roundTrip := untransportSolution iso sol2
      sol2.path.length = sol1.path.length ∧
      sol2.path.execCost = sol1.path.execCost ∧
      sol2.path.actions = sol1.path.actions.map iso.mapAction ∧
      roundTrip.target = sol1.target ∧
      roundTrip.path.actions = sol1.path.actions) ∧
    (∀ sol2 : Solution P2,
      let sol1 := untransportSolution iso sol2
      let roundTrip := transportSolution iso sol1
      sol1.path.length = sol2.path.length ∧
      sol1.path.execCost = sol2.path.execCost ∧
      sol1.path.actions = sol2.path.actions.map iso.invAction ∧
      roundTrip.target = sol2.target ∧
      roundTrip.path.actions = sol2.path.actions) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HasGap
    rw [← iso.presCurrent, iso.presDesired]
  · constructor
    · rintro ⟨sol1⟩
      exact ⟨transportSolution iso sol1⟩
    · rintro ⟨sol2⟩
      exact ⟨untransportSolution iso sol2⟩
  · intro sol1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [transportSolution, castPathStart_length, transportActionPath_length]
    · simp only [transportSolution, castPathStart_execCost, transportActionPath_execCost]
    · simp only [transportSolution, castPathStart_actions, transportActionPath_actions]
    · simp only [untransportSolution, transportSolution, iso.invLeft]
    · simp only [untransportSolution, transportSolution, castPathStart_actions,
        untransportActionPath_actions, transportActionPath_actions, List.map_map]
      have hComp : (iso.invAction ∘ iso.mapAction) = id := by
        funext a; exact iso.actLeft a
      rw [hComp, List.map_id]
  · intro sol2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [untransportSolution, castPathStart_length, untransportActionPath_length]
    · simp only [untransportSolution, castPathStart_execCost, untransportActionPath_execCost]
    · simp only [untransportSolution, castPathStart_actions, untransportActionPath_actions]
    · simp only [transportSolution, untransportSolution, iso.invRight]
    · simp only [transportSolution, untransportSolution, castPathStart_actions,
        transportActionPath_actions, untransportActionPath_actions, List.map_map]
      have hComp : (iso.mapAction ∘ iso.invAction) = id := by
        funext a; exact iso.actRight a
      rw [hComp, List.map_id]

/-!
## 3. Theorem 2: Anti-Lookup-Table Description-Length Obstruction vs Compact Solver
-/

/-- Enumerate all bitstrings of exact length `n` (size `2^n`). -/
private def foundationBitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (foundationBitStrings n).map (fun bs => false :: bs) ++
    (foundationBitStrings n).map (fun bs => true :: bs)

private theorem foundationBitStrings_length (n : Nat) : (foundationBitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [foundationBitStrings, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ, Nat.mul_two]

private theorem mem_foundationBitStrings :
    ∀ (bs : List Bool), bs ∈ foundationBitStrings bs.length
  | [] => by simp [foundationBitStrings]
  | b :: rest => by
    have ih := mem_foundationBitStrings rest
    simp only [List.length_cons, foundationBitStrings, List.mem_append, List.mem_map]
    cases b with
    | false => exact Or.inl ⟨rest, ih, rfl⟩
    | true => exact Or.inr ⟨rest, ih, rfl⟩

/-- Enumerate all bitstrings of length `≤ B` (size `2^(B + 1) - 1`). -/
private def foundationBitStringsUpTo : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => foundationBitStringsUpTo k ++ foundationBitStrings (k + 1)

private theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem foundationBitStringsUpTo_length (B : Nat) :
    (foundationBitStringsUpTo B).length = 2 ^ (B + 1) - 1 := by
  induction B with
  | zero => decide
  | succ k ih =>
    simp only [foundationBitStringsUpTo, List.length_append, ih, foundationBitStrings_length]
    have hPos : 1 ≤ 2 ^ (k + 1) := pow2_pos (k + 1)
    have hPow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

private theorem mem_foundationBitStringsUpTo :
    ∀ (B : Nat) (bs : List Bool), bs.length ≤ B → bs ∈ foundationBitStringsUpTo B
  | 0, bs, hLen => by
    cases bs with
    | nil => simp [foundationBitStringsUpTo]
    | cons _ _ => simp at hLen
  | k + 1, bs, hLen => by
    simp only [foundationBitStringsUpTo, List.mem_append]
    match Nat.decEq bs.length (k + 1) with
    | isTrue hEq => exact Or.inr (hEq ▸ mem_foundationBitStrings bs)
    | isFalse hEq => exact Or.inl (mem_foundationBitStringsUpTo k bs (by omega))

/-- Encode a Boolean table `f : Fin N → Bool` into its exact `N`-bit vector. -/
private def tableToBits : (N : Nat) → (Fin N → Bool) → List Bool
  | 0, _ => []
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ :: tableToBits k (fun i => f i.succ)

/-- Constructively decode an `N`-bit vector back into a table `Fin N → Bool`. -/
private def bitsToTable (N : Nat) (bs : List Bool) : Fin N → Bool :=
  fun i => bs.getD i.val false

private theorem tableToBits_bitsToTable :
    ∀ (N : Nat) (bs : List Bool), bs.length = N → tableToBits N (bitsToTable N bs) = bs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by cases h
  | k + 1, [], h => by cases h
  | k + 1, b :: rest, h => by
    simp only [List.length_cons] at h
    injection h with hRest
    simp only [tableToBits, bitsToTable, List.getD_cons_zero]
    have hTail : (fun i : Fin k => (b :: rest).getD i.succ.val false) = bitsToTable k rest := by
      funext i
      simp [bitsToTable]
    rw [hTail, tableToBits_bitsToTable k rest hRest]

private theorem exists_missing_bitstring_rec :
    ∀ (N : Nat) (L : List (List Bool)),
      L.length < 2 ^ N →
      ∃ bs : List Bool, bs.length = N ∧ bs ∉ L
  | 0, L, hLen => by
    cases L with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons _ _ => simp at hLen
  | k + 1, L, hLen => by
    let L0 := L.filterMap (fun bs => match bs with | false :: r => some r | _ => none)
    let L1 := L.filterMap (fun bs => match bs with | true :: r => some r | _ => none)
    have hSplit : L0.length + L1.length ≤ L.length := by
      clear hLen
      induction L with
      | nil => exact Nat.le_refl 0
      | cons hd tl ih =>
        cases hd with
        | nil =>
          simp only [L0, L1, List.filterMap_cons, List.length_cons] at ih ⊢
          omega
        | cons b rest =>
          cases b with
          | false =>
            simp only [L0, L1, List.filterMap_cons, List.length_cons] at ih ⊢
            omega
          | true =>
            simp only [L0, L1, List.filterMap_cons, List.length_cons] at ih ⊢
            omega
    have hPow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    match Nat.decLt L0.length (2 ^ k) with
    | isTrue h0 =>
      obtain ⟨r, hRLen, hRNot⟩ := exists_missing_bitstring_rec k L0 h0
      refine ⟨false :: r, by simp [hRLen], ?_⟩
      intro hMem
      apply hRNot
      exact List.mem_filterMap.2 ⟨false :: r, hMem, rfl⟩
    | isFalse h0 =>
      have h1 : L1.length < 2 ^ k := by omega
      obtain ⟨r, hRLen, hRNot⟩ := exists_missing_bitstring_rec k L1 h1
      refine ⟨true :: r, by simp [hRLen], ?_⟩
      intro hMem
      apply hRNot
      exact List.mem_filterMap.2 ⟨true :: r, hMem, rfl⟩

/-- Structured modular-offset graph on `2^k` states where action `true` increments `(s + 1) mod 2^k`. -/
def cyclicOffsetGraph (k : Nat) : DetGraph Nat Bool where
  next s a :=
    if a then some ((s + 1) % (2 ^ k)) else some s
  cost _ _ := 1

/-- Single instance in the `2^k` modular-offset problem family. -/
def cyclicOffsetProblem (k s : Nat) : DetProblem Nat Bool where
  graph := cyclicOffsetGraph k
  current := s
  desired t := decide (t = (s + 1) % (2 ^ k))

/-- Complete `2^k`-instance modular-offset family. -/
def cyclicOffsetFamily (k : Nat) : List (DetProblem Nat Bool) :=
  (List.range (2 ^ k)).map (cyclicOffsetProblem k)

/-- Explicit `2^k`-entry state-to-action lookup table over `0 .. 2^k - 1`. -/
def offsetLookupTable (k : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ k)).map (fun s => (s, true))

theorem offsetLookupTable_length (k : Nat) : (offsetLookupTable k).length = 2 ^ k := by
  simp [offsetLookupTable]

/-- Execute a concrete linear lookup in a `(state, action)` lookup table. -/
def lookupInTable : List (Nat × Bool) → Nat → Option Bool
  | [], _ => none
  | (key, act) :: rest, s => if key = s then some act else lookupInTable rest s

private theorem lookupInTable_map_range (n s : Nat) (hLt : s < n) :
    lookupInTable ((List.range n).map (fun x => (x, true))) s = some true := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append]
    have hApp : ∀ (L1 L2 : List (Nat × Bool)),
        lookupInTable L1 s = some true → lookupInTable (L1 ++ L2) s = some true := by
      intro L1 L2 h1
      induction L1 with
      | nil => cases h1
      | cons hd tl ihL =>
        rcases hd with ⟨key, act⟩
        simp only [List.cons_append, lookupInTable] at h1 ⊢
        match Nat.decEq key s with
        | isTrue hKey =>
          simp only [hKey, ↓reduceIte] at h1 ⊢
          exact h1
        | isFalse hKey =>
          simp only [hKey, ↓reduceIte] at h1 ⊢
          exact ihL h1
    match Nat.decLt s m with
    | isTrue hIn => exact hApp _ _ (ih hIn)
    | isFalse hIn =>
      have hEq : s = m := by omega
      subst hEq
      have hNone : ∀ (L : List (Nat × Bool)),
          (∀ p ∈ L, p.1 < s) → lookupInTable (L ++ [(s, true)]) s = some true := by
        intro L hAll
        induction L with
        | nil => simp [lookupInTable]
        | cons hd tl ihL =>
          rcases hd with ⟨key, act⟩
          have hLtKey : key < s := hAll (key, act) (by simp)
          have hNe : key ≠ s := by omega
          simp only [List.cons_append, lookupInTable, hNe, ↓reduceIte]
          exact ihL (fun p hp => hAll p (by simp [hp]))
      apply hNone
      intro p hp
      rcases List.mem_map.1 hp with ⟨x, hx, rfl⟩
      exact List.mem_range.1 hx

/-- Uniform `O(1)`-bit rule solver (zero `k` baked in): checks `desired` and emits `[true]`. -/
def compactOffsetSolver : BoundedSolver Nat Bool where
  descriptionBits := 1
  solve P := if P.desired P.current then [] else [true]
  discoverySteps _ := 1
  peakMemory _ := 1

/-- Explicit `2^k`-entry lookup-table solver: actually stores and queries `offsetLookupTable k`,
    with `descriptionBits` and `peakMemory` derived directly from `(offsetLookupTable k).length`. -/
def lookupTableOffsetSolver (k : Nat) : BoundedSolver Nat Bool where
  descriptionBits := (offsetLookupTable k).length
  solve P :=
    match lookupInTable (offsetLookupTable k) P.current with
    | some act => [act]
    | none => []
  discoverySteps _ := 1
  peakMemory _ := (offsetLookupTable k).length

private theorem count_filter_all_true {α : Type} (L : List α) (p : α → Bool)
    (hAll : ∀ x ∈ L, p x = true) :
    (L.filter p).length = L.length := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have hHd : p hd = true := hAll hd (by simp)
    simp only [List.filter_cons, hHd, ↓reduceIte, List.length_cons]
    rw [ih (fun x hx => hAll x (by simp [hx]))]

private theorem count_filter_all_false {α : Type} (L : List α) (p : α → Bool)
    (hAll : ∀ x ∈ L, p x = false) :
    (L.filter p).length = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have hHd : p hd = false := hAll hd (by simp)
    simp only [List.filter_cons, hHd]
    exact ih (fun x hx => hAll x (by simp [hx]))

/-- **Theorem 2 (`lookup_table_dl_obstruction_vs_compact_solver`)**:
    1. *Universal Pigeonhole DL Obstruction (all programs of length `≤ B_dl`)*: For any
       table size `N`, description-length cap `B_dl < N`, and deterministic decoder
       `decode : List Bool → Fin N → Bool`, there exists a target Boolean table
       `f : Fin N → Bool` unrepresentable by EVERY program of length `≤ B_dl`.
    2. *Real Lookup Table vs Uniform Compact Rule*: On the `2^k`-instance modular-offset
       family (`k ≥ 1`), the `2^k`-entry lookup table solver actually indexes
       `offsetLookupTable k` and solves every instance when unbounded, yet under budget
       `B = (1, 1, 2^k - 1)` its table size forces `0 / 2^k` capability while the uniform
       `1`-bit rule solver achieves `2^k / 2^k`. -/
theorem lookup_table_dl_obstruction_vs_compact_solver :
    (∀ (N B_dl : Nat) (decode : List Bool → Fin N → Bool),
      B_dl < N →
      ∃ f : Fin N → Bool, ∀ prog : List Bool, prog.length ≤ B_dl → decode prog ≠ f) ∧
    (∀ k : Nat, 1 ≤ k →
      let F := cyclicOffsetFamily k
      let B : ResourceBudget := ⟨1, 1, 2 ^ k - 1⟩
      let BUnbounded : ResourceBudget := ⟨1, 2 ^ k, 2 ^ k⟩
      F.length = 2 ^ k ∧
      capabilityCount (lookupTableOffsetSolver k) BUnbounded F = 2 ^ k ∧
      capabilityCount compactOffsetSolver B F = 2 ^ k ∧
      capabilityCount (lookupTableOffsetSolver k) B F = 0) := by
  constructor
  · intro N B_dl decode hLt
    let L := (foundationBitStringsUpTo B_dl).map (fun prog => tableToBits N (decode prog))
    have hLen : L.length < 2 ^ N := by
      simp only [L, List.length_map, foundationBitStringsUpTo_length]
      have hMono : 2 ^ (B_dl + 1) ≤ 2 ^ N :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B_dl + 1 ≤ N)
      have hPos : 1 ≤ 2 ^ (B_dl + 1) := pow2_pos (B_dl + 1)
      omega
    obtain ⟨bs, hBsLen, hBsNot⟩ := exists_missing_bitstring_rec N L hLen
    refine ⟨bitsToTable N bs, ?_⟩
    intro prog hProgLen hEq
    apply hBsNot
    refine List.mem_map.2 ⟨prog, mem_foundationBitStringsUpTo B_dl prog hProgLen, ?_⟩
    rw [hEq, tableToBits_bitsToTable N bs hBsLen]
  · intro k hk
    dsimp only
    have hPow2 : 2 ≤ 2 ^ k := by
      have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      simpa using h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cyclicOffsetFamily]
    · unfold capabilityCount
      rw [count_filter_all_true]
      · simp [cyclicOffsetFamily]
      · intro P hP
        rcases List.mem_map.1 hP with ⟨s, hs, rfl⟩
        have hLt : s < 2 ^ k := List.mem_range.1 hs
        rw [solvesWithinBudgetBool_eq_true_iff]
        refine ⟨by simp [lookupTableOffsetSolver, offsetLookupTable_length],
                by simp [lookupTableOffsetSolver],
                by simp [lookupTableOffsetSolver, offsetLookupTable_length],
                (s + 1) % (2 ^ k), ?_, ?_⟩
        · have hHit : lookupInTable (offsetLookupTable k) s = some true :=
            lookupInTable_map_range (2 ^ k) s hLt
          show execActions (cyclicOffsetGraph k) s
              (match lookupInTable (offsetLookupTable k) s with
               | some act => [act]
               | none => []) = some ((s + 1) % 2 ^ k)
          rw [hHit]
          simp [execActions, cyclicOffsetGraph]
        · simp [cyclicOffsetProblem]
    · unfold capabilityCount
      rw [count_filter_all_true]
      · simp [cyclicOffsetFamily]
      · intro P hP
        rcases List.mem_map.1 hP with ⟨s, hs, rfl⟩
        rw [solvesWithinBudgetBool_eq_true_iff]
        refine ⟨by simp [compactOffsetSolver]; omega,
                by simp [compactOffsetSolver],
                by simp [compactOffsetSolver], ?_⟩
        cases hDes : (cyclicOffsetProblem k s).desired s with
        | true =>
          refine ⟨s, ?_, hDes⟩
          show execActions (cyclicOffsetGraph k) s
              (if (cyclicOffsetProblem k s).desired s = true then [] else [true]) = some s
          simp [hDes, execActions]
        | false =>
          refine ⟨(s + 1) % (2 ^ k), ?_, by simp [cyclicOffsetProblem]⟩
          show execActions (cyclicOffsetGraph k) s
              (if (cyclicOffsetProblem k s).desired s = true then [] else [true]) =
              some ((s + 1) % 2 ^ k)
          simp [hDes, execActions, cyclicOffsetGraph]
    · unfold capabilityCount
      rw [count_filter_all_false]
      intro P _
      unfold solvesWithinBudgetBool
      have hFail : ¬ (lookupTableOffsetSolver k).descriptionBits ≤ 2 ^ k - 1 := by
        simp only [lookupTableOffsetSolver, offsetLookupTable_length]
        omega
      simp [hFail]

/-!
## 4. Theorem 3: Executing Blind BFS Exponential Blowup vs Uniform Quotient Compression
-/

/-- Binary tree state space (`s ↦ 2s` on `false`, `s ↦ 2s + 1` on `true`). -/
def binaryTreeGraph : DetGraph Nat Bool where
  next s a := some (if a then 2 * s + 1 else 2 * s)
  cost _ _ := 1

/-- Depth-`k` goal reachability problem on the binary tree (`current = 1`, `desired s ↔ 2^k ≤ s`). -/
def binaryTreeProblem (k : Nat) : DetProblem Nat Bool where
  graph := binaryTreeGraph
  current := 1
  desired s := decide (2 ^ k ≤ s)

/-- Abstract depth-chain graph (`d ↦ d + 1` on `Unit`). -/
def depthChainGraph : DetGraph Nat Unit where
  next d _ := some (d + 1)
  cost _ _ := 1

/-- Abstract depth-`k` reachability problem (`current = 0`, `desired d ↔ k ≤ d`). -/
def depthChainProblem (k : Nat) : DetProblem Nat Unit where
  graph := depthChainGraph
  current := 0
  desired d := decide (k ≤ d)

private theorem log2_two_mul_of_pos (s : Nat) (hs : 1 ≤ s) :
    Nat.log2 (2 * s) = Nat.log2 s + 1 := by
  have hGe : 2 ≤ 2 * s := by omega
  rw [Nat.log2_def]
  simp only [hGe, ↓reduceIte]
  have hDiv : (2 * s) / 2 = s := by omega
  rw [hDiv]

/-- Positive-state binary tree graph (`{ s : Nat // 1 ≤ s }`) so quotient `q(s) = Nat.log2 s`
    is sound on every state without a `0` edge case. -/
def posBinaryTreeGraph : DetGraph { s : Nat // 1 ≤ s } Bool where
  next s a :=
    some ⟨if a then 2 * s.val + 1 else 2 * s.val, by
      have hs := s.property
      cases a <;> simp <;> omega⟩
  cost _ _ := 1

def posBinaryTreeProblem (k : Nat) : DetProblem { s : Nat // 1 ≤ s } Bool where
  graph := posBinaryTreeGraph
  current := ⟨1, Nat.le_refl 1⟩
  desired s := decide (2 ^ k ≤ s.val)

/-- Concrete Theorem-6 `SpaceCompression` morphism collapsing the `2^k`-node binary tree
    onto the `k`-step depth chain via `project s := Nat.log2 s.val`. -/
def binaryTreeCompression (k : Nat) :
    SpaceCompression (posBinaryTreeProblem k).toProblem.graph
      (depthChainProblem k).toProblem.graph
      (posBinaryTreeProblem k).desired (depthChainProblem k).desired where
  project s := Nat.log2 s.val
  goalSound s hAbs := by
    simp only [depthChainProblem, decide_eq_true_eq] at hAbs
    simp only [posBinaryTreeProblem, decide_eq_true_eq]
    have hPos : s.val ≠ 0 := by have := s.property; omega
    have h1 : 2 ^ Nat.log2 s.val ≤ s.val := (Nat.le_log2 hPos).1 (Nat.le_refl _)
    have h2 : 2 ^ k ≤ 2 ^ Nat.log2 s.val := Nat.pow_le_pow_right (by decide : 0 < 2) hAbs
    exact Nat.le_trans h2 h1
  liftStep s _ qMid hStep :=
    let sNext : { s : Nat // 1 ≤ s } := ⟨2 * s.val, by have := s.property; omega⟩
    ⟨sNext, .cons false rfl (.nil sNext), ⟨by
      have hEq : Nat.log2 s.val + 1 = qMid := Option.some.inj hStep
      rw [← hEq]
      exact log2_two_mul_of_pos s.val s.property⟩⟩

/-- Canonical `k`-step solution on the abstract depth chain `0 → 1 → ... → k`. -/
def depthChainPath (n : Nat) : (k d : Nat) → ActionPath (depthChainProblem n).toProblem.graph d (d + k)
  | 0, d => .nil d
  | m + 1, d =>
    have hStep : (depthChainProblem n).toProblem.graph.step d () (d + 1) := rfl
    castPathEnd (by omega : (d + 1) + m = d + (m + 1)) (.cons () hStep (depthChainPath n m (d + 1)))

def depthChainSolution (k : Nat) : Solution (depthChainProblem k).toProblem where
  target := k
  path := castPathEnd (Nat.zero_add k) (depthChainPath k k 0)
  reachesDesired := by simp [DetProblem.toProblem, depthChainProblem]

private theorem lift_depthChainPath_length (n : Nat) :
    ∀ (m d : Nat) (s : { x : Nat // 1 ≤ x }) (hP : (binaryTreeCompression n).project s = d),
      (liftAbstractPath (binaryTreeCompression n) (depthChainPath n m d) s hP).2.1.length = m
  | 0, _, _, _ => rfl
  | r + 1, d, s, hP => by
    rw [depthChainPath, liftAbstractPath_castPathEnd_length]
    simp only [liftAbstractPath, actionPath_append_length]
    have hNext := lift_depthChainPath_length n r (d + 1)
      ⟨2 * s.val, by have := s.property; omega⟩
      (by show Nat.log2 (2 * s.val) = d + 1; rw [log2_two_mul_of_pos s.val s.property]; exact congrArg (· + 1) hP)
    change (ActionPath.cons false rfl (.nil _)).length +
        (liftAbstractPath (binaryTreeCompression n) (depthChainPath n r (d + 1))
          ⟨2 * s.val, by have := s.property; omega⟩ _).2.1.length = r + 1
    rw [hNext]
    show 1 + r = r + 1
    omega

/-- Real executing FIFO BFS solver returning `(actionPath, expandedCount)` directly from the queue. -/
def bfsSearch (P : DetProblem Nat Bool) : Nat → List (Nat × List Bool) → Nat → List Bool × Nat
  | 0, _, expanded => ([], expanded)
  | _ + 1, [], expanded => ([], expanded)
  | fuel + 1, (s, revPath) :: rest, expanded =>
    if P.desired s then (revPath.reverse, expanded)
    else
      let children :=
        (match P.graph.next s false with | some c => [(c, false :: revPath)] | none => []) ++
        (match P.graph.next s true with | some c => [(c, true :: revPath)] | none => [])
      bfsSearch P fuel (rest ++ children) (expanded + 1)

/-- Real executing FIFO BFS expansion counter on a deterministic binary-action problem. -/
def bfsRun (P : DetProblem Nat Bool) : Nat → List Nat → Nat → Nat
  | 0, _, expanded => expanded
  | _ + 1, [], expanded => expanded
  | fuel + 1, s :: rest, expanded =>
    if P.desired s then expanded
    else
      let children :=
        (match P.graph.next s false with | some c => [c] | none => []) ++
        (match P.graph.next s true with | some c => [c] | none => [])
      bfsRun P fuel (rest ++ children) (expanded + 1)

private theorem bfsSearch_snd_eq_bfsRun (P : DetProblem Nat Bool) :
    ∀ (fuel : Nat) (q : List (Nat × List Bool)) (expanded : Nat),
      (bfsSearch P fuel q expanded).2 = bfsRun P fuel (q.map Prod.fst) expanded
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, (s, revPath) :: rest, expanded => by
    rw [bfsSearch, List.map_cons, bfsRun]
    cases hDes : P.desired s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bfsSearch_snd_eq_bfsRun P fuel _ (expanded + 1)]
      congr 1
      rw [List.map_append, List.map_append]
      cases P.graph.next s false <;> cases P.graph.next s true <;> rfl

private theorem bfsSearch_exhausts_front (k : Nat) :
    ∀ (fuel : Nat) (front back : List (Nat × List Bool)) (expanded : Nat),
      fuel ≤ front.length →
      (∀ x ∈ front, x.1 < 2 ^ k) →
      bfsSearch (binaryTreeProblem k) fuel (front ++ back) expanded = ([], expanded + fuel)
  | 0, _, _, expanded, _, _ => by simp [bfsSearch]
  | f + 1, [], _, _, hLe, _ => by simp at hLe
  | f + 1, (s, revPath) :: tl, back, expanded, hLe, hAll => by
    have hLt : s < 2 ^ k := hAll (s, revPath) (by simp)
    have hDes : (binaryTreeProblem k).desired s = false := by
      simp only [binaryTreeProblem, decide_eq_false_iff_not]
      omega
    rw [List.cons_append, bfsSearch]
    simp only [hDes, Bool.false_eq_true, ↓reduceIte]
    rw [List.append_assoc]
    have hRec := bfsSearch_exhausts_front k f tl
      (back ++ ((match (binaryTreeProblem k).graph.next s false with | some c => [(c, false :: revPath)] | none => []) ++
                (match (binaryTreeProblem k).graph.next s true with | some c => [(c, true :: revPath)] | none => [])))
      (expanded + 1) (by simp at hLe; omega) (fun x hx => hAll x (by simp [hx]))
    rw [hRec]
    congr 1
    omega

private theorem bfsSearch_pop_layer_states (k : Nat) :
    ∀ (front back : List (Nat × List Bool)) (fuel expanded : Nat),
      front.length ≤ fuel →
      (∀ x ∈ front, x.1 < 2 ^ k) →
      ∃ nextFront : List (Nat × List Bool),
        nextFront.map Prod.fst = (front.map Prod.fst).flatMap (fun s => [2 * s, 2 * s + 1]) ∧
        bfsSearch (binaryTreeProblem k) fuel (front ++ back) expanded =
          bfsSearch (binaryTreeProblem k) (fuel - front.length) (back ++ nextFront) (expanded + front.length)
  | [], back, fuel, expanded, _, _ =>
    ⟨[], rfl, by simp⟩
  | (s, revPath) :: tl, back, fuel, expanded, hFuel, hAll => by
    cases fuel with
    | zero => simp at hFuel
    | succ f =>
      have hLt : s < 2 ^ k := hAll (s, revPath) (by simp)
      have hDes : (binaryTreeProblem k).desired s = false := by
        simp only [binaryTreeProblem, decide_eq_false_iff_not]
        omega
      let kids : List (Nat × List Bool) := [(2 * s, false :: revPath), (2 * s + 1, true :: revPath)]
      have hKidsEq :
          ((match (binaryTreeProblem k).graph.next s false with | some c => [(c, false :: revPath)] | none => []) ++
           (match (binaryTreeProblem k).graph.next s true with | some c => [(c, true :: revPath)] | none => [])) = kids := rfl
      obtain ⟨restKids, hRestMap, hRec⟩ :=
        bfsSearch_pop_layer_states k tl (back ++ kids) f (expanded + 1)
          (by simp at hFuel; omega) (fun x hx => hAll x (by simp [hx]))
      refine ⟨kids ++ restKids, ?_, ?_⟩
      · simp only [kids, hRestMap, List.map_cons, List.flatMap_cons,
                   List.cons_append, List.nil_append]
      · rw [List.cons_append, bfsSearch]
        simp only [hDes, Bool.false_eq_true, ↓reduceIte, hKidsEq, List.append_assoc]
        rw [hRec]
        have hF : f - tl.length = f + 1 - ((s, revPath) :: tl).length := by simp
        have hE : expanded + 1 + tl.length = expanded + ((s, revPath) :: tl).length := by simp; omega
        simp only [hF, hE, List.append_assoc]

private def treeChildren (s : Nat) : List Nat := [2 * s, 2 * s + 1]

private theorem bfsRun_pop_layer (k : Nat) :
    ∀ (front back : List Nat) (fuel expanded : Nat),
      front.length ≤ fuel →
      (∀ s ∈ front, s < 2 ^ k) →
      bfsRun (binaryTreeProblem k) fuel (front ++ back) expanded =
        bfsRun (binaryTreeProblem k) (fuel - front.length)
          (back ++ front.flatMap treeChildren) (expanded + front.length)
  | [], back, fuel, expanded, _, _ => by
    simp
  | s :: tl, back, fuel, expanded, hFuel, hAll => by
    cases fuel with
    | zero => simp at hFuel
    | succ f =>
      have hLt : s < 2 ^ k := hAll s (by simp)
      have hDes : (binaryTreeProblem k).desired s = false := by
        simp only [binaryTreeProblem, decide_eq_false_iff_not]
        omega
      rw [List.cons_append, bfsRun]
      simp only [hDes, Bool.false_eq_true, ↓reduceIte]
      have hStep :
          ((match (binaryTreeProblem k).graph.next s false with | some c => [c] | none => []) ++
           (match (binaryTreeProblem k).graph.next s true with | some c => [c] | none => [])) =
          treeChildren s := rfl
      rw [hStep, List.append_assoc]
      have hRec := bfsRun_pop_layer k tl (back ++ treeChildren s) f (expanded + 1)
        (by simp at hFuel; omega)
        (fun x hx => hAll x (by simp [hx]))
      rw [hRec]
      have hF : f - tl.length = f + 1 - (s :: tl).length := by simp
      have hE : expanded + 1 + tl.length = expanded + (s :: tl).length := by simp; omega
      simp only [hF, hE, List.append_assoc, List.flatMap_cons]

private def treeLayer (d : Nat) : List Nat :=
  (List.range (2 ^ d)).map (fun i => 2 ^ d + i)

private theorem treeLayer_length (d : Nat) : (treeLayer d).length = 2 ^ d := by
  simp [treeLayer]

private theorem flatMap_treeChildren_range (b n : Nat) :
    ((List.range n).map (fun i => b + i)).flatMap treeChildren =
      (List.range (2 * n)).map (fun j => 2 * b + j) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih]
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append]
    simp only [List.map_singleton, List.flatMap_singleton, treeChildren, List.append_assoc]
    have hA : 2 * (b + m) = 2 * b + 2 * m := by omega
    have hB : 2 * b + 2 * m + 1 = 2 * b + (2 * m + 1) := by omega
    simp only [hA, hB, List.cons_append, List.nil_append]

private theorem treeLayer_flatMap (d : Nat) :
    (treeLayer d).flatMap treeChildren = treeLayer (d + 1) := by
  unfold treeLayer
  rw [flatMap_treeChildren_range (2 ^ d) (2 ^ d)]
  have hPow : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hPow]

private theorem treeLayer_lt {k d : Nat} (hd : d < k) :
    ∀ s ∈ treeLayer d, s < 2 ^ k := by
  intro s hs
  rcases List.mem_map.1 hs with ⟨i, hi, rfl⟩
  have hiLt : i < 2 ^ d := List.mem_range.1 hi
  have hPow : 2 ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hTwo : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  omega

private theorem bfsRun_layers (k : Nat) :
    ∀ (d fuel expanded : Nat),
      d ≤ k →
      2 ^ d - 1 ≤ fuel →
      bfsRun (binaryTreeProblem k) fuel [1] expanded =
        bfsRun (binaryTreeProblem k) (fuel - (2 ^ d - 1)) (treeLayer d) (expanded + (2 ^ d - 1))
  | 0, fuel, expanded, _, _ => by
    have hL0 : treeLayer 0 = [1] := by decide
    simp [hL0]
  | d + 1, fuel, expanded, hLe, hFuel => by
    have hPosD : 1 ≤ 2 ^ d := pow2_pos d
    have hPowSucc : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have ih := bfsRun_layers k d fuel expanded (by omega) (by omega)
    rw [ih]
    have hLayer := bfsRun_pop_layer k (treeLayer d) [] (fuel - (2 ^ d - 1)) (expanded + (2 ^ d - 1))
      (by rw [treeLayer_length]; omega)
      (treeLayer_lt (by omega : d < k))
    simp only [List.append_nil, List.nil_append, treeLayer_length, treeLayer_flatMap] at hLayer
    rw [hLayer]
    have hF : fuel - (2 ^ d - 1) - 2 ^ d = fuel - (2 ^ (d + 1) - 1) := by omega
    have hE : expanded + (2 ^ d - 1) + 2 ^ d = expanded + (2 ^ (d + 1) - 1) := by omega
    rw [hF, hE]

/-- Exact executing FIFO BFS expansion count on `binaryTreeProblem k` equals `2^k - 1`. -/
theorem bfsRun_binaryTree_exact (k fuel : Nat) (hFuel : 2 ^ k ≤ fuel) :
    bfsRun (binaryTreeProblem k) fuel [1] 0 = 2 ^ k - 1 := by
  have hPosK : 1 ≤ 2 ^ k := pow2_pos k
  have hLayers := bfsRun_layers k k fuel 0 (Nat.le_refl k) (by omega)
  rw [hLayers]
  have hRem : 1 ≤ fuel - (2 ^ k - 1) := by omega
  obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hRem
  rw [hf']
  have hNonEmpty : ∃ tl : List Nat, treeLayer k = 2 ^ k :: tl := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hPosK
    refine ⟨(List.range m).map (fun i => 2 ^ k + (i + 1)), ?_⟩
    unfold treeLayer
    rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp]
  rcases hNonEmpty with ⟨tl, hTl⟩
  rw [hTl]
  simp [bfsRun, binaryTreeProblem]

/-- Uniform quotient-guided descent (takes NO `k` parameter!): queries `P.desired s` and
    steps via `P.graph.next s false`, returning both the action path and measured step count. -/
def quotientWalk (P : DetProblem Nat Bool) : Nat → Nat → List Bool × Nat
  | 0, _ => ([], 0)
  | fuel + 1, s =>
    if P.desired s then ([], 0)
    else
      match P.graph.next s false with
      | none => ([], 0)
      | some s' =>
        let res := quotientWalk P fuel s'
        (false :: res.1, res.2 + 1)

private theorem quotientWalk_binaryTree (k : Nat) :
    ∀ (d fuel s : Nat),
      d ≤ fuel →
      2 ^ (k - d) ≤ s →
      s < 2 ^ (k - d + 1) →
      d ≤ k →
      quotientWalk (binaryTreeProblem k) fuel s = (List.replicate d false, d)
  | 0, fuel, s, _, hLo, _, _ => by
    cases fuel with
    | zero => rfl
    | succ f =>
      have hDes : (binaryTreeProblem k).desired s = true := by
        simp only [binaryTreeProblem, decide_eq_true_eq]
        simpa using hLo
      rw [quotientWalk]
      simp [hDes]
  | d + 1, fuel, s, hFuel, hLo, hHi, hDk => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hPow : 2 ^ (k - (d + 1) + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hLt : s < 2 ^ k := Nat.lt_of_lt_of_le hHi hPow
      have hDes : (binaryTreeProblem k).desired s = false := by
        simp only [binaryTreeProblem, decide_eq_false_iff_not]
        omega
      have hSub : k - d = k - (d + 1) + 1 := by omega
      have hLo' : 2 ^ (k - d) ≤ 2 * s := by
        rw [hSub, Nat.pow_succ]
        omega
      have hHi' : 2 * s < 2 ^ (k - d + 1) := by
        rw [hSub, Nat.pow_succ]
        omega
      rw [quotientWalk]
      simp only [hDes, Bool.false_eq_true, ↓reduceIte]
      have hNext : (binaryTreeProblem k).graph.next s false = some (2 * s) := rfl
      rw [hNext]
      dsimp only
      rw [quotientWalk_binaryTree k d f (2 * s) (by omega) hLo' hHi' (by omega)]
      rfl

private theorem execActions_binaryTree_left (n s : Nat) :
    execActions binaryTreeGraph s (List.replicate n false) = some (s * 2 ^ n) := by
  induction n generalizing s with
  | zero => simp [execActions]
  | succ m ih =>
    rw [List.replicate_succ, execActions]
    have hStep : binaryTreeGraph.next s false = some (2 * s) := rfl
    rw [hStep]
    dsimp only
    rw [ih (2 * s)]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm s 2]

private theorem bfsSearch_layer_states (k : Nat) :
    ∀ (d fuel expanded : Nat),
      d ≤ k →
      2 ^ d - 1 ≤ fuel →
      ∃ q : List (Nat × List Bool),
        q.map Prod.fst = treeLayer d ∧
        bfsSearch (binaryTreeProblem k) fuel [(1, [])] expanded =
          bfsSearch (binaryTreeProblem k) (fuel - (2 ^ d - 1)) q (expanded + (2 ^ d - 1))
  | 0, fuel, expanded, _, _ =>
    ⟨[(1, [])], by decide, by simp⟩
  | d + 1, fuel, expanded, hLe, hFuel => by
    have hPosD : 1 ≤ 2 ^ d := pow2_pos d
    have hPowSucc : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    obtain ⟨qD, hMapD, hPrev⟩ := bfsSearch_layer_states k d fuel expanded (by omega) (by omega)
    have hLenD : qD.length = 2 ^ d := by
      have := congrArg List.length hMapD
      rw [List.length_map, treeLayer_length] at this
      exact this
    have hAllLt : ∀ x ∈ qD, x.1 < 2 ^ k := by
      intro x hx
      have hMem : x.1 ∈ treeLayer d := hMapD ▸ List.mem_map.2 ⟨x, hx, rfl⟩
      exact treeLayer_lt (by omega : d < k) x.1 hMem
    obtain ⟨qNext, hNextMap, hStep⟩ :=
      bfsSearch_pop_layer_states k qD [] (fuel - (2 ^ d - 1)) (expanded + (2 ^ d - 1))
        (by rw [hLenD]; omega) hAllLt
    refine ⟨qNext, ?_, ?_⟩
    · rw [hNextMap, hMapD]
      exact treeLayer_flatMap d
    · rw [hPrev]
      simp only [List.append_nil, List.nil_append, hLenD] at hStep
      rw [hStep]
      have hF : fuel - (2 ^ d - 1) - 2 ^ d = fuel - (2 ^ (d + 1) - 1) := by omega
      have hE : expanded + (2 ^ d - 1) + 2 ^ d = expanded + (2 ^ (d + 1) - 1) := by omega
      rw [hF, hE]

/-- Whenever `fuel < 2^k`, executing FIFO BFS exhausts fuel before popping any depth-`k` goal and returns `[]`. -/
theorem bfsSearch_empty_when_fuel_lt_pow2 (k fuel : Nat) (hLt : fuel < 2 ^ k) :
    bfsSearch (binaryTreeProblem k) fuel [(1, [])] 0 = ([], fuel) := by
  have hAux : ∀ (d : Nat), d ≤ k → fuel ≤ 2 ^ d - 1 →
      bfsSearch (binaryTreeProblem k) fuel [(1, [])] 0 = ([], fuel) := by
    intro d
    induction d with
    | zero =>
      intro _ hF
      have h0 : fuel = 0 := by omega
      subst h0; rfl
    | succ m ih =>
      intro hLe hF
      have hPosM : 1 ≤ 2 ^ m := pow2_pos m
      have hPowSucc : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      match Nat.decLe fuel (2 ^ m - 1) with
      | isTrue hSmall => exact ih (by omega) hSmall
      | isFalse hBig =>
        obtain ⟨qM, hMapM, hReach⟩ := bfsSearch_layer_states k m fuel 0 (by omega) (by omega)
        have hLenM : qM.length = 2 ^ m := by
          have := congrArg List.length hMapM
          rw [List.length_map, treeLayer_length] at this
          exact this
        have hAllLt : ∀ x ∈ qM, x.1 < 2 ^ k := by
          intro x hx
          have hMem : x.1 ∈ treeLayer m := hMapM ▸ List.mem_map.2 ⟨x, hx, rfl⟩
          exact treeLayer_lt (by omega : m < k) x.1 hMem
        rw [hReach]
        have hEx := bfsSearch_exhausts_front k (fuel - (2 ^ m - 1)) qM [] (0 + (2 ^ m - 1))
          (by rw [hLenM]; omega) hAllLt
        simp only [List.append_nil] at hEx
        rw [hEx]
        congr 1
        omega
  exact hAux k (Nat.le_refl k) (by omega)

/-- Executing blind FIFO BFS solver (uniform in `P`; `solve`, `discoverySteps`, and `peakMemory`
    all derive directly from `bfsSearch`, with zero delegation to `quotientWalk`). -/
def blindTreeSolver (fuel : Nat) : BoundedSolver Nat Bool where
  descriptionBits := 4
  solve P := (bfsSearch P fuel [(P.current, [])] 0).1
  discoverySteps P := (bfsSearch P fuel [(P.current, [])] 0).2
  peakMemory P := (bfsSearch P fuel [(P.current, [])] 0).2 + 1

/-- Uniform quotient-compressed solver (takes NO `k` parameter, constant `descriptionBits := 4`,
    and measures its actual executed `quotientWalk` step count). -/
def compressedTreeSolver (fuel : Nat) : BoundedSolver Nat Bool where
  descriptionBits := 4
  solve P := (quotientWalk P fuel P.current).1
  discoverySteps P := (quotientWalk P fuel P.current).2
  peakMemory P := (quotientWalk P fuel P.current).2 + 1

private theorem exp_gt_linear_for_ge5 (k : Nat) (hk : 5 ≤ k) : k < 2 ^ k - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 5 ≤ m
    · have ihM := ih hm
      have hPow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      have hPos : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)
        simpa using this
      omega
    · have hm4 : m = 4 := by omega
      subst hm4
      decide

/-- **Theorem 3 (`blind_traversal_exponential_vs_compressed_linear`)**:
    For every depth `k ≥ 5` and sufficient search fuel (`2^k ≤ fuel`):
    1. Executing FIFO BFS (`bfsSearch`) on `binaryTreeProblem k` expands exactly `2^k - 1` states.
    2. For **EVERY** fuel setting `fuel' : Nat` (whether `fuel' < 2^k` where BFS returns `[]` and
       fails `desired`, or `2^k ≤ fuel'` where BFS exceeds `B_steps = k`), `blindTreeSolver fuel'`
       fails budget `B = (k, k + 1, 8)`.
    3. The uniform quotient-compressed solver (`compressedTreeSolver`, zero `k` baked in,
       constant `descriptionBits = 4`) executes exactly `k` steps and solves `binaryTreeProblem k`
       within `B = (k, k + 1, 8)`.
    4. The `SpaceCompression` morphism `binaryTreeCompression k` constructively lifts the
       `k`-step depth-chain solution into a concrete `k`-step `Solution` on the tree. -/
theorem blind_traversal_exponential_vs_compressed_linear (k fuel : Nat)
    (hk : 5 ≤ k) (hFuel : 2 ^ k ≤ fuel) :
    let P := binaryTreeProblem k
    let B : ResourceBudget := ⟨k, k + 1, 8⟩
    (blindTreeSolver fuel).discoverySteps P = 2 ^ k - 1 ∧
    (compressedTreeSolver fuel).discoverySteps P = k ∧
    k < 2 ^ k - 1 ∧
    (∀ fuel' : Nat, ¬ SolvesWithinBudget (blindTreeSolver fuel') B P) ∧
    SolvesWithinBudget (compressedTreeSolver fuel) B P ∧
    (liftAbstractSolution (binaryTreeCompression k)
      (by show Nat.log2 1 = 0; decide) (depthChainSolution k)).path.length = k := by
  dsimp only
  have hBfs : (bfsSearch (binaryTreeProblem k) fuel [(1, [])] 0).2 = 2 ^ k - 1 := by
    rw [bfsSearch_snd_eq_bfsRun]
    exact bfsRun_binaryTree_exact k fuel hFuel
  have hFk : k ≤ fuel := by
    have hExp := exp_gt_linear_for_ge5 k hk
    omega
  have hWalk : quotientWalk (binaryTreeProblem k) fuel 1 = (List.replicate k false, k) := by
    have h1 : 2 ^ (k - k) ≤ 1 := by simp
    have h2 : 1 < 2 ^ (k - k + 1) := by simp
    exact quotientWalk_binaryTree k k fuel 1 hFk h1 h2 (Nat.le_refl k)
  have hExp : k < 2 ^ k - 1 := exp_gt_linear_for_ge5 k hk
  refine ⟨?_, ?_, hExp, ?_, ?_, ?_⟩
  · exact hBfs
  · show (quotientWalk (binaryTreeProblem k) fuel 1).2 = k
    rw [hWalk]
  · intro fuel' hSol
    match Nat.decLt fuel' (2 ^ k) with
    | isTrue hSmall =>
      rcases hSol with ⟨_, _, _, t, hExec, hGoal⟩
      have hEmpty := bfsSearch_empty_when_fuel_lt_pow2 k fuel' hSmall
      show False
      have hExec' : execActions binaryTreeGraph 1 (bfsSearch (binaryTreeProblem k) fuel' [(1, [])] 0).1 = some t := hExec
      rw [hEmpty] at hExec'
      simp only [execActions] at hExec'
      injection hExec' with ht
      subst ht
      simp only [binaryTreeProblem, decide_eq_true_eq] at hGoal
      omega
    | isFalse hBig =>
      have hGe : 2 ^ k ≤ fuel' := by omega
      have hStep : (bfsSearch (binaryTreeProblem k) fuel' [(1, [])] 0).2 ≤ k := hSol.2.1
      rw [bfsSearch_snd_eq_bfsRun] at hStep
      simp only [List.map_cons, List.map_nil] at hStep
      rw [bfsRun_binaryTree_exact k fuel' hGe] at hStep
      omega
  · refine ⟨by show 4 ≤ 8; decide, ?_, ?_, 2 ^ k, ?_, ?_⟩
    · show (quotientWalk (binaryTreeProblem k) fuel 1).2 ≤ k
      rw [hWalk]; exact Nat.le_refl k
    · show (quotientWalk (binaryTreeProblem k) fuel 1).2 + 1 ≤ k + 1
      rw [hWalk]; exact Nat.le_refl (k + 1)
    · show execActions binaryTreeGraph 1 (quotientWalk (binaryTreeProblem k) fuel 1).1 = some (2 ^ k)
      rw [hWalk]
      dsimp only
      rw [execActions_binaryTree_left]
      simp
    · simp [binaryTreeProblem]
  · exact (liftAbstractPath_castPathEnd_length (binaryTreeCompression k) (Nat.zero_add k)
        (depthChainPath k k 0) ⟨1, Nat.le_refl 1⟩ (by show Nat.log2 1 = 0; decide)).trans
      (lift_depthChainPath_length k k 0 ⟨1, Nat.le_refl 1⟩ (by show Nat.log2 1 = 0; decide))

/-!
## 5. Theorem 4: Coherence Ascent Without an External Problem Has Zero Guaranteed Intelligence
-/

/-- Autonomous coherence-ascending dynamical system with monotone internal coherence `coherence`. -/
structure CoherenceSystem (S : Type) where
  step : S → S
  coherence : S → Nat
  monotoneAscent : ∀ s : S, coherence s ≤ coherence (step s)

/-- Iterate an autonomous dynamical system `t` times from initial state `s`. -/
def iterateStep {S : Type} (C : CoherenceSystem S) : Nat → S → S
  | 0, s => s
  | t + 1, s => iterateStep C t (C.step s)

theorem strict_maximum_is_fixed_point {S : Type} [DecidableEq S] (C : CoherenceSystem S) (xStar : S)
    (hStrictMax : ∀ y : S, y ≠ xStar → C.coherence y < C.coherence xStar) :
    C.step xStar = xStar := by
  match decEq (C.step xStar) xStar with
  | isTrue hEq => exact hEq
  | isFalse hNe =>
    have hAsc := C.monotoneAscent xStar
    have hLt := hStrictMax (C.step xStar) hNe
    omega

theorem iterateStep_fixed {S : Type} (C : CoherenceSystem S) (xStar : S)
    (hFix : C.step xStar = xStar) :
    ∀ t : Nat, iterateStep C t xStar = xStar
  | 0 => rfl
  | t + 1 => by
    simp only [iterateStep, hFix]
    exact iterateStep_fixed C xStar hFix t

/-- Shift-invariant 2-clock phase space (`Fin 4 × Fin 4`):
    internal coherence depends ONLY on relative agreement (`a == b`), never on absolute phase. -/
abbrev TwoClockState := Fin 4 × Fin 4

/-- Shift-invariant internal coherence: `1` whenever the two clocks agree, `0` when out of sync. -/
def twoClockCoherence (s : TwoClockState) : Nat :=
  if s.1.val = s.2.val then 1 else 0

/-- Coupled synchronization dynamics: preserves any agreed phase and snaps discordant clocks together. -/
def twoClockSyncStep (s : TwoClockState) : TwoClockState :=
  (s.1, s.1)

def twoClockCoherenceSystem : CoherenceSystem TwoClockState where
  step := twoClockSyncStep
  coherence := twoClockCoherence
  monotoneAscent := by
    intro s
    unfold twoClockCoherence twoClockSyncStep
    match Nat.decEq s.1.val s.2.val with
    | isTrue h => simp [h]
    | isFalse h => simp [h]

/-- Action graph on two coupled clocks: `false` follows autonomous coherence dynamics,
    `true` applies external calibration to true time `(0, 0)`. -/
def twoClockGraph : DetGraph TwoClockState Bool where
  next s a := some (if a then (⟨0, by decide⟩, ⟨0, by decide⟩) else twoClockSyncStep s)
  cost _ _ := 1

/-- External ground-truth problem: clocks start globally maximally coherent at wrong time `(1, 1)`,
    while the external goal requires true time `(0, 0)`. -/
def twoClockTargetProblem : DetProblem TwoClockState Bool where
  graph := twoClockGraph
  current := (⟨1, by decide⟩, ⟨1, by decide⟩)
  desired s := decide (s.1.val = 0 ∧ s.2.val = 0)

/-- Autonomous coherence-following solver that runs `horizon` steps of internal coherence dynamics (`false`). -/
def coherenceFollowerSolver (horizon : Nat) : BoundedSolver TwoClockState Bool where
  descriptionBits := 1
  solve _ := List.replicate horizon false
  discoverySteps _ := horizon
  peakMemory _ := 1

private theorem execActions_twoClock_false (horizon : Nat) :
    execActions twoClockGraph (⟨1, by decide⟩, ⟨1, by decide⟩) (List.replicate horizon false) =
      some (⟨1, by decide⟩, ⟨1, by decide⟩) := by
  induction horizon with
  | zero => rfl
  | succ t ih =>
    simp only [List.replicate_succ, execActions, twoClockGraph, twoClockSyncStep]
    exact ih

/-- **Theorem 4 (`coherence_ascent_without_problem_zero_intelligence`)**:
    1. *Load-Bearing Strict-Maximum Attractor Obstruction*: For ANY `CoherenceSystem C`,
       if `xStar` is a strict global coherence maximum (`∀ y ≠ xStar, C.coherence y < C.coherence xStar`),
       then `C.monotoneAscent` forces `C.step xStar = xStar`, locking the trajectory at `xStar`
       for all `t` and preventing it from ever reaching any external goal `G` with `G xStar = false`.
    2. *Shift-Invariant Coupled-Clock Witness with Proved `I_B = 0`*: On `Fin 4 × Fin 4` with
       shift-invariant coherence `coherence (a, a) = coherence (b, b) = 1`, clocks locked on
       wrong time `(1, 1)` achieve global maximum coherence (`1`) and remain locked forever under
       internal synchronization, so `coherenceFollowerSolver` scores `capabilityCount = 0` for
       every `horizon` and every budget `B`, even though `twoClockTargetProblem` is solvable in 1 step. -/
theorem coherence_ascent_without_problem_zero_intelligence :
    (∀ {S : Type} [DecidableEq S] (C : CoherenceSystem S) (G : S → Bool) (xStar : S),
      (∀ y : S, y ≠ xStar → C.coherence y < C.coherence xStar) →
      G xStar = false →
      C.step xStar = xStar ∧ ∀ t : Nat, G (iterateStep C t xStar) = false) ∧
    ((∀ a b : Fin 4, twoClockCoherence (a, a) = twoClockCoherence (b, b)) ∧
     (∀ s : TwoClockState, twoClockCoherence s ≤ twoClockCoherence (⟨1, by decide⟩, ⟨1, by decide⟩)) ∧
     (∀ t : Nat, iterateStep twoClockCoherenceSystem t (⟨1, by decide⟩, ⟨1, by decide⟩) =
       (⟨1, by decide⟩, ⟨1, by decide⟩)) ∧
     HasGap twoClockTargetProblem.toProblem ∧
     Solvable twoClockTargetProblem.toProblem ∧
     (∀ (horizon : Nat) (B : ResourceBudget),
       ¬ SolvesWithinBudget (coherenceFollowerSolver horizon) B twoClockTargetProblem ∧
       capabilityCount (coherenceFollowerSolver horizon) B [twoClockTargetProblem] = 0)) := by
  constructor
  · intro S _ C G xStar hStrictMax hOut
    have hFix : C.step xStar = xStar := strict_maximum_is_fixed_point C xStar hStrictMax
    refine ⟨hFix, fun t => ?_⟩
    rw [iterateStep_fixed C xStar hFix t]
    exact hOut
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp [twoClockCoherence]
    · intro s
      unfold twoClockCoherence
      match Nat.decEq s.1.val s.2.val with
      | isTrue h => simp [h]
      | isFalse h => simp [h]
    · intro t
      exact iterateStep_fixed twoClockCoherenceSystem (⟨1, by decide⟩, ⟨1, by decide⟩) rfl t
    · rfl
    · exact ⟨detSolution twoClockTargetProblem [true] (⟨0, by decide⟩, ⟨0, by decide⟩) rfl rfl⟩
    · intro horizon B
      have hNot : ¬ SolvesWithinBudget (coherenceFollowerSolver horizon) B twoClockTargetProblem := by
        rintro ⟨_, _, _, t, hExec, hGoal⟩
        simp only [coherenceFollowerSolver, twoClockTargetProblem] at hExec
        rw [execActions_twoClock_false horizon] at hExec
        injection hExec with ht
        subst ht
        simp [twoClockTargetProblem] at hGoal
      refine ⟨hNot, ?_⟩
      unfold capabilityCount
      have hBoolF : solvesWithinBudgetBool (coherenceFollowerSolver horizon) B twoClockTargetProblem = false := by
        cases hV : solvesWithinBudgetBool (coherenceFollowerSolver horizon) B twoClockTargetProblem with
        | false => rfl
        | true => exact absurd ((solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV) hNot
      simp [hBoolF]

/-!
## 6. Theorem 5: Stateful Internal-Map Revision Recovers Across Shifted World Regimes
-/

/-- Parameterized `m`-regime shifted world: in regime `r : Fin m`, action `r` moves `false -> true`. -/
def shiftedWorldGraphN (m : Nat) (regime : Fin m) : DetGraph Bool (Fin m) where
  next s a :=
    if s then some true
    else some (decide (a.val = regime.val))
  cost _ _ := 1

def shiftedWorldProblemN (m : Nat) (regime : Fin m) : DetProblem Bool (Fin m) where
  graph := shiftedWorldGraphN m regime
  current := false
  desired s := s

/-- Full `m`-regime shifted family (`r = 0 .. m - 1`). -/
def shiftedWorldFamilyN (m : Nat) : List (DetProblem Bool (Fin m)) :=
  (List.finRange m).map (shiftedWorldProblemN m)

/-- Explicit internal transition map held by an adaptive solver: predicts `a.val = believedRegime.val`
    from `false` and updates `believedRegime` whenever live transitions contradict predictions. -/
structure InternalTransitionMap (m : Nat) where
  believedRegime : Fin m

def InternalTransitionMap.predict {m : Nat} (M : InternalTransitionMap m) (s : Bool) (a : Fin m) : Bool :=
  if s then true else decide (a.val = M.believedRegime.val)

/-- Stateful predict → detect-contradiction → revise-internal-map → replan loop. -/
def reviseMapAndPlan {m : Nat} (hm : 0 < m) (P : DetProblem Bool (Fin m)) :
    Nat → InternalTransitionMap m → (InternalTransitionMap m × List (Fin m) × Nat)
  | 0, M => (M, [], 0)
  | fuel + 1, M =>
    if P.desired P.current then (M, [], 0)
    else
      let act := M.believedRegime
      let predicted := M.predict P.current act
      match P.graph.next P.current act with
      | some actual =>
        if decide (actual = predicted) && P.desired actual then
          (M, [act], 1)
        else
          let nextVal := (M.believedRegime.val + 1) % m
          let M' : InternalTransitionMap m := ⟨⟨nextVal, Nat.mod_lt _ hm⟩⟩
          let res := reviseMapAndPlan hm P fuel M'
          (res.1, res.2.1, res.2.2 + 1)
      | none =>
        let nextVal := (M.believedRegime.val + 1) % m
        let M' : InternalTransitionMap m := ⟨⟨nextVal, Nat.mod_lt _ hm⟩⟩
        let res := reviseMapAndPlan hm P fuel M'
        (res.1, res.2.1, res.2.2 + 1)

/-- Static solver frozen to regime `0` (cannot revise its internal map after a shift). -/
def staticFixedSolverN (m : Nat) (hm : 0 < m) : BoundedSolver Bool (Fin m) where
  descriptionBits := natBitWidth m + 1
  solve _ := [⟨0, hm⟩]
  discoverySteps _ := 1
  peakMemory _ := 1

/-- Adaptive map-revising solver: starts at internal map `believedRegime = 0`, detects
    prediction contradictions against `P.graph.next`, updates its internal map, and replans. -/
def adaptiveMapSolverN (m : Nat) (hm : 0 < m) : BoundedSolver Bool (Fin m) where
  descriptionBits := natBitWidth m + 2
  solve P := (reviseMapAndPlan hm P m ⟨⟨0, hm⟩⟩).2.1
  discoverySteps P := (reviseMapAndPlan hm P m ⟨⟨0, hm⟩⟩).2.2
  peakMemory P := (reviseMapAndPlan hm P m ⟨⟨0, hm⟩⟩).2.2 + 1

private theorem reviseMapAndPlan_finds_regime (m : Nat) (hm : 0 < m) (r : Fin m) :
    ∀ (fuel : Nat) (k : Fin m),
      k.val ≤ r.val →
      r.val - k.val < fuel →
      let res := reviseMapAndPlan hm (shiftedWorldProblemN m r) fuel ⟨k⟩
      res.1.believedRegime = r ∧ res.2.1 = [r] ∧ res.2.2 = r.val - k.val + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ hFuel; omega
  | succ f ih =>
    intro k hLe hFuel
    dsimp only
    have hDesF : (shiftedWorldProblemN m r).desired (shiftedWorldProblemN m r).current = false := rfl
    have hPredT : (InternalTransitionMap.mk k).predict false k = true := by
      simp [InternalTransitionMap.predict]
    have hNextEq : (shiftedWorldProblemN m r).graph.next false k = some (decide (k.val = r.val)) := rfl
    match Nat.decEq k.val r.val with
    | isTrue hEqVal =>
      have hEq : k = r := Fin.ext hEqVal
      subst hEq
      have hNextT : (shiftedWorldProblemN m k).graph.next false k = some true := by
        simp [shiftedWorldProblemN, shiftedWorldGraphN]
      have hHit : reviseMapAndPlan hm (shiftedWorldProblemN m k) (f + 1) ⟨k⟩ = (⟨k⟩, [k], 1) := by
        rw [reviseMapAndPlan]
        simp only [hDesF, Bool.false_eq_true, ↓reduceIte]
        let kNext : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
        change (match (shiftedWorldProblemN m k).graph.next false k with
          | some actual =>
            if decide (actual = (InternalTransitionMap.mk k).predict false k) &&
               (shiftedWorldProblemN m k).desired actual then
              (InternalTransitionMap.mk k, [k], 1)
            else
              let res := reviseMapAndPlan hm (shiftedWorldProblemN m k) f ⟨kNext⟩
              (res.1, res.2.1, res.2.2 + 1)
          | none =>
            let res := reviseMapAndPlan hm (shiftedWorldProblemN m k) f ⟨kNext⟩
            (res.1, res.2.1, res.2.2 + 1)) = _
        rw [hNextT, hPredT]
        rfl
      rw [hHit]
      simp
    | isFalse hValNe =>
      have hNe : decide (k.val = r.val) = false := decide_eq_false hValNe
      have hLt : k.val < r.val := by omega
      have hNextVal : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hNextF : (shiftedWorldProblemN m r).graph.next false k = some false := by
        rw [hNextEq, hNe]
      let kNext : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
      have hKNextVal : kNext.val = k.val + 1 := hNextVal
      have hRec := ih kNext (by omega) (by omega)
      dsimp only at hRec
      have hUnfold :
          reviseMapAndPlan hm (shiftedWorldProblemN m r) (f + 1) ⟨k⟩ =
            let res := reviseMapAndPlan hm (shiftedWorldProblemN m r) f ⟨kNext⟩
            (res.1, res.2.1, res.2.2 + 1) := by
        rw [reviseMapAndPlan]
        simp only [hDesF, Bool.false_eq_true, ↓reduceIte]
        change (match (shiftedWorldProblemN m r).graph.next false k with
          | some actual =>
            if decide (actual = (InternalTransitionMap.mk k).predict false k) &&
               (shiftedWorldProblemN m r).desired actual then
              (InternalTransitionMap.mk k, [k], 1)
            else
              let res := reviseMapAndPlan hm (shiftedWorldProblemN m r) f ⟨kNext⟩
              (res.1, res.2.1, res.2.2 + 1)
          | none =>
            let res := reviseMapAndPlan hm (shiftedWorldProblemN m r) f ⟨kNext⟩
            (res.1, res.2.1, res.2.2 + 1)) = _
        rw [hNextF, hPredT]
        rfl
      rw [hUnfold]
      dsimp only
      refine ⟨hRec.1, hRec.2.1, ?_⟩
      omega

private theorem count_filter_single_zero (m : Nat) (hm : 0 < m) :
    ((List.finRange m).filter (fun r : Fin m => decide (r.val = 0))).length = 1 := by
  have hAux : ∀ (L : List (Fin m)),
      L.Nodup → (⟨0, hm⟩ : Fin m) ∈ L →
      (L.filter (fun r : Fin m => decide (r.val = 0))).length = 1 := by
    intro L hNd hMem
    induction L with
    | nil => cases hMem
    | cons hd tl ih =>
      rw [List.nodup_cons] at hNd
      rcases List.mem_cons.1 hMem with rfl | hInTl
      · simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
        have hRest : (tl.filter (fun r : Fin m => decide (r.val = 0))).length = 0 := by
          apply count_filter_all_false
          intro x hx
          simp only [decide_eq_false_iff_not]
          intro hZ
          apply hNd.1
          have hx0 : x = ⟨0, hm⟩ := Fin.ext hZ
          exact hx0 ▸ hx
        omega
      · have hNe : hd.val ≠ 0 := by
          intro hZ
          apply hNd.1
          have hEq : hd = ⟨0, hm⟩ := Fin.ext hZ
          exact hEq ▸ hInTl
        simp only [List.filter_cons, decide_eq_false hNe]
        exact ih hNd.2 hInTl
  exact hAux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange _)

/-- **Theorem 5 (`dynamic_space_reconstruction_recovers_after_shift`)**:
    For EVERY finite action-regime count `m ≥ 2` and honest budget
    `B = (m, m + 1, natBitWidth m + 2)`:
    1. Across all `m` shifted regimes, `reviseMapAndPlan` starts at internal map `believedRegime = 0`,
       detects contradictions against `P.graph.next`, revises its internal map until
       `finalMap.believedRegime = r`, and solves all `m / m` shifted regimes within `B`.
    2. Meanwhile the static solver frozen to regime `0` solves only `1 / m` regimes (`1 < m`). -/
theorem dynamic_space_reconstruction_recovers_after_shift :
    ∀ (m : Nat) (hm : 2 ≤ m),
      let hmPos : 0 < m := by omega
      let F := shiftedWorldFamilyN m
      let B : ResourceBudget := ⟨m, m + 1, natBitWidth m + 2⟩
      F.length = m ∧
      (∀ r : Fin m, (reviseMapAndPlan hmPos (shiftedWorldProblemN m r) m ⟨⟨0, hmPos⟩⟩).1.believedRegime = r) ∧
      capabilityCount (staticFixedSolverN m hmPos) B F = 1 ∧
      capabilityCount (adaptiveMapSolverN m hmPos) B F = m := by
  intro m hm
  have hmPos : 0 < m := by omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shiftedWorldFamilyN]
  · intro r
    exact (reviseMapAndPlan_finds_regime m hmPos r m ⟨0, hmPos⟩ (Nat.zero_le _) r.isLt).1
  · unfold capabilityCount shiftedWorldFamilyN
    rw [List.filter_map, List.length_map]
    have hPred :
        (solvesWithinBudgetBool (staticFixedSolverN m hmPos) ⟨m, m + 1, natBitWidth m + 2⟩ ∘
          shiftedWorldProblemN m) =
        (fun r : Fin m => decide (r.val = 0)) := by
      funext r
      match Nat.decEq r.val 0 with
      | isTrue h0 =>
        have hr : r = ⟨0, hmPos⟩ := Fin.ext h0
        subst hr
        simp only [Function.comp_apply, decide_true]
        rw [solvesWithinBudgetBool_eq_true_iff]
        refine ⟨by show natBitWidth m + 1 ≤ natBitWidth m + 2; omega,
                by show 1 ≤ m; omega,
                by show 1 ≤ m + 1; omega,
                true, ?_, rfl⟩
        simp [staticFixedSolverN, shiftedWorldProblemN, shiftedWorldGraphN, execActions]
      | isFalse h0 =>
        simp only [Function.comp_apply, decide_eq_false h0]
        cases hV : solvesWithinBudgetBool (staticFixedSolverN m hmPos) ⟨m, m + 1, natBitWidth m + 2⟩
            (shiftedWorldProblemN m r) with
        | false => rfl
        | true =>
          have hSol := (solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV
          rcases hSol with ⟨_, _, _, t, hExec, hGoal⟩
          simp only [staticFixedSolverN, shiftedWorldProblemN, shiftedWorldGraphN, execActions] at hExec hGoal
          have hNe : decide (0 = r.val) = false := decide_eq_false (by omega)
          rw [hNe] at hExec
          injection hExec with ht
          subst ht
          cases hGoal
    rw [hPred]
    exact count_filter_single_zero m hmPos
  · unfold capabilityCount shiftedWorldFamilyN
    rw [count_filter_all_true]
    · simp
    · intro P hP
      rcases List.mem_map.1 hP with ⟨r, _, rfl⟩
      rw [solvesWithinBudgetBool_eq_true_iff]
      have hFind := reviseMapAndPlan_finds_regime m hmPos r m ⟨0, hmPos⟩ (Nat.zero_le _) r.isLt
      dsimp only at hFind
      rcases hFind with ⟨_, hPlan, hSteps⟩
      refine ⟨by simp [adaptiveMapSolverN],
              by simp only [adaptiveMapSolverN, hSteps]; omega,
              by simp only [adaptiveMapSolverN, hSteps]; omega,
              true, ?_, rfl⟩
      show execActions (shiftedWorldGraphN m r) false
          (reviseMapAndPlan hmPos (shiftedWorldProblemN m r) m ⟨⟨0, hmPos⟩⟩).2.1 = some true
      rw [hPlan]
      simp [execActions, shiftedWorldGraphN]

/-!
## 7. Theorem 6: Computable Quotient / Macro Lift Soundness & Budget Monotonicity
-/

/-- **Theorem 6 (`quotient_macro_lift_soundness_and_monotone_budget`)**:
    1. *Computable Space-Compression Lift*: Any abstract `Solution` on a compressed space
       lifts constructively via `SpaceCompression` into a concrete `Solution` on `P`.
    2. *Budget Monotonicity*: Loosening `(B_steps, B_mem, B_dl)` never decreases `capabilityCount`. -/
theorem quotient_macro_lift_soundness_and_monotone_budget :
    (∀ {S A Q AAbs : Type} {P : Problem S A} {PAbs : Problem Q AAbs}
      (C : SpaceCompression P.graph PAbs.graph P.desired PAbs.desired),
      C.project P.current = PAbs.current →
      Solvable PAbs → Solvable P) ∧
    (∀ {S A : Type} (Ag : BoundedSolver S A) (B1 B2 : ResourceBudget)
      (family : List (DetProblem S A)),
      B1.le B2 →
      capabilityCount Ag B1 family ≤ capabilityCount Ag B2 family) := by
  constructor
  · intro S A Q AAbs P PAbs C hCurr hSolAbs
    rcases hSolAbs with ⟨solAbs⟩
    exact ⟨liftAbstractSolution C hCurr solAbs⟩
  · intro S A Ag B1 B2 family hLe
    unfold capabilityCount
    induction family with
    | nil => exact Nat.le_refl 0
    | cons P rest ih =>
      simp only [List.filter_cons]
      by_cases h1 : solvesWithinBudgetBool Ag B1 P = true
      · have hSol1 := (solvesWithinBudgetBool_eq_true_iff Ag B1 P).1 h1
        have hSol2 : SolvesWithinBudget Ag B2 P :=
          ⟨Nat.le_trans hSol1.1 hLe.2.2,
           Nat.le_trans hSol1.2.1 hLe.1,
           Nat.le_trans hSol1.2.2.1 hLe.2.1,
           hSol1.2.2.2⟩
        have h2 := (solvesWithinBudgetBool_eq_true_iff Ag B2 P).2 hSol2
        simp only [h1, h2, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ ih
      · have h1F : solvesWithinBudgetBool Ag B1 P = false := by
          cases hV : solvesWithinBudgetBool Ag B1 P with
          | false => rfl
          | true => exact absurd hV h1
        simp only [h1F]
        cases solvesWithinBudgetBool Ag B2 P with
        | false => exact ih
        | true =>
          exact Nat.le_trans ih (Nat.le_succ _)

/-!
## 8. Theorem 7: Interactive Feedback Policy Generalization (`PolicyTree`)
-/

/-- Partially observable interactive problem with a finite set of plausible initial states. -/
structure InteractiveProblem (S A O : Type) where
  step : S → A → S
  obs : S → A → O
  initialStates : List S
  desired : S → Bool

/-- A `PolicyTree` solves an `InteractiveProblem` iff it reaches `desired` from every
    plausible initial state in `initialStates` (and `initialStates` is non-empty). -/
def SolvesInteractive {S A O : Type} (IP : InteractiveProblem S A O)
    (π : PolicyTree A O) : Prop :=
  IP.initialStates ≠ [] ∧
  ∀ s ∈ IP.initialStates, IP.desired (execPolicy IP.step IP.obs π s) = true

/-- Embed any open-loop action list as a degenerate feedback-ignoring `PolicyTree`. -/
def openLoopPolicy {A O : Type} : List A → PolicyTree A O
  | [] => .stop
  | a :: rest => .branch a (fun _ => openLoopPolicy rest)

theorem execPolicy_openLoop {S A O : Type} (step : S → A → S) (obs : S → A → O) :
    ∀ (acts : List A) (s : S),
      execPolicy step obs (openLoopPolicy acts) s = acts.foldl step s
  | [], _ => rfl
  | a :: rest, s => execPolicy_openLoop step obs rest (step s a)

/-- Two-Curtain interactive problem reusing `Link.GameAndPolicy`'s dynamics. -/
def twoCurtainInteractiveProblem : InteractiveProblem TwoCurtainState TwoCurtainAction TwoCurtainObs where
  step := twoCurtainStep
  obs := twoCurtainObs
  initialStates := [.hiddenLeft, .hiddenRight]
  desired s := match s with | .won => true | _ => false

private theorem openLoop_foldl_twoCurtain_fails :
    ∀ (acts : List TwoCurtainAction),
      twoCurtainInteractiveProblem.desired (acts.foldl twoCurtainStep .hiddenLeft) = false ∨
      twoCurtainInteractiveProblem.desired (acts.foldl twoCurtainStep .hiddenRight) = false
  | [] => Or.inl rfl
  | a :: rest => by
    cases a with
    | peek =>
      exact openLoop_foldl_twoCurtain_fails rest
    | wait =>
      exact openLoop_foldl_twoCurtain_fails rest
    | grabLeft =>
      right
      have hLost : ∀ (l : List TwoCurtainAction), l.foldl twoCurtainStep .lost = .lost := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases x <;> exact ih
      simp only [List.foldl_cons, twoCurtainStep]
      rw [hLost rest]
      rfl
    | grabRight =>
      left
      have hLost : ∀ (l : List TwoCurtainAction), l.foldl twoCurtainStep .lost = .lost := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases x <;> exact ih
      simp only [List.foldl_cons, twoCurtainStep]
      rw [hLost rest]
      rfl

/-- **Theorem 7 (`interactive_feedback_policy_strictly_stronger_than_open_loop`)**:
    1. Every open-loop path embeds cleanly inside `InteractiveProblem` via `openLoopPolicy`.
    2. On `twoCurtainInteractiveProblem`, NO open-loop action list of ANY length can solve
       both hidden initial states, whereas the 2-step feedback `PolicyTree` solves both. -/
theorem interactive_feedback_policy_strictly_stronger_than_open_loop :
    (∀ {S A O : Type} (step : S → A → S) (obs : S → A → O) (acts : List A) (s : S),
      execPolicy step obs (openLoopPolicy acts) s = acts.foldl step s) ∧
    (SolvesInteractive twoCurtainInteractiveProblem twoCurtainOptimalPolicy) ∧
    (∀ acts : List TwoCurtainAction,
      ¬ SolvesInteractive twoCurtainInteractiveProblem (openLoopPolicy acts)) := by
  refine ⟨fun step obs acts s => execPolicy_openLoop step obs acts s, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    intro s hs
    simp only [twoCurtainInteractiveProblem, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  · intro acts hSol
    have hL := hSol.2 .hiddenLeft (by simp [twoCurtainInteractiveProblem])
    have hR := hSol.2 .hiddenRight (by simp [twoCurtainInteractiveProblem])
    rw [execPolicy_openLoop] at hL hR
    change twoCurtainInteractiveProblem.desired (acts.foldl twoCurtainStep .hiddenLeft) = true at hL
    change twoCurtainInteractiveProblem.desired (acts.foldl twoCurtainStep .hiddenRight) = true at hR
    rcases openLoop_foldl_twoCurtain_fails acts with hFL | hFR
    · rw [hFL] at hL; cases hL
    · rw [hFR] at hR; cases hR

/-!
## 9. Theorem 8: Directed Graphs Subsume Self-Loops, Non-Trivial Cycles, Undirected Graphs & Traps
-/

/-- Directed graph on `Fin n` with both self-loops (`false`) and a non-trivial `n`-cycle (`true`). -/
def loopedCycleGraph (n : Nat) (hn : 0 < n) : ActionGraph (Fin n) Bool where
  step s a s' :=
    if a then s' = ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩
    else s' = s
  cost _ _ := 1

/-- Construct a self-loop path of arbitrary length `L` from `s` back to `s`. -/
def selfLoopPath (n : Nat) (hn : 0 < n) (s : Fin n) :
    (L : Nat) → ActionPath (loopedCycleGraph n hn) s s
  | 0 => .nil s
  | k + 1 => .cons false rfl (selfLoopPath n hn s k)

private theorem selfLoopPath_length (n : Nat) (hn : 0 < n) (s : Fin n) (L : Nat) :
    (selfLoopPath n hn s L).length = L := by
  induction L with
  | zero => rfl
  | succ k ih =>
    show (selfLoopPath n hn s k).length + 1 = k + 1
    rw [ih]

/-- Step `k` times around the `n`-cycle using action `true`. -/
def cycleStepPath (n : Nat) (hn : 0 < n) (s : Fin n) :
    (k : Nat) → ActionPath (loopedCycleGraph n hn) s ⟨(s.val + k) % n, Nat.mod_lt _ hn⟩
  | 0 =>
    castPathEnd
      (Fin.ext (by show s.val = (s.val + 0) % n; simp [Nat.mod_eq_of_lt s.isLt]))
      (.nil s)
  | k + 1 =>
    let nextS : Fin n := ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩
    have hStep : (loopedCycleGraph n hn).step s true nextS := rfl
    have hFin : (⟨(nextS.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(s.val + (k + 1)) % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext
      show ((s.val + 1) % n + k) % n = (s.val + (k + 1)) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hAssoc : s.val + 1 + k = s.val + (k + 1) := by omega
      rw [hAssoc]
    castPathEnd hFin (.cons true hStep (cycleStepPath n hn nextS k))

private theorem cycleStepPath_length (n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (s : Fin n), (cycleStepPath n hn s k).length = k
  | 0, s => by
    unfold cycleStepPath
    rw [castPathEnd_length]
    rfl
  | k + 1, s => by
    unfold cycleStepPath
    rw [castPathEnd_length]
    show (cycleStepPath n hn ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩ k).length + 1 = k + 1
    rw [cycleStepPath_length n hn k _]

private theorem cycleStepPath_actions (n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (s : Fin n), (cycleStepPath n hn s k).actions = List.replicate k true
  | 0, s => by
    unfold cycleStepPath
    rw [castPathEnd_actions]
    rfl
  | k + 1, s => by
    unfold cycleStepPath
    rw [castPathEnd_actions]
    show true :: (cycleStepPath n hn ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩ k).actions =
      true :: List.replicate k true
    rw [cycleStepPath_actions n hn k _]

/-- Non-trivial closed `n`-cycle path returning from `s` back to `s` using `n` `true` steps. -/
def cycleWalk (n : Nat) (hn : 0 < n) (s : Fin n) : ActionPath (loopedCycleGraph n hn) s s :=
  castPathEnd
    (Fin.ext (by show (s.val + n) % n = s.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]))
    (cycleStepPath n hn s n)

/-- Symmetric undirected graph. -/
structure UndirectedGraph (S : Type) where
  adj : S → S → Prop
  symm : ∀ u v, adj u v → adj v u
  cost : S → S → Nat
  costSymm : ∀ u v, cost u v = cost v u

/-- Canonical bidirectional embedding of any `UndirectedGraph` into a directed `ActionGraph`. -/
def UndirectedGraph.toDirected {S : Type} (U : UndirectedGraph S) : ActionGraph S S where
  step u a v := a = v ∧ U.adj u v
  cost u a := U.cost u a

/-- Reverse any directed path inside an embedded undirected graph. -/
def reverseUndirectedPath {S : Type} (U : UndirectedGraph S) {u v : S} :
    ActionPath U.toDirected u v → ActionPath U.toDirected v u
  | .nil s => .nil s
  | .cons (u := x) (v := y) _ hStep rest =>
    let revRest := reverseUndirectedPath U rest
    let backStep : U.toDirected.step y x x := ⟨rfl, U.symm x y hStep.2⟩
    revRest.append (.cons x backStep (.nil x))

private theorem reverseUndirectedPath_length {S : Type} (U : UndirectedGraph S) {u v : S}
    (p : ActionPath U.toDirected u v) :
    (reverseUndirectedPath U p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ rest ih =>
    simp only [reverseUndirectedPath, actionPath_append_length, ih, ActionPath.length]

/-- 2-state irreversible directed trap (`false -> true` allowed; `true -> false` impossible). -/
def irreversibleTrapGraph : ActionGraph Bool Unit where
  step u _ v := u = false ∧ v = true
  cost _ _ := 1

private theorem irreversibleTrap_no_return (p : ActionPath irreversibleTrapGraph true false) : False := by
  cases p with
  | cons _ hStep _ =>
    exact Bool.noConfusion hStep.1

/-- **Theorem 8 (`directed_graph_subsumes_undirected_and_cycles`)**:
    1. *Self-loops and genuine non-trivial `n`-cycles*: On `loopedCycleGraph n`, self-loops
       of every length `L` exist AND for every `n ≥ 2`, `cycleWalk` executes `n` distinct `true`
       transitions moving out of `s` (`(s.val + 1) % n ≠ s.val`) before returning to `s`.
    2. *Undirected subsumption*: Every `UndirectedGraph` embeds into `ActionGraph` with exact
       length-preserving path reversal.
    3. *Directed necessity*: Irreversible actions (`false → true` with no path `true →* false`)
       exist in directed graphs and cannot be faithfully represented by undirected graphs. -/
theorem directed_graph_subsumes_undirected_and_cycles :
    (∀ (n : Nat) (hn : 0 < n) (s : Fin n) (L : Nat),
      ∃ p : ActionPath (loopedCycleGraph n hn) s s, p.length = L) ∧
    (∀ (n : Nat) (hn : 2 ≤ n) (s : Fin n),
      let hnPos : 0 < n := by omega
      let p := cycleWalk n hnPos s
      p.length = n ∧
      p.actions = List.replicate n true ∧
      (s.val + 1) % n ≠ s.val) ∧
    (∀ {S : Type} (U : UndirectedGraph S) {u v : S} (p : ActionPath U.toDirected u v),
      ∃ q : ActionPath U.toDirected v u, q.length = p.length) ∧
    (Nonempty (ActionPath irreversibleTrapGraph false true) ∧
      ¬ Nonempty (ActionPath irreversibleTrapGraph true false)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn s L
    exact ⟨selfLoopPath n hn s L, selfLoopPath_length n hn s L⟩
  · intro n hn s
    have hnPos : 0 < n := by omega
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold cycleWalk
      rw [castPathEnd_length]
      exact cycleStepPath_length n hnPos n s
    · unfold cycleWalk
      rw [castPathEnd_actions]
      exact cycleStepPath_actions n hnPos n s
    · intro hEq
      by_cases hWrap : s.val + 1 < n
      · rw [Nat.mod_eq_of_lt hWrap] at hEq; omega
      · have hEnd : s.val + 1 = n := by have := s.isLt; omega
        rw [hEnd, Nat.mod_self] at hEq
        omega
  · intro S U u v p
    exact ⟨reverseUndirectedPath U p, reverseUndirectedPath_length U p⟩
  · refine ⟨⟨.cons () ⟨rfl, rfl⟩ (.nil true)⟩, ?_⟩
    rintro ⟨p⟩
    exact irreversibleTrap_no_return p

/-!
## 10. Theorem 9: State-Delta Rule Inference & Honest `O(log m)`-Bit Generalization on Unseen Tasks
-/

/-- Cyclic group transition graph on `Fin m`: action `a` shifts state `s` to `(s + a) mod m`. -/
def cyclicShiftGraph (m : Nat) (hm : 0 < m) : DetGraph (Fin m) (Fin m) where
  next s a := some ⟨(s.val + a.val) % m, Nat.mod_lt _ hm⟩
  cost _ _ := 1

/-- Single problem instance in the hidden-shift task family. -/
def cyclicShiftProblem (m : Nat) (hm : 0 < m) (secretShift s : Fin m) :
    DetProblem (Fin m) (Fin m) where
  graph := cyclicShiftGraph m hm
  current := s
  desired t := decide (t.val = (s.val + secretShift.val) % m)

/-- Strictly disjoint unseen test family (`s ∈ {1, ..., m - 1}`, excluding training state `0`). -/
def unseenShiftFamily (m : Nat) (hm : 0 < m) (secretShift : Fin m) :
    List (DetProblem (Fin m) (Fin m)) :=
  ((List.finRange m).filter (fun s => decide (s.val ≠ 0))).map (cyclicShiftProblem m hm secretShift)

/-- Unlabeled transition observation containing ONLY `(start, outcome, reachedGoal)` —
    deliberately omitting any `action` label so the learner must infer the state-delta law. -/
structure UnlabeledTransition (m : Nat) where
  start : Fin m
  outcome : Fin m
  reachedGoal : Bool

/-- Infer the modular transformation law `Δ = (outcome - start) mod m` purely from state delta. -/
def inferModularDelta {m : Nat} (hm : 0 < m) (obs : UnlabeledTransition m) : Fin m :=
  ⟨(obs.outcome.val + m - obs.start.val) % m, Nat.mod_lt _ hm⟩

/-- Untrained baseline solver (always guesses action `0`, i.e., no shift). -/
def untrainedShiftSolver (m : Nat) (hm : 0 < m) : BoundedSolver (Fin m) (Fin m) where
  descriptionBits := 1
  solve _ := [⟨0, hm⟩]
  discoverySteps _ := 1
  peakMemory _ := 1

/-- State-delta learner: infers `Δ = (outcome - start) mod m` from a single unlabeled transition
    and encodes the learned rule honestly in `natBitWidth m + 1` bits (`O(log m)` vs `(m-1)*natBitWidth m`). -/
def deltaRuleLearner (m : Nat) (hm : 0 < m) (obs : UnlabeledTransition m) :
    BoundedSolver (Fin m) (Fin m) where
  descriptionBits := natBitWidth m + 1
  solve _ := [inferModularDelta hm obs]
  discoverySteps _ := 1
  peakMemory _ := 1

private theorem unseenShiftFamily_length (m : Nat) (hm : 0 < m) (secretShift : Fin m) :
    (unseenShiftFamily m hm secretShift).length = m - 1 := by
  unfold unseenShiftFamily
  rw [List.length_map]
  have hCount :
      ((List.finRange m).filter (fun s : Fin m => decide (s.val ≠ 0))).length +
      ((List.finRange m).filter (fun s : Fin m => decide (s.val = 0))).length =
      (List.finRange m).length := by
    have hPart : ∀ (L : List (Fin m)),
        (L.filter (fun s : Fin m => decide (s.val ≠ 0))).length +
        (L.filter (fun s : Fin m => decide (s.val = 0))).length = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        match Nat.decEq hd.val 0 with
        | isTrue h0 =>
          have hNe : decide (hd.val ≠ 0) = false := decide_eq_false (by omega)
          simp only [List.filter_cons, hNe, Bool.false_eq_true, decide_eq_true h0, ↓reduceIte, List.length_cons]
          omega
        | isFalse h0 =>
          have hNe : decide (hd.val ≠ 0) = true := decide_eq_true h0
          simp only [List.filter_cons, hNe, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    exact hPart (List.finRange m)
  rw [count_filter_single_zero m hm, List.length_finRange] at hCount
  omega

/-- **Theorem 9 (`experience_driven_skill_acquisition_generalizes`)**:
    For every modulus `m ≥ 3` and every non-trivial hidden shift `secretShift ≠ 0`:
    1. *Unseen Task Disjointness*: `unseenShiftFamily` has `m - 1` instances, none starting at `0`.
    2. *Honest `O(log m)` Compression Advantage*: The inferred shift rule fits in
       `natBitWidth m + 1` bits (proving `m ≤ 2 ^ natBitWidth m`), strictly smaller than a
       per-state `(m - 1) * natBitWidth m`-bit lookup table for every `m ≥ 4`.
    3. *State-Delta Generalization*: From a single unlabeled observation `(0 → secretShift)`
       with zero action label, `deltaRuleLearner` infers `Δ = (outcome - start) mod m` and
       lifts unseen capability from `0 / (m - 1)` to `(m - 1) / (m - 1)` within budget
       `B = (1, 1, natBitWidth m + 1)`. -/
theorem experience_driven_skill_acquisition_generalizes (m : Nat) (hm : 3 ≤ m)
    (secretShift : Fin m) (hShift : secretShift.val ≠ 0) :
    let hmPos : 0 < m := by omega
    let trainObs : UnlabeledTransition m := ⟨⟨0, hmPos⟩, secretShift, true⟩
    let FUnseen := unseenShiftFamily m hmPos secretShift
    let B : ResourceBudget := ⟨1, 1, natBitWidth m + 1⟩
    FUnseen.length = m - 1 ∧
    (∀ P ∈ FUnseen, P.current.val ≠ 0) ∧
    m ≤ 2 ^ natBitWidth m ∧
    (4 ≤ m → natBitWidth m + 1 < (m - 1) * natBitWidth m) ∧
    inferModularDelta hmPos trainObs = secretShift ∧
    capabilityCount (untrainedShiftSolver m hmPos) B FUnseen = 0 ∧
    capabilityCount (deltaRuleLearner m hmPos trainObs) B FUnseen = m - 1 := by
  have hmPos : 0 < m := by omega
  dsimp only
  have hInfer : inferModularDelta hmPos ⟨⟨0, hmPos⟩, secretShift, true⟩ = secretShift := by
    apply Fin.ext
    show (secretShift.val + m - 0) % m = secretShift.val
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt secretShift.isLt]
  refine ⟨unseenShiftFamily_length m hmPos secretShift, ?_, natBitWidth_capacity m,
          fun h4 => natBitWidth_rule_beats_table h4, hInfer, ?_, ?_⟩
  · intro P hP
    rcases List.mem_map.1 hP with ⟨s, hs, rfl⟩
    have hFilt := (List.mem_filter.1 hs).2
    simpa [cyclicShiftProblem] using hFilt
  · unfold capabilityCount
    rw [count_filter_all_false]
    intro P hP
    rcases List.mem_map.1 hP with ⟨s, _, rfl⟩
    cases hV : solvesWithinBudgetBool (untrainedShiftSolver m hmPos) ⟨1, 1, natBitWidth m + 1⟩
        (cyclicShiftProblem m hmPos secretShift s) with
    | false => rfl
    | true =>
      have hSol := (solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV
      rcases hSol with ⟨_, _, _, t, hExec, hGoal⟩
      simp only [untrainedShiftSolver, cyclicShiftProblem, cyclicShiftGraph, execActions] at hExec hGoal
      injection hExec with ht
      subst ht
      simp only [decide_eq_true_eq, Nat.add_zero] at hGoal
      have hModLeft : s.val % m = s.val := Nat.mod_eq_of_lt s.isLt
      rw [hModLeft] at hGoal
      have hShift0 : secretShift.val = 0 := by
        match Nat.decLt (s.val + secretShift.val) m with
        | isTrue hWrap =>
          rw [Nat.mod_eq_of_lt hWrap] at hGoal; omega
        | isFalse hWrap =>
          have hSub : (s.val + secretShift.val) % m = s.val + secretShift.val - m := by
            have hGe : m ≤ s.val + secretShift.val := by omega
            have hLt2 : s.val + secretShift.val - m < m := by
              have := s.isLt; have := secretShift.isLt; omega
            rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hLt2]
          rw [hSub] at hGoal
          have := secretShift.isLt
          omega
      exact absurd hShift0 hShift
  · unfold capabilityCount
    rw [count_filter_all_true]
    · exact unseenShiftFamily_length m hmPos secretShift
    · intro P hP
      rcases List.mem_map.1 hP with ⟨s, _, rfl⟩
      rw [solvesWithinBudgetBool_eq_true_iff]
      refine ⟨by simp [deltaRuleLearner], by simp [deltaRuleLearner], by simp [deltaRuleLearner],
              ⟨(s.val + secretShift.val) % m, Nat.mod_lt _ hmPos⟩, ?_, ?_⟩
      · simp only [deltaRuleLearner, hInfer, cyclicShiftProblem, cyclicShiftGraph, execActions]
      · simp [cyclicShiftProblem]

end Link
