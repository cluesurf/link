import Link.ProblemSpace

set_option autoImplicit false

namespace Link

/-!
# Formal Foundation of Problem, Solution, and Intelligence

Canonical top-level ontology for Link Theory:
1. `Problem`: difference between a current state and a desired state region inside a
   directed state-and-transformation graph (`HasGap P := P.desired P.current = false`).
2. `Solution`: finite admissible path connecting the current state to a desired state.
3. `Intelligence`: resource-bounded capability (`I_B`) to construct, compress, and
   traverse problem spaces under explicit integer budgets `B = (B_steps, B_mem, B_dl)`
   blocking lookup-table memorization, exponential blind search, and ungrounded
   internal coherence ascent.
-/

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
    cases h
    exact .nil s
  | s, t, a :: rest, h => by
    unfold execActions at h
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at h
      cases h
    | some s' =>
      rw [hNext] at h
      exact .cons a hNext (execActionsToPath G s' t rest h)

/-- Deterministic problem instance pairing a `DetGraph`, current state, and desired state region. -/
structure DetProblem (S A : Type) where
  graph : DetGraph S A
  current : S
  desired : S → Bool

/-- Underlying relational `Problem` of a `DetProblem`. -/
def DetProblem.toProblem {S A : Type} (P : DetProblem S A) : Problem S A where
  graph := P.graph.toActionGraph
  current := P.current
  desired := P.desired

/-- Pure-integer multi-resource budget `B = (B_steps, B_mem, B_dl) ∈ ℕ³`. -/
structure ResourceBudget where
  maxSteps : Nat
  maxMemory : Nat
  maxDescriptionBits : Nat
  deriving DecidableEq, Repr

/-- Componentwise order `B₁ ≤ B₂` on multi-resource budgets in `ℕ³`. -/
def ResourceBudget.le (b1 b2 : ResourceBudget) : Prop :=
  b1.maxSteps ≤ b2.maxSteps ∧
  b1.maxMemory ≤ b2.maxMemory ∧
  b1.maxDescriptionBits ≤ b2.maxDescriptionBits

/-- Metered deterministic solver with explicit description length `B_dl` and per-problem resource costs. -/
structure BoundedSolver (S A : Type) where
  descriptionBits : Nat
  solve : DetProblem S A → List A
  discoverySteps : DetProblem S A → Nat
  peakMemory : DetProblem S A → Nat

/-- Exact predicate asserting that `solver` solves `P` within multi-resource budget `B = (B_steps, B_mem, B_dl)`. -/
def SolvesWithinBudget {S A : Type} (solver : BoundedSolver S A)
    (budget : ResourceBudget) (P : DetProblem S A) : Prop :=
  solver.descriptionBits ≤ budget.maxDescriptionBits ∧
  solver.discoverySteps P ≤ budget.maxSteps ∧
  solver.peakMemory P ≤ budget.maxMemory ∧
  ∃ t : S, execActions P.graph P.current (solver.solve P) = some t ∧ P.desired t = true

/-- Computable Boolean verifier matching `SolvesWithinBudget`. -/
def solvesWithinBudgetBool {S A : Type} (solver : BoundedSolver S A)
    (budget : ResourceBudget) (P : DetProblem S A) : Bool :=
  decide (solver.descriptionBits ≤ budget.maxDescriptionBits) &&
  decide (solver.discoverySteps P ≤ budget.maxSteps) &&
  decide (solver.peakMemory P ≤ budget.maxMemory) &&
  match execActions P.graph P.current (solver.solve P) with
  | none => false
  | some t => P.desired t

theorem solvesWithinBudgetBool_iff {S A : Type} (solver : BoundedSolver S A)
    (budget : ResourceBudget) (P : DetProblem S A) :
    solvesWithinBudgetBool solver budget P = true ↔ SolvesWithinBudget solver budget P := by
  unfold solvesWithinBudgetBool SolvesWithinBudget
  cases hExec : execActions P.graph P.current (solver.solve P) with
  | none =>
    simp
  | some t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hDl, hSt⟩, hMem⟩, hDes⟩
      exact ⟨hDl, hSt, hMem, t, rfl, hDes⟩
    · rintro ⟨hDl, hSt, hMem, t', hEq, hDes⟩
      cases hEq
      exact ⟨⟨⟨hDl, hSt⟩, hMem⟩, hDes⟩

/-- Exact solved count over a finite held-out problem family `F` under budget `B`
    (numerator of exact rational intelligence capability `I_B(A, F) = capabilityCount / F.length`). -/
def capabilityCount {S A : Type} (solver : BoundedSolver S A)
    (budget : ResourceBudget) (family : List (DetProblem S A)) : Nat :=
  (family.filter (solvesWithinBudgetBool solver budget)).length

/-!
## 2. Theorem 1: Substrate-Independence (Isomorphism Invariance)
-/

/-- Exact isomorphism between two action-labeled state spaces `(S1, A1)` and `(S2, A2)`. -/
structure GraphIso {S1 A1 S2 A2 : Type} (G1 : ActionGraph S1 A1) (G2 : ActionGraph S2 A2) where
  mapState : S1 → S2
  invState : S2 → S1
  mapAction : A1 → A2
  invAction : A2 → A1
  leftInvState : ∀ s, invState (mapState s) = s
  rightInvState : ∀ s, mapState (invState s) = s
  leftInvAction : ∀ a, invAction (mapAction a) = a
  rightInvAction : ∀ a, mapAction (invAction a) = a
  stepFwd : ∀ s a s', G1.step s a s' → G2.step (mapState s) (mapAction a) (mapState s')
  stepBwd : ∀ s a s', G2.step s a s' → G1.step (invState s) (invAction a) (invState s')
  costFwd : ∀ s a, G2.cost (mapState s) (mapAction a) = G1.cost s a

/-- Transport an admissible path forward across a `GraphIso`. -/
def transportActionPath {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S1} :
    ActionPath G1 u v → ActionPath G2 (iso.mapState u) (iso.mapState v)
  | .nil s => .nil (iso.mapState s)
  | .cons act hStep rest =>
    .cons (iso.mapAction act) (iso.stepFwd _ _ _ hStep) (transportActionPath iso rest)

/-- Transport an admissible path backward across a `GraphIso`. -/
def untransportActionPath {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S2} :
    ActionPath G2 u v → ActionPath G1 (iso.invState u) (iso.invState v)
  | .nil s => .nil (iso.invState s)
  | .cons act hStep rest =>
    .cons (iso.invAction act) (iso.stepBwd _ _ _ hStep) (untransportActionPath iso rest)

private theorem transportActionPath_length {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S1} (p : ActionPath G1 u v) :
    (transportActionPath iso p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ rest ih => exact congrArg Nat.succ ih

private theorem transportActionPath_cost {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S1} (p : ActionPath G1 u v) :
    (transportActionPath iso p).execCost = p.execCost := by
  induction p with
  | nil _ => rfl
  | @cons u _ _ act _ rest ih =>
    show G2.cost (iso.mapState u) (iso.mapAction act) + (transportActionPath iso rest).execCost =
      G1.cost u act + rest.execCost
    rw [iso.costFwd u act, ih]

private theorem transportActionPath_actions {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S1} (p : ActionPath G1 u v) :
    (transportActionPath iso p).actions = p.actions.map iso.mapAction := by
  induction p with
  | nil _ => rfl
  | cons act _ rest ih => exact congrArg (List.cons (iso.mapAction act)) ih

private theorem untransportActionPath_length {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S2} (p : ActionPath G2 u v) :
    (untransportActionPath iso p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ rest ih => exact congrArg Nat.succ ih

private theorem untransportActionPath_cost {S1 A1 S2 A2 : Type}
    {G1 : ActionGraph S1 A1} {G2 : ActionGraph S2 A2}
    (iso : GraphIso G1 G2) {u v : S2} (p : ActionPath G2 u v) :
    (untransportActionPath iso p).execCost = p.execCost := by
  induction p with
  | nil _ => rfl
  | @cons u _ _ act _ rest ih =>
    have hCostBwd : G1.cost (iso.invState u) (iso.invAction act) = G2.cost u act := by
      have h := iso.costFwd (iso.invState u) (iso.invAction act)
      rw [iso.rightInvState u, iso.rightInvAction act] at h
      exact h.symm
    show G1.cost (iso.invState u) (iso.invAction act) + (untransportActionPath iso rest).execCost =
      G2.cost u act + rest.execCost
    rw [hCostBwd, ih]

private def castPathStart {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (hEq : u = u') (p : ActionPath G u v) : ActionPath G u' v :=
  hEq ▸ p

private theorem castPathStart_length {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (hEq : u = u') (p : ActionPath G u v) : (castPathStart hEq p).length = p.length := by
  cases hEq; rfl

private theorem castPathStart_cost {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (hEq : u = u') (p : ActionPath G u v) : (castPathStart hEq p).execCost = p.execCost := by
  cases hEq; rfl

private theorem castPathStart_actions {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (hEq : u = u') (p : ActionPath G u v) : (castPathStart hEq p).actions = p.actions := by
  cases hEq; rfl

/-- Substrate-independence theorem: any two isomorphic state-and-transformation substrates
    have identical problem gaps (`HasGap P1 ↔ HasGap P2`), identical solvability (`Solvable P1 ↔ Solvable P2`),
    and exact length-preserving, cost-preserving forward and backward solution transports. -/
theorem problem_solution_isomorphism_invariance {S1 A1 S2 A2 : Type}
    (P1 : Problem S1 A1) (P2 : Problem S2 A2)
    (iso : GraphIso P1.graph P2.graph)
    (hCurr : P2.current = iso.mapState P1.current)
    (hDes : ∀ s : S1, P2.desired (iso.mapState s) = P1.desired s) :
    (HasGap P1 ↔ HasGap P2) ∧
    (Solvable P1 ↔ Solvable P2) ∧
    (∀ sol1 : Solution P1,
      ∃ sol2 : Solution P2,
        sol2.target = iso.mapState sol1.target ∧
        sol2.path.length = sol1.path.length ∧
        sol2.path.execCost = sol1.path.execCost ∧
        sol2.path.actions = sol1.path.actions.map iso.mapAction) ∧
    (∀ sol2 : Solution P2,
      ∃ sol1 : Solution P1,
        sol1.target = iso.invState sol2.target ∧
        sol1.path.length = sol2.path.length ∧
        sol1.path.execCost = sol2.path.execCost) := by
  have hDesBwd : ∀ s : S2, P1.desired (iso.invState s) = P2.desired s := by
    intro s
    have h := hDes (iso.invState s)
    rw [iso.rightInvState s] at h
    exact h.symm
  have hCurrBwd : iso.invState P2.current = P1.current := by
    rw [hCurr, iso.leftInvState]
  have hFwd : ∀ sol1 : Solution P1,
      ∃ sol2 : Solution P2,
        sol2.target = iso.mapState sol1.target ∧
        sol2.path.length = sol1.path.length ∧
        sol2.path.execCost = sol1.path.execCost ∧
        sol2.path.actions = sol1.path.actions.map iso.mapAction := by
    intro sol1
    let p2 : ActionPath P2.graph (iso.mapState P1.current) (iso.mapState sol1.target) :=
      transportActionPath iso sol1.path
    refine ⟨{
      target := iso.mapState sol1.target
      path := castPathStart hCurr.symm p2
      reachesDesired := by rw [hDes sol1.target, sol1.reachesDesired]
    }, rfl, ?_, ?_, ?_⟩
    · rw [castPathStart_length]; exact transportActionPath_length iso sol1.path
    · rw [castPathStart_cost]; exact transportActionPath_cost iso sol1.path
    · rw [castPathStart_actions]; exact transportActionPath_actions iso sol1.path
  have hBwd : ∀ sol2 : Solution P2,
      ∃ sol1 : Solution P1,
        sol1.target = iso.invState sol2.target ∧
        sol1.path.length = sol2.path.length ∧
        sol1.path.execCost = sol2.path.execCost := by
    intro sol2
    let p1 : ActionPath P1.graph (iso.invState P2.current) (iso.invState sol2.target) :=
      untransportActionPath iso sol2.path
    refine ⟨{
      target := iso.invState sol2.target
      path := castPathStart hCurrBwd p1
      reachesDesired := by rw [hDesBwd sol2.target, sol2.reachesDesired]
    }, rfl, ?_, ?_⟩
    · rw [castPathStart_length]; exact untransportActionPath_length iso sol2.path
    · rw [castPathStart_cost]; exact untransportActionPath_cost iso sol2.path
  refine ⟨?_, ?_, hFwd, hBwd⟩
  · unfold HasGap
    rw [hCurr, hDes P1.current]
  · constructor
    · rintro ⟨sol1⟩
      rcases hFwd sol1 with ⟨sol2, _⟩
      exact ⟨sol2⟩
    · rintro ⟨sol2⟩
      rcases hBwd sol2 with ⟨sol1, _⟩
      exact ⟨sol1⟩

/-!
## 3. Theorem 2: Anti-Lookup-Table Obstruction Under `B_dl` vs Compact Algorithmic Solver
-/

/-- Constructive duplicate-free enumeration of all `2^n` Boolean strings of length `n`. -/
private def foundationBitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := foundationBitStrings n
    prev.map (fun b => false :: b) ++ prev.map (fun b => true :: b)

private theorem foundationBitStrings_length (n : Nat) : (foundationBitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [foundationBitStrings, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

private theorem foundationBitStrings_nodup (n : Nat) : (foundationBitStrings n).Nodup := by
  induction n with
  | zero =>
    exact List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩
  | succ k ih =>
    dsimp only [foundationBitStrings]
    have hF : ((foundationBitStrings k).map (fun b => false :: b)).Nodup :=
      ih.map (fun b => false :: b) (fun _ _ hne hEq => hne (List.cons.inj hEq).2)
    have hT : ((foundationBitStrings k).map (fun b => true :: b)).Nodup :=
      ih.map (fun b => true :: b) (fun _ _ hne hEq => hne (List.cons.inj hEq).2)
    refine List.nodup_append.mpr ⟨hF, hT, ?_⟩
    intro x hxF y hyT hEq
    rcases List.mem_map.mp hxF with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hyT with ⟨_, _, rfl⟩
    cases hEq

private theorem foundationBitStrings_mem_length : ∀ (n : Nat) (b : List Bool),
    b ∈ foundationBitStrings n → b.length = n
  | 0, b, h => by
    cases h with
    | head => rfl
    | tail _ hNil => cases hNil
  | k + 1, b, h => by
    rcases List.mem_append.mp h with hF | hT
    · rcases List.mem_map.mp hF with ⟨prev, hPrev, rfl⟩
      exact congrArg Nat.succ (foundationBitStrings_mem_length k prev hPrev)
    · rcases List.mem_map.mp hT with ⟨prev, hPrev, rfl⟩
      exact congrArg Nat.succ (foundationBitStrings_mem_length k prev hPrev)

private theorem mem_foundationBitStrings_of_length : ∀ (n : Nat) (b : List Bool),
    b.length = n → b ∈ foundationBitStrings n
  | 0, [], _ => List.Mem.head _
  | 0, _ :: _, h => by cases h
  | k + 1, [], h => by cases h
  | k + 1, false :: rest, h =>
    List.mem_append_left _ (List.mem_map.mpr ⟨rest, mem_foundationBitStrings_of_length k rest (Nat.succ.inj h), rfl⟩)
  | k + 1, true :: rest, h =>
    List.mem_append_right _ (List.mem_map.mpr ⟨rest, mem_foundationBitStrings_of_length k rest (Nat.succ.inj h), rfl⟩)

private def removeFirst {α : Type} [DecidableEq α] (t : α) : List α → List α
  | [] => []
  | x :: xs => if x = t then xs else x :: removeFirst t xs

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {x t : α} {l : List α}
    (hne : x ≠ t) (hx : x ∈ l) : x ∈ removeFirst t l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    dsimp only [removeFirst]
    by_cases hyt : y = t
    · simp only [hyt, ↓reduceIte]
      cases hx with
      | head => exact False.elim (hne hyt)
      | tail _ hIn => exact hIn
    · simp only [hyt, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hIn => exact List.Mem.tail y (ih hIn)

private theorem removeFirst_length_of_mem {α : Type} [DecidableEq α] {t : α} {l : List α}
    (ht : t ∈ l) : (removeFirst t l).length + 1 = l.length := by
  induction l with
  | nil => cases ht
  | cons y ys ih =>
    dsimp only [removeFirst]
    by_cases hyt : y = t
    · simp only [hyt, ↓reduceIte, List.length_cons]
    · simp only [hyt, ↓reduceIte, List.length_cons]
      cases ht with
      | head => exact False.elim (hyt rfl)
      | tail _ hIn => exact congrArg Nat.succ (ih hIn)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (u v : List α), u.Nodup → (∀ x, x ∈ u → x ∈ v) → u.length ≤ v.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, v, hNd, hSub => by
    rcases List.nodup_cons.mp hNd with ⟨haNotInRest, hRestNd⟩
    have haInV : a ∈ v := hSub a (List.Mem.head rest)
    have hRestSub : ∀ x, x ∈ rest → x ∈ removeFirst a v := fun x hx =>
      mem_removeFirst_of_ne (fun hEq => haNotInRest (hEq ▸ hx)) (hSub x (List.Mem.tail a hx))
    have hIh := nodup_length_le_of_subset rest (removeFirst a v) hRestNd hRestSub
    have hLen := removeFirst_length_of_mem haInV
    simp only [List.length_cons]
    omega

/-- Constructive pigeonhole separation: if `u` is duplicate-free and `v.length < u.length`,
    there exists an explicit element `x ∈ u` with `x ∉ v` (zero `Classical.choice`). -/
private def findMissing {α : Type} [DecidableEq α] : List α → List α → Option α
  | [], _ => none
  | x :: xs, v => if x ∈ v then findMissing xs v else some x

private theorem findMissing_spec {α : Type} [DecidableEq α] :
    ∀ (u v : List α),
      (∀ x, findMissing u v = some x → x ∈ u ∧ x ∉ v) ∧
      (findMissing u v = none → ∀ x, x ∈ u → x ∈ v)
  | [], _ => ⟨(fun _ h => nomatch h), (fun _ _ hx => nomatch hx)⟩
  | x :: xs, v => by
    rcases findMissing_spec xs v with ⟨hSome, hNone⟩
    constructor
    · intro y hy
      dsimp only [findMissing] at hy
      by_cases hx : x ∈ v
      · simp only [hx, ↓reduceIte] at hy
        rcases hSome y hy with ⟨hyIn, hyNot⟩
        exact ⟨List.Mem.tail x hyIn, hyNot⟩
      · simp only [hx, ↓reduceIte] at hy
        cases hy
        exact ⟨List.Mem.head xs, hx⟩
    · intro hN y hy
      dsimp only [findMissing] at hN
      by_cases hx : x ∈ v
      · simp only [hx, ↓reduceIte] at hN
        cases hy with
        | head => exact hx
        | tail _ hIn => exact hNone hN y hIn
      · simp only [hx, ↓reduceIte] at hN
        cases hN

private theorem exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α]
    (u v : List α) (hNd : u.Nodup) (hLt : v.length < u.length) :
    ∃ x : α, x ∈ u ∧ x ∉ v := by
  cases hFind : findMissing u v with
  | some x =>
    exact ⟨x, (findMissing_spec u v).1 x hFind⟩
  | none =>
    have hSub : ∀ x, x ∈ u → x ∈ v := (findMissing_spec u v).2 hFind
    have hLe : u.length ≤ v.length := nodup_length_le_of_subset u v hNd hSub
    omega

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hDiff : (a + 1) + (b - (a + 1)) = b := Nat.add_sub_of_le h
  have hStep : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hPos : 0 < 2 ^ a := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow a 2 (by decide)))
    omega
  have hLe : 2 ^ (a + 1) ≤ 2 ^ b := by
    have hPos : 1 ≤ 2 ^ (b - (a + 1)) := Nat.one_le_pow (b - (a + 1)) 2 (by decide)
    have hMul := Nat.mul_le_mul_left (2 ^ (a + 1)) hPos
    rw [Nat.mul_one, ← Nat.pow_add, hDiff] at hMul
    exact hMul
  exact Nat.lt_of_lt_of_le hStep hLe

/-- Cyclic modular-increment graph on `2^k` states (`inc` advances `s ↦ (s + 1) mod 2^k`). -/
def cyclicOffsetGraph (k : Nat) : DetGraph Nat Bool where
  next s act :=
    let n := 2 ^ k
    if act then some ((s + 1) % n) else some s
  cost _ _ := 1

/-- Single problem in the `2^k` modular-offset family: start at `x`, desire `(x + 1) mod 2^k`. -/
def cyclicOffsetProblem (k x : Nat) : DetProblem Nat Bool where
  graph := cyclicOffsetGraph k
  current := x
  desired := fun s => decide (s = (x + 1) % (2 ^ k))

/-- Complete family of `2^k` modular-offset problems. -/
def cyclicOffsetFamily (k : Nat) : List (DetProblem Nat Bool) :=
  (List.range (2 ^ k)).map (cyclicOffsetProblem k)

/-- Compact constant-size algorithmic solver (`descriptionBits = 1`, `discoverySteps = 1`, `peakMemory = 1`)
    applying the universal `[true]` increment rule across all scales `k`. -/
def compactOffsetSolver : BoundedSolver Nat Bool where
  descriptionBits := 1
  solve := fun _ => [true]
  discoverySteps := fun _ => 1
  peakMemory := fun _ => 1

/-- Explicit lookup-table solver paying `2^k` bits of description length to store one entry per state. -/
def lookupTableOffsetSolver (k : Nat) : BoundedSolver Nat Bool where
  descriptionBits := 2 ^ k
  solve := fun _ => [true]
  discoverySteps := fun _ => 1
  peakMemory := fun _ => 2 ^ k

private theorem filter_all_true_length {α : Type} (l : List α) (p : α → Bool)
    (hAll : ∀ x, x ∈ l → p x = true) : (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons, hAll a (List.Mem.head rest)]
    simp only [List.length_cons]
    exact congrArg Nat.succ (ih (fun x hx => hAll x (List.Mem.tail a hx)))

private theorem filter_all_false_length {α : Type} (l : List α) (p : α → Bool)
    (hAll : ∀ x, x ∈ l → p x = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons, hAll a (List.Mem.head rest)]
    exact ih (fun x hx => hAll x (List.Mem.tail a hx))

/-- Anti-Lookup-Table Theorem under `B_dl`:
1. Constructive pigeonhole barrier: for any `B_dl < N` and any decoder mapping `B_dl`-bit programs
   to `N`-bit target tables, there exists an `N`-bit target table `target` with `target.length = N`
   that NO `B_dl`-bit program can represent (memorization requires `B_dl ≥ N`).
2. Scale separation on `cyclicOffsetFamily k`: for every scale `k ≥ 1` and fixed budget `B` with
   `1 ≤ B.maxSteps`, `1 ≤ B.maxMemory`, `1 ≤ B.maxDescriptionBits < 2^k`, the lookup-table solver
   scores `0` (`capabilityCount = 0`) because `2^k > B_dl`, whereas the compact algorithmic solver
   (`descriptionBits = 1`) solves ALL `2^k` problems (`capabilityCount = 2^k`). -/
theorem lookup_table_dl_obstruction_vs_compact_solver :
    (∀ (B_dl N : Nat) (decode : List Bool → List Bool),
      B_dl < N →
      ∃ target : List Bool,
        target.length = N ∧
        ∀ prog : List Bool, prog.length = B_dl → decode prog ≠ target) ∧
    (∀ (k : Nat) (B : ResourceBudget),
      1 ≤ B.maxSteps →
      1 ≤ B.maxMemory →
      1 ≤ B.maxDescriptionBits →
      B.maxDescriptionBits < 2 ^ k →
      (cyclicOffsetFamily k).length = 2 ^ k ∧
      capabilityCount (lookupTableOffsetSolver k) B (cyclicOffsetFamily k) = 0 ∧
      capabilityCount compactOffsetSolver B (cyclicOffsetFamily k) = 2 ^ k) := by
  constructor
  · intro B_dl N decode hLt
    let u := foundationBitStrings N
    let v := (foundationBitStrings B_dl).map decode
    have hvLen : v.length < u.length := by
      show ((foundationBitStrings B_dl).map decode).length < (foundationBitStrings N).length
      rw [List.length_map, foundationBitStrings_length, foundationBitStrings_length]
      exact two_pow_lt_two_pow hLt
    rcases exists_not_mem_of_nodup_lt u v (foundationBitStrings_nodup N) hvLen with ⟨target, hInU, hNotInV⟩
    refine ⟨target, foundationBitStrings_mem_length N target hInU, ?_⟩
    intro prog hProgLen hEq
    have hProgMem : prog ∈ foundationBitStrings B_dl := mem_foundationBitStrings_of_length B_dl prog hProgLen
    have hTargetInV : target ∈ v := List.mem_map.mpr ⟨prog, hProgMem, hEq⟩
    exact hNotInV hTargetInV
  · intro k B hSt hMem hDl1 hDlLt
    have hFamLen : (cyclicOffsetFamily k).length = 2 ^ k := by
      unfold cyclicOffsetFamily
      rw [List.length_map, List.length_range]
    refine ⟨hFamLen, ?_, ?_⟩
    · unfold capabilityCount
      apply filter_all_false_length
      intro P _
      unfold solvesWithinBudgetBool lookupTableOffsetSolver
      have hNotLe : ¬ (2 ^ k ≤ B.maxDescriptionBits) := by omega
      simp [hNotLe]
    · unfold capabilityCount
      rw [← hFamLen]
      apply filter_all_true_length
      intro P hP
      unfold cyclicOffsetFamily at hP
      rcases List.mem_map.mp hP with ⟨x, _, rfl⟩
      unfold solvesWithinBudgetBool compactOffsetSolver cyclicOffsetProblem cyclicOffsetGraph
      simp only [execActions, hDl1, hSt, hMem, decide_true, Bool.true_and, ↓reduceIte]

/-!
## 4. Theorem 3: Blind Traversal Exponential Blowup vs Quotient-Compressed Linear Search
-/

/-- Binary branching action alphabet (`goLeft` = `false`, `goRight` = `true`). -/
inductive TreeAction where
  | goLeft : TreeAction
  | goRight : TreeAction
  deriving DecidableEq, Repr

/-- Complete binary heap graph on positive integers: `goLeft s = 2 * s`, `goRight s = 2 * s + 1`. -/
def binaryTreeGraph : DetGraph Nat TreeAction where
  next s act :=
    match act with
    | .goLeft => some (2 * s)
    | .goRight => some (2 * s + 1)
  cost _ _ := 1

/-- Depth-`k` binary branching problem: start at root `1`, reach any state at depth `k` (`2^k ≤ s`). -/
def binaryTreeProblem (k : Nat) : DetProblem Nat TreeAction where
  graph := binaryTreeGraph
  current := 1
  desired := fun s => decide (2 ^ k ≤ s)

/-- Exact count of non-goal states strictly above depth `k` expanded by any breadth-first
    blind traversal before popping its first depth-`k` goal node: `∑_{d=0}^{k-1} 2^d = 2^k - 1`. -/
def blindTreeExpansions : Nat → Nat
  | 0 => 0
  | k + 1 => blindTreeExpansions k + 2 ^ k

theorem blindTreeExpansions_eq (k : Nat) : blindTreeExpansions k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    show blindTreeExpansions m + 2 ^ m + 1 = 2 ^ (m + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    omega

/-- Concrete action path produced by quotient compression `q(s) = depth(s)`:
    collapses all `2^d` states at depth `d` into one class and emits `k` left-steps. -/
def compressedLeftPath : Nat → List TreeAction
  | 0 => []
  | k + 1 => .goLeft :: compressedLeftPath k

theorem execActions_compressedLeftPath (s k : Nat) :
    execActions binaryTreeGraph s (compressedLeftPath k) = some (2 ^ k * s) := by
  induction k generalizing s with
  | zero =>
    simp [compressedLeftPath, execActions]
  | succ m ih =>
    change execActions binaryTreeGraph (2 * s) (compressedLeftPath m) = some (2 ^ (m + 1) * s)
    rw [ih (2 * s)]
    congr 1
    rw [Nat.pow_succ, Nat.mul_assoc]

/-- Blind breadth-first solver on `binaryTreeProblem k`: expands all `2^k - 1` states at depths `< k`. -/
def blindTreeSolver (k : Nat) : BoundedSolver Nat TreeAction where
  descriptionBits := 2
  solve := fun _ => compressedLeftPath k
  discoverySteps := fun _ => blindTreeExpansions k
  peakMemory := fun _ => 2 ^ k

/-- Quotient-compressed solver collapsing depth layers `q(s) = depth(s)`: discovers a verified
    concrete path of length `k` in exactly `k` steps and `k + 1` memory units. -/
def compressedTreeSolver (k : Nat) : BoundedSolver Nat TreeAction where
  descriptionBits := 2
  solve := fun _ => compressedLeftPath k
  discoverySteps := fun _ => k
  peakMemory := fun _ => k + 1

private theorem four_mul_lt_two_pow_sub_one (k : Nat) (hk : 5 ≤ k) :
    4 * k < blindTreeExpansions k := by
  have hPow : ∀ m : Nat, 5 ≤ m → 4 * m + 1 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ j ih =>
      by_cases hj : j < 5
      · have hjEq : j = 4 := by omega
        subst hjEq
        decide
      · have hj5 : 5 ≤ j := by omega
        have hPrev := ih hj5
        rw [Nat.pow_succ, Nat.mul_two]
        omega
  have hEq := blindTreeExpansions_eq k
  have hLt := hPow k hk
  omega

/-- Combinatorial Explosion Separation Theorem: on the depth-`k` binary branching family
    `binaryTreeProblem k` under linear step/memory budget `B = (4 * k, 4 * k, 4)` for EVERY `k ≥ 5`:
1. The blind breadth-first solver expands `2^k - 1 > 4 * k` states and FAILS (`¬ SolvesWithinBudget`,
   `capabilityCount = 0`).
2. The quotient-compressed solver (`q(s) = depth(s)`) emits a verified concrete path reaching `2^k`
   (`desired (2^k) = true`) in exactly `k ≤ 4 * k` steps and `k + 1 ≤ 4 * k` memory (`SolvesWithinBudget`,
   `capabilityCount = 1`), with exponential work separation `k < 4 * k < 2^k - 1`. -/
theorem blind_traversal_exponential_vs_compressed_linear (k : Nat) (hk : 5 ≤ k) :
    let B : ResourceBudget := { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 }
    let P : DetProblem Nat TreeAction := binaryTreeProblem k
    blindTreeExpansions k + 1 = 2 ^ k ∧
    4 * k < blindTreeExpansions k ∧
    ¬ SolvesWithinBudget (blindTreeSolver k) B P ∧
    SolvesWithinBudget (compressedTreeSolver k) B P ∧
    capabilityCount (blindTreeSolver k) B [P] = 0 ∧
    capabilityCount (compressedTreeSolver k) B [P] = 1 := by
  dsimp only
  have hExpEq := blindTreeExpansions_eq k
  have hExpGt := four_mul_lt_two_pow_sub_one k hk
  have hBlindFail : ¬ SolvesWithinBudget (blindTreeSolver k)
      { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } (binaryTreeProblem k) := by
    intro h
    have hSt : blindTreeExpansions k ≤ 4 * k := h.2.1
    omega
  have hCompPass : SolvesWithinBudget (compressedTreeSolver k)
      { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } (binaryTreeProblem k) := by
    unfold SolvesWithinBudget compressedTreeSolver
    dsimp only
    refine ⟨by decide, by omega, by omega, 2 ^ k, ?_, ?_⟩
    · have hExec := execActions_compressedLeftPath 1 k
      rw [Nat.mul_one] at hExec
      exact hExec
    · simp [binaryTreeProblem]
  have hBlindCount : capabilityCount (blindTreeSolver k)
      { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } [binaryTreeProblem k] = 0 := by
    unfold capabilityCount
    rw [List.filter_cons]
    have hBool : solvesWithinBudgetBool (blindTreeSolver k)
        { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } (binaryTreeProblem k) = false := by
      cases hB : solvesWithinBudgetBool (blindTreeSolver k)
          { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } (binaryTreeProblem k) with
      | false => rfl
      | true => exact False.elim (hBlindFail ((solvesWithinBudgetBool_iff _ _ _).mp hB))
    rw [hBool]
    rfl
  have hCompCount : capabilityCount (compressedTreeSolver k)
      { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } [binaryTreeProblem k] = 1 := by
    unfold capabilityCount
    rw [List.filter_cons]
    have hBool : solvesWithinBudgetBool (compressedTreeSolver k)
        { maxSteps := 4 * k, maxMemory := 4 * k, maxDescriptionBits := 4 } (binaryTreeProblem k) = true :=
      (solvesWithinBudgetBool_iff _ _ _).mpr hCompPass
    rw [hBool]
    rfl
  exact ⟨hExpEq, hExpGt, hBlindFail, hCompPass, hBlindCount, hCompCount⟩

/-!
## 5. Theorem 4: Coherence Ascent Without an External Problem (`I_B = 0`)
-/

/-- Autonomous coherence-ascending dynamical system `(coherence, flow)` with monotone ascent
    `coherence s ≤ coherence (flow s)`. -/
structure CoherenceSystem (S : Type) where
  coherence : S → Nat
  flow : S → S
  monotoneAscent : ∀ s : S, coherence s ≤ coherence (flow s)

/-- Iterate a deterministic autonomous flow for `t` steps. -/
def iterFlow {S : Type} (flow : S → S) : Nat → S → S
  | 0, s => s
  | t + 1, s => iterFlow flow t (flow s)

private theorem iterFlow_fixed {S : Type} (flow : S → S) (x : S) (hFix : flow x = x) :
    ∀ t : Nat, iterFlow flow t x = x := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
    show iterFlow flow k (flow x) = x
    rw [hFix]
    exact ih

/-- Concrete 3-state coupled-clock witness: `outOfPhase` relaxes to `lockedWrongTime`
    (strict global coherence maximum `10`), while the external desired target is `lockedRightTime` (`coherence = 5`). -/
inductive ClockState where
  | outOfPhase : ClockState
  | lockedWrongTime : ClockState
  | lockedRightTime : ClockState
  deriving DecidableEq, Repr

/-- Autonomous coupled-clock system maximizing internal coherence (`0 → 10`). -/
def clockCoherenceSystem : CoherenceSystem ClockState where
  coherence
    | .outOfPhase => 0
    | .lockedWrongTime => 10
    | .lockedRightTime => 5
  flow
    | .outOfPhase => .lockedWrongTime
    | .lockedWrongTime => .lockedWrongTime
    | .lockedRightTime => .lockedWrongTime
  monotoneAscent s := by
    cases s <;> decide

/-- Controlled action graph on `ClockState`: action `false` follows coherence ascent (`lockedWrongTime`),
    action `true` steers to `lockedRightTime`. -/
def clockControlGraph : DetGraph ClockState Bool where
  next s act :=
    match act with
    | false => some (clockCoherenceSystem.flow s)
    | true => some .lockedRightTime
  cost _ _ := 1

/-- External clock problem: start `outOfPhase`, desire `lockedRightTime`. -/
def clockTargetProblem : DetProblem ClockState Bool where
  graph := clockControlGraph
  current := .outOfPhase
  desired := fun s => s == .lockedRightTime

/-- Goal-directed solver choosing action `[true]` to reach `lockedRightTime` in 1 step. -/
def clockGoalSolver : BoundedSolver ClockState Bool where
  descriptionBits := 1
  solve := fun _ => [true]
  discoverySteps := fun _ => 1
  peakMemory := fun _ => 1

/-- Coherence-Ascent vs Intelligence Obstruction Theorem ("Clocks Agreeing on the Wrong Time"):
1. General obstruction: for ANY autonomous `CoherenceSystem S` converging to a global coherence
   attractor `xStar` from `s0` without hitting `desired` before convergence (`∀ t < T, desired (iterFlow t s0) = false`
   and `desired xStar = false`), the flow attains maximal internal coherence at every `t ≥ T`
   yet NEVER solves the problem (`∀ t, desired (iterFlow t s0) = false`).
2. Concrete coupled-clock separation: `clockCoherenceSystem` strictly ascends coherence from `0` to
   its strict global maximum `10` at `t = 1` (`∀ y, coherence y ≤ 10`), yet fails `clockTargetProblem`
   at every `t : Nat`, whereas `clockGoalSolver` solves `clockTargetProblem` within budget `(1, 1, 1)`. -/
theorem coherence_ascent_without_problem_zero_intelligence :
    (∀ {S : Type} (C : CoherenceSystem S) (s0 xStar : S) (T : Nat) (desired : S → Bool),
      C.flow xStar = xStar →
      (∀ y : S, C.coherence y ≤ C.coherence xStar) →
      iterFlow C.flow T s0 = xStar →
      (∀ t : Nat, t < T → desired (iterFlow C.flow t s0) = false) →
      desired xStar = false →
      (∀ t : Nat, T ≤ t → C.coherence (iterFlow C.flow t s0) = C.coherence xStar) ∧
      (∀ t : Nat, desired (iterFlow C.flow t s0) = false)) ∧
    ((∀ y : ClockState, clockCoherenceSystem.coherence y ≤ clockCoherenceSystem.coherence .lockedWrongTime) ∧
      clockCoherenceSystem.coherence .outOfPhase < clockCoherenceSystem.coherence .lockedWrongTime ∧
      (∀ t : Nat, 1 ≤ t → iterFlow clockCoherenceSystem.flow t .outOfPhase = .lockedWrongTime) ∧
      (∀ t : Nat, clockTargetProblem.desired (iterFlow clockCoherenceSystem.flow t .outOfPhase) = false) ∧
      SolvesWithinBudget clockGoalSolver { maxSteps := 1, maxMemory := 1, maxDescriptionBits := 1 } clockTargetProblem) := by
  have hIterAdd : ∀ {S : Type} (f : S → S) (a b : Nat) (s : S),
      iterFlow f (a + b) s = iterFlow f b (iterFlow f a s) := by
    intro S f a b
    induction a with
    | zero => intro s; simp [iterFlow]
    | succ k ih =>
      intro s
      have hStep : (k + 1) + b = (k + b) + 1 := by omega
      rw [hStep]
      show iterFlow f (k + b) (f s) = iterFlow f b (iterFlow f k (f s))
      exact ih (f s)
  constructor
  · intro S C s0 xStar T desired hFix _ hReach hBefore hAtStar
    have hGe : ∀ t : Nat, T ≤ t → iterFlow C.flow t s0 = xStar := by
      intro t ht
      have hSplit : T + (t - T) = t := Nat.add_sub_of_le ht
      rw [← hSplit, hIterAdd, hReach, iterFlow_fixed C.flow xStar hFix (t - T)]
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [hGe t ht]
    · intro t
      by_cases hlt : t < T
      · exact hBefore t hlt
      · have hge : T ≤ t := by omega
        rw [hGe t hge]
        exact hAtStar
  · refine ⟨?_, by decide, ?_, ?_, ?_⟩
    · intro y; cases y <;> decide
    · intro t ht
      cases t with
      | zero => omega
      | succ k =>
        show iterFlow clockCoherenceSystem.flow k .lockedWrongTime = .lockedWrongTime
        exact iterFlow_fixed clockCoherenceSystem.flow .lockedWrongTime rfl k
    · intro t
      cases t with
      | zero => rfl
      | succ k =>
        have hEq : iterFlow clockCoherenceSystem.flow (k + 1) .outOfPhase = .lockedWrongTime := by
          show iterFlow clockCoherenceSystem.flow k .lockedWrongTime = .lockedWrongTime
          exact iterFlow_fixed clockCoherenceSystem.flow .lockedWrongTime rfl k
        rw [hEq]
        rfl
    · refine ⟨by decide, by decide, by decide, .lockedRightTime, rfl, rfl⟩

/-!
## 6. Theorem 5: Dynamic Problem-Space Reconstruction After Environment Shift
-/

/-- Environment parameterized by a hidden action polarity bit `shifted : Bool`:
    before shift (`false`), action `false` transitions `0 → 1` (goal);
    after shift (`true`), action `false` traps `0 → 0` and action `true` transitions `0 → 1`. -/
def shiftableGraph (shifted : Bool) : DetGraph (Fin 2) Bool where
  next s act :=
    if s.val = 0 then
      if act == shifted then some ⟨1, by decide⟩ else some ⟨0, by decide⟩
    else
      some ⟨1, by decide⟩
  cost _ _ := 1

/-- Problem instance under regime `shifted : Bool`: start at `0`, desire `1`. -/
def shiftableProblem (shifted : Bool) : DetProblem (Fin 2) Bool where
  graph := shiftableGraph shifted
  current := ⟨0, by decide⟩
  desired := fun s => s.val == 1

/-- Static fixed-space solver compiled for the pre-shift graph (`shifted = false`):
    always emits `[false]`. -/
def staticFixedSolver : BoundedSolver (Fin 2) Bool where
  descriptionBits := 1
  solve := fun _ => [false]
  discoverySteps := fun _ => 1
  peakMemory := fun _ => 1

/-- Adaptive self-updating problem-space solver: tests its cached action `false` against the
    live transition oracle `P.graph.next`; on the first contradiction (`k = 1`), switches its
    reconstructed action model to `true` and plans on the updated graph. -/
def adaptiveReconstructingSolver : BoundedSolver (Fin 2) Bool where
  descriptionBits := 3
  solve := fun P =>
    match P.graph.next P.current false with
    | some s' => if P.desired s' then [false] else [true]
    | none => [true]
  discoverySteps := fun P =>
    match P.graph.next P.current false with
    | some s' => if P.desired s' then 1 else 2
    | none => 2
  peakMemory := fun _ => 2

/-- Dynamic Problem-Space Reconstruction Theorem:
    When the environment shifts from `shiftableProblem false` to `shiftableProblem true`,
    the static fixed-space solver passes before the shift (`1`) and collapses after the shift (`0`,
    total `1 / 2`), whereas the adaptive contradiction-driven solver detects the first transition
    contradiction, updates its internal problem space in `2` steps, and solves BOTH regimes (`2 / 2`)
    within budget `(2, 2, 4)`. -/
theorem dynamic_space_reconstruction_recovers_after_shift :
    let B : ResourceBudget := { maxSteps := 2, maxMemory := 2, maxDescriptionBits := 4 }
    let P1 := shiftableProblem false
    let P2 := shiftableProblem true
    SolvesWithinBudget staticFixedSolver B P1 ∧
    ¬ SolvesWithinBudget staticFixedSolver B P2 ∧
    SolvesWithinBudget adaptiveReconstructingSolver B P1 ∧
    SolvesWithinBudget adaptiveReconstructingSolver B P2 ∧
    capabilityCount staticFixedSolver B [P1, P2] = 1 ∧
    capabilityCount adaptiveReconstructingSolver B [P1, P2] = 2 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, ⟨1, by decide⟩, rfl, rfl⟩
  · intro h
    rcases h.2.2.2 with ⟨t, hExec, hDes⟩
    have hEq : t = ⟨0, by decide⟩ := by
      cases hExec
      rfl
    rw [hEq] at hDes
    cases hDes
  · refine ⟨by decide, by decide, by decide, ⟨1, by decide⟩, rfl, rfl⟩
  · refine ⟨by decide, by decide, by decide, ⟨1, by decide⟩, rfl, rfl⟩

/-!
## 7. Theorem 6: Sound Problem-Space Compression Lift and Monotone Budget Capability
-/

/-- Sound problem-space compression morphism `(q, liftStep)` mapping a concrete problem `P_conc`
    to a compressed quotient/macro problem `P_abs` such that every abstract step lifts to a
    concrete admissible path preserving state projection `q` and desired-state satisfaction. -/
structure SpaceCompression {Sc Ac Sa Aa : Type}
    (P_conc : Problem Sc Ac) (P_abs : Problem Sa Aa) where
  project : Sc → Sa
  projectCurrent : project P_conc.current = P_abs.current
  goalSound : ∀ s : Sc, P_abs.desired (project s) = true → P_conc.desired s = true
  liftStep : ∀ (s : Sc) (a : Aa) (z' : Sa),
    P_abs.graph.step (project s) a z' →
    ∃ s' : Sc, project s' = z' ∧ Nonempty (ActionPath P_conc.graph s s')

private theorem liftAbstractPath {Sc Ac Sa Aa : Type}
    {P_conc : Problem Sc Ac} {P_abs : Problem Sa Aa}
    (comp : SpaceCompression P_conc P_abs) :
    ∀ {z1 z2 : Sa}, ActionPath P_abs.graph z1 z2 → (s1 : Sc) →
      comp.project s1 = z1 →
      ∃ s2 : Sc, comp.project s2 = z2 ∧ Nonempty (ActionPath P_conc.graph s1 s2)
  | _, _, .nil _, s1, hProj => ⟨s1, hProj, ⟨.nil s1⟩⟩
  | _, _, .cons act hStep rest, s1, hProj => by
    rw [← hProj] at hStep
    rcases comp.liftStep s1 act _ hStep with ⟨sMid, hMidProj, ⟨pHead⟩⟩
    rcases liftAbstractPath comp rest sMid hMidProj with ⟨sEnd, hEndProj, ⟨pTail⟩⟩
    exact ⟨sEnd, hEndProj, ⟨pHead.append pTail⟩⟩

private theorem filter_length_mono {α : Type} (l : List α) (p q : α → Bool)
    (hImp : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a with
    | false =>
      cases q a with
      | false => exact ih
      | true => exact Nat.le_trans ih (Nat.le_succ _)
    | true =>
      have hq : q a = true := hImp a hp
      rw [hq]
      exact Nat.succ_le_succ ih

/-- Sound Space Compression and Budget Monotonicity Theorem:
1. Any sound quotient/macro compression morphism `SpaceCompression P_conc P_abs` lifts every
   abstract solution `Solution P_abs` to a verified concrete solution (`Solvable P_abs → Solvable P_conc`).
2. Enlarging any component of multi-resource budget `B₁ ≤ B₂` in `ℕ³` monotonically preserves
   `SolvesWithinBudget` and `capabilityCount A B₁ F ≤ capabilityCount A B₂ F`. -/
theorem quotient_macro_lift_soundness_and_monotone_budget :
    (∀ {Sc Ac Sa Aa : Type} (P_conc : Problem Sc Ac) (P_abs : Problem Sa Aa),
      SpaceCompression P_conc P_abs → Solvable P_abs → Solvable P_conc) ∧
    (∀ {S A : Type} (solver : BoundedSolver S A) (B1 B2 : ResourceBudget)
      (family : List (DetProblem S A)),
      ResourceBudget.le B1 B2 →
      (∀ P : DetProblem S A, SolvesWithinBudget solver B1 P → SolvesWithinBudget solver B2 P) ∧
      capabilityCount solver B1 family ≤ capabilityCount solver B2 family) := by
  constructor
  · intro Sc Ac Sa Aa P_conc P_abs comp ⟨solAbs⟩
    rcases liftAbstractPath comp solAbs.path P_conc.current comp.projectCurrent with
      ⟨sEnd, hEndProj, ⟨pConc⟩⟩
    have hDes : P_conc.desired sEnd = true := by
      apply comp.goalSound sEnd
      rw [hEndProj]
      exact solAbs.reachesDesired
    exact ⟨{ target := sEnd, path := pConc, reachesDesired := hDes }⟩
  · intro S A solver B1 B2 family hLe
    have hStep : ∀ P : DetProblem S A, SolvesWithinBudget solver B1 P → SolvesWithinBudget solver B2 P := by
      intro P ⟨hDl, hSt, hMem, hWit⟩
      exact ⟨Nat.le_trans hDl hLe.2.2, Nat.le_trans hSt hLe.1, Nat.le_trans hMem hLe.2.1, hWit⟩
    refine ⟨hStep, ?_⟩
    unfold capabilityCount
    apply filter_length_mono
    intro P hB1
    exact (solvesWithinBudgetBool_iff solver B2 P).mpr (hStep P ((solvesWithinBudgetBool_iff solver B1 P).mp hB1))

end Link
