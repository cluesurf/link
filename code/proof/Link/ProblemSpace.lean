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
    exact (Nat.zero_add q.length).symm
  | cons _ rest ih =>
    show (rest.append q).length + 1 = (rest.length + 1) + q.length
    rw [ih, Nat.add_right_comm]

/-- Admissible path composition is strictly associative. -/
theorem path_append_assoc {α : Type} {G : TransitionSystem α} {a b c d : α}
    (p : AdmissiblePath G a b) (q : AdmissiblePath G b c) (r : AdmissiblePath G c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ =>
    rfl
  | cons _ rest ih =>
    exact congrArg (AdmissiblePath.cons _) (ih q)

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

/-- Consistent admissible heuristic lower-bounds exact weighted path cost for every path to `g` (pure constructive, zero `Classical.choice`). -/
theorem admissible_heuristic_lower_bound {α : Type} (G : TransitionSystem α)
    (w : α → α → Nat) (h : α → Nat) (g : α)
    (hGoal : h g = 0)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    {s : α} (p : AdmissiblePath G s g) :
    h s ≤ p.cost w := by
  induction p with
  | nil _ =>
    change h _ ≤ 0
    rw [hGoal]
    exact Nat.le_refl 0
  | cons hEdge rest ih =>
    exact Nat.le_trans (hConsistent _ _ hEdge) (Nat.add_le_add_left (ih hGoal) _)

/-!
## Three-Distance Strict Separation (`d_S < d_T < d_C`)
-/

/-- Finite 11-state branching problem space: a 6-state Gray-code spine (`spine 0 .. spine 5`) with one dead-end decoy branch off each intermediate spine node (`decoy 0 .. decoy 4`). -/
inductive BranchChainState where
  | spine (k : Fin 6) : BranchChainState
  | decoy (k : Fin 5) : BranchChainState
  deriving DecidableEq, Repr

/-- Structural 3-bit Gray-code representation on the 6-state spine. -/
def chainBits (s : Fin 6) : Bool × Bool × Bool :=
  match s.val with
  | 0 => (false, false, false)
  | 1 => (false, false, true)
  | 2 => (false, true, true)
  | 3 => (true, true, true)
  | 4 => (true, true, false)
  | _ => (true, false, false)

/-- Structural 3-bit representation extended to the branching problem space. -/
def branchBits : BranchChainState → Bool × Bool × Bool
  | .spine k => chainBits k
  | .decoy k => chainBits ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩

/-- Hamming structural distance `d_S` on 3-bit state representations. -/
def hammingDist3 (a b : Bool × Bool × Bool) : Nat :=
  (if a.1 ≠ b.1 then 1 else 0) +
  (if a.2.1 ≠ b.2.1 then 1 else 0) +
  (if a.2.2 ≠ b.2.2 then 1 else 0)

/-- Deterministic adjacency list for the 11-state branching chain: each intermediate spine node branches to a dead-end decoy before advancing to the next spine node. -/
def branchNeighbors : BranchChainState → List BranchChainState
  | .spine ⟨0, _⟩ => [.decoy ⟨0, by decide⟩, .spine ⟨1, by decide⟩]
  | .spine ⟨1, _⟩ => [.decoy ⟨1, by decide⟩, .spine ⟨2, by decide⟩]
  | .spine ⟨2, _⟩ => [.decoy ⟨2, by decide⟩, .spine ⟨3, by decide⟩]
  | .spine ⟨3, _⟩ => [.decoy ⟨3, by decide⟩, .spine ⟨4, by decide⟩]
  | .spine ⟨4, _⟩ => [.decoy ⟨4, by decide⟩, .spine ⟨5, by decide⟩]
  | .spine ⟨5, _⟩ => []
  | .decoy _ => []

/-- Transition system induced by `branchNeighbors`. -/
def branchSystem : TransitionSystem BranchChainState where
  edge u v := v ∈ branchNeighbors u

/-- Deterministic breadth-first blind-search expansion counter (counts non-goal state expansions until a goal is popped). -/
def bfsBlindExpansions {α : Type} [DecidableEq α]
    (neighbors : α → List α) (isGoal : α → Bool) :
    Nat → List α → List α → Nat
  | 0, _, _ => 0
  | _, [], _ => 0
  | fuel + 1, u :: queue, visited =>
    if u ∈ visited then
      bfsBlindExpansions neighbors isGoal fuel queue visited
    else if isGoal u then
      0
    else
      1 + bfsBlindExpansions neighbors isGoal fuel (queue ++ neighbors u) (u :: visited)

/-- Deterministic blind-search node-expansion distance `d_C` from `start` to `isGoal` with step fuel `fuel`. -/
def blindSearchDist {α : Type} [DecidableEq α]
    (neighbors : α → List α) (isGoal : α → Bool) (start : α) (fuel : Nat) : Nat :=
  bfsBlindExpansions neighbors isGoal fuel [start] []

private def s0 : Fin 6 := ⟨0, by decide⟩
private def s1 : Fin 6 := ⟨1, by decide⟩
private def s2 : Fin 6 := ⟨2, by decide⟩
private def s3 : Fin 6 := ⟨3, by decide⟩
private def s4 : Fin 6 := ⟨4, by decide⟩
private def s5 : Fin 6 := ⟨5, by decide⟩

private def branchPath05 : AdmissiblePath branchSystem (.spine s0) (.spine s5) :=
  .cons (b := BranchChainState.spine s1) (List.Mem.tail _ (List.Mem.head _))
    (.cons (b := BranchChainState.spine s2) (List.Mem.tail _ (List.Mem.head _))
      (.cons (b := BranchChainState.spine s3) (List.Mem.tail _ (List.Mem.head _))
        (.cons (b := BranchChainState.spine s4) (List.Mem.tail _ (List.Mem.head _))
          (.cons (b := BranchChainState.spine s5) (List.Mem.tail _ (List.Mem.head _))
            (.nil (BranchChainState.spine s5))))))

private theorem branch_path_to_goal_exact {u v : BranchChainState}
    (p : AdmissiblePath branchSystem u v) (hv : v = .spine s5) :
    match u with
    | .spine k => k.val + p.length = 5
    | .decoy _ => False := by
  induction p with
  | nil s =>
    subst hv
    rfl
  | @cons a b _ hEdge rest ih =>
    have ih' := ih hv
    cases a with
    | decoy k =>
      cases hEdge
    | spine k =>
      match k with
      | ⟨0, _⟩ =>
        rcases List.mem_cons.mp hEdge with rfl | hTail
        · exact False.elim ih'
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · change 0 + (rest.length + 1) = 5
            change 1 + rest.length = 5 at ih'
            omega
          · cases hNil
      | ⟨1, _⟩ =>
        rcases List.mem_cons.mp hEdge with rfl | hTail
        · exact False.elim ih'
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · change 1 + (rest.length + 1) = 5
            change 2 + rest.length = 5 at ih'
            omega
          · cases hNil
      | ⟨2, _⟩ =>
        rcases List.mem_cons.mp hEdge with rfl | hTail
        · exact False.elim ih'
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · change 2 + (rest.length + 1) = 5
            change 3 + rest.length = 5 at ih'
            omega
          · cases hNil
      | ⟨3, _⟩ =>
        rcases List.mem_cons.mp hEdge with rfl | hTail
        · exact False.elim ih'
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · change 3 + (rest.length + 1) = 5
            change 4 + rest.length = 5 at ih'
            omega
          · cases hNil
      | ⟨4, _⟩ =>
        rcases List.mem_cons.mp hEdge with rfl | hTail
        · exact False.elim ih'
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · change 4 + (rest.length + 1) = 5
            change 5 + rest.length = 5 at ih'
            omega
          · cases hNil
      | ⟨5, _⟩ =>
        cases hEdge

/-- Certified three-distance strict separation witness proving `d_S < d_T < d_C` (`d_S = 1 < 5 = d_T < 10 = d_C`) on the 11-state branching chain. -/
theorem three_distance_strict_separation :
    let dS := hammingDist3 (branchBits (.spine s0)) (branchBits (.spine s5))
    let dC := blindSearchDist branchNeighbors (fun s => s == .spine s5) (.spine s0) 20
    dS = 1 ∧
    IsShortestDist branchSystem (.spine s0) (.spine s5) 5 ∧
    dC = 10 ∧
    dS < 5 ∧
    5 < dC := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  refine ⟨⟨⟨branchPath05, rfl⟩⟩, ?_⟩
  intro p
  have hEq := branch_path_to_goal_exact p rfl
  change (0 : Nat) + p.length = 5 at hEq
  rw [Nat.zero_add] at hEq
  exact Nat.le_of_eq hEq.symm

/-!
## Verified Deterministic A* Frontier Optimality
-/

/-- Frontier state of deterministic A* search storing tentative path cost `gScore`, open frontier `openSet`, and expanded `closedSet`. -/
structure AStarState (α : Type) where
  gScore : α → Nat
  openSet : List α
  closedSet : List α

/-- Inductive frontier invariant of deterministic A* search. -/
def AStarInvariant {α : Type} (G : TransitionSystem α) (w : α → α → Nat)
    (start : α) (st : AStarState α) : Prop :=
  (start ∈ st.openSet ∨ start ∈ st.closedSet) ∧
  st.gScore start = 0 ∧
  (∀ u v : α, G.edge u v → u ∈ st.closedSet →
    (v ∈ st.openSet ∨ v ∈ st.closedSet) ∧ st.gScore v ≤ st.gScore u + w u v)

/-- Initial A* state places `start` in `openSet` with `gScore start = 0` and empty `closedSet`. -/
def astarInit {α : Type} [DecidableEq α] (start : α) : AStarState α :=
  { gScore := fun s => if s = start then 0 else 0
    openSet := [start]
    closedSet := [] }

/-- Deterministic A* relaxation of one closed node `u` over its outgoing neighbor list `nbrs`. -/
def astarRelaxList {α : Type} [DecidableEq α]
    (w : α → α → Nat) (u : α) (gu : Nat) :
    List α → AStarState α → AStarState α
  | [], st => st
  | v :: vs, st =>
    let cand := gu + w u v
    let newG : α → Nat := fun x =>
      if x = v then
        if v ∈ st.openSet ∨ v ∈ st.closedSet then Nat.min (st.gScore v) cand else cand
      else
        st.gScore x
    let newOpen := if v ∈ st.openSet ∨ v ∈ st.closedSet then st.openSet else v :: st.openSet
    astarRelaxList w u gu vs { gScore := newG, openSet := newOpen, closedSet := st.closedSet }

/-- Frontier crossing lemma: any path from a discovered state to an unclosed goal crosses `openSet` at some node `v` whose `gScore v + suffixCost` does not exceed total path cost. -/
private theorem astar_frontier_crossing {α : Type}
    (G : TransitionSystem α) (w : α → α → Nat)
    (start : α) (st : AStarState α)
    (hInv : AStarInvariant G w start st)
    {u goal : α} (p : AdmissiblePath G u goal) (prefixCost : Nat)
    (hDisc : u ∈ st.openSet ∨ u ∈ st.closedSet)
    (hGLe : st.gScore u ≤ prefixCost)
    (hGoalNotClosed : goal ∉ st.closedSet) :
    ∃ (v : α), v ∈ st.openSet ∧
      Nonempty { q : AdmissiblePath G v goal // st.gScore v + q.cost w ≤ prefixCost + p.cost w } := by
  induction p generalizing prefixCost with
  | nil s =>
    rcases hDisc with hOpen | hClosed
    · refine ⟨s, hOpen, ⟨⟨.nil s, ?_⟩⟩⟩
      show st.gScore s + 0 ≤ prefixCost + 0
      rw [Nat.add_zero, Nat.add_zero]
      exact hGLe
    · exact False.elim (hGoalNotClosed hClosed)
  | @cons a b c hEdge rest ih =>
    rcases hDisc with hOpen | hClosed
    · refine ⟨a, hOpen, ⟨⟨.cons hEdge rest, ?_⟩⟩⟩
      exact Nat.add_le_add_right hGLe _
    · have hStep := hInv.2.2 a b hEdge hClosed
      have hBLe : st.gScore b ≤ prefixCost + w a b :=
        Nat.le_trans hStep.2 (Nat.add_le_add_right hGLe (w a b))
      rcases ih (prefixCost + w a b) hStep.1 hBLe hGoalNotClosed with ⟨v, hvOpen, ⟨⟨q, hq⟩⟩⟩
      refine ⟨v, hvOpen, ⟨⟨q, ?_⟩⟩⟩
      show st.gScore v + q.cost w ≤ prefixCost + (w a b + rest.cost w)
      rw [← Nat.add_assoc]
      exact hq

/-- Verified deterministic A* optimality theorem: given `astarInit` (satisfying `AStarInvariant`), any consistent goal-set admissible heuristic `h`, and any A* state satisfying `AStarInvariant` with no goal yet closed, popping a minimum-`f = g + h` node `sPop ∈ openSet` that satisfies `isGoal sPop = true` guarantees exact global cost optimality `gScore sPop ≤ p.cost w` across EVERY goal `g` and EVERY admissible path `p` from `start` to `g`. -/
theorem astar_consistent_optimal {α : Type} [DecidableEq α]
    (G : TransitionSystem α) (w : α → α → Nat)
    (h : α → Nat) (isGoal : α → Bool) (start : α)
    (hGoalZero : ∀ g, isGoal g = true → h g = 0)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v) :
    AStarInvariant G w start (astarInit start) ∧
    (∀ (st : AStarState α) (sPop : α),
      AStarInvariant G w start st →
      (∀ g, isGoal g = true → g ∉ st.closedSet) →
      sPop ∈ st.openSet →
      (∀ v, v ∈ st.openSet → st.gScore sPop + h sPop ≤ st.gScore v + h v) →
      isGoal sPop = true →
      ∀ (g : α) (p : AdmissiblePath G start g),
        isGoal g = true → st.gScore sPop ≤ p.cost w) := by
  constructor
  · refine ⟨Or.inl (List.Mem.head []), ?_, ?_⟩
    · simp [astarInit]
    · intro _ _ _ hClosed
      cases hClosed
  · intro st sPop hInv hNoGoalClosed _hPopOpen hMinF hPopGoal g p hGTrue
    have hCross := astar_frontier_crossing G w start st hInv p 0
      hInv.1 (Nat.le_of_eq hInv.2.1) (hNoGoalClosed g hGTrue)
    rcases hCross with ⟨v, hvOpen, ⟨⟨q, hq⟩⟩⟩
    have hAdmiss : h v ≤ q.cost w :=
      admissible_heuristic_lower_bound G w h g (hGoalZero g hGTrue) hConsistent q
    have hPopZero : h sPop = 0 := hGoalZero sPop hPopGoal
    have hFMin : st.gScore sPop ≤ st.gScore v + h v := by
      have h0 := hMinF v hvOpen
      rw [hPopZero, Nat.add_zero] at h0
      exact h0
    have hBound1 : st.gScore v + h v ≤ st.gScore v + q.cost w :=
      Nat.add_le_add_left hAdmiss (st.gScore v)
    have hBound2 : st.gScore v + q.cost w ≤ p.cost w := by
      rw [Nat.zero_add] at hq
      exact hq
    exact Nat.le_trans hFMin (Nat.le_trans hBound1 hBound2)

end Link
