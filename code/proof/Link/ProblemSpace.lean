import Link.LawvereQuasimetric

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
## Verified Deterministic A* Frontier Optimality, Step Preservation, and Finite Termination
-/

/-- Frontier state of deterministic A* search storing extended tentative path cost `gScore : α → Cost`,
    open frontier `openSet`, and expanded `closedSet`. -/
structure AStarState (α : Type) where
  gScore : α → Cost
  openSet : List α
  closedSet : List α

/-- Path-realizability: every finite tentative cost `gScore u = Cost.finite c` is realized by an
    actual admissible path `p : AdmissiblePath G start u` with exact weighted cost `p.cost w = c`. -/
def PathRealizable {α : Type} (G : TransitionSystem α) (w : α → α → Nat)
    (start : α) (gScore : α → Cost) : Prop :=
  ∀ u : α, gScore u = Cost.inf ∨
    ∃ c : Nat, gScore u = Cost.finite c ∧ Nonempty { p : AdmissiblePath G start u // p.cost w = c }

/-- Full inductive frontier invariant of deterministic A* search with consistent heuristic `h`:
    tracks start discovery, `gScore start = 0`, duplicate-free `closedSet`, open/closed disjointness,
    finiteness of discovered costs, `PathRealizable`, closed-set global optimality, and closed-edge relaxation. -/
def AStarInvariant {α : Type} (G : TransitionSystem α) (w : α → α → Nat)
    (start : α) (st : AStarState α) : Prop :=
  (start ∈ st.openSet ∨ start ∈ st.closedSet) ∧
  st.gScore start = Cost.finite 0 ∧
  st.closedSet.Nodup ∧
  (∀ u : α, u ∈ st.openSet → u ∉ st.closedSet) ∧
  (∀ u : α, (u ∈ st.openSet ∨ u ∈ st.closedSet) → st.gScore u ≠ Cost.inf) ∧
  PathRealizable G w start st.gScore ∧
  (∀ u : α, u ∈ st.closedSet →
    ∀ p : AdmissiblePath G start u, Cost.le (st.gScore u) (Cost.finite (p.cost w))) ∧
  (∀ u v : α, G.edge u v → u ∈ st.closedSet →
    (v ∈ st.openSet ∨ v ∈ st.closedSet) ∧
    Cost.le (st.gScore v) (Cost.add (st.gScore u) (Cost.finite (w u v))))

/-- Initial A* state sets `gScore start = Cost.finite 0` and `gScore u = Cost.inf` for all `u ≠ start`,
    placing `start` in `openSet` with empty `closedSet`. -/
def astarInit {α : Type} [DecidableEq α] (start : α) : AStarState α :=
  { gScore := fun s => if s = start then Cost.finite 0 else Cost.inf
    openSet := [start]
    closedSet := [] }

/-- Deterministic A* relaxation of one closed node `u` over its outgoing neighbor list `nbrs`.
    Under a consistent heuristic, already-closed neighbors never need re-opening. -/
def astarRelaxList {α : Type} [DecidableEq α]
    (w : α → α → Nat) (u : α) (gu : Cost) :
    List α → AStarState α → AStarState α
  | [], st => st
  | v :: vs, st =>
    if v ∈ st.closedSet then
      astarRelaxList w u gu vs st
    else
      let cand := Cost.add gu (Cost.finite (w u v))
      let newG : α → Cost := fun x =>
        if x = v then Cost.min (st.gScore v) cand else st.gScore x
      let newOpen := if v ∈ st.openSet then st.openSet else v :: st.openSet
      astarRelaxList w u gu vs { gScore := newG, openSet := newOpen, closedSet := st.closedSet }

/-- One deterministic A* pop-and-relax step: closes `sPop` (removing all occurrences from `openSet`)
    and relaxes its outgoing neighbor list `nbrs sPop`. -/
def astarStep {α : Type} [DecidableEq α]
    (w : α → α → Nat) (nbrs : α → List α) (st : AStarState α) (sPop : α) : AStarState α :=
  let popped : AStarState α :=
    { gScore := st.gScore
      openSet := st.openSet.filter (fun x => decide (x ≠ sPop))
      closedSet := sPop :: st.closedSet }
  astarRelaxList w sPop (st.gScore sPop) (nbrs sPop) popped

/-- Computable extended cost comparison `a ≤ b`. -/
def costLeBool : Cost → Cost → Bool
  | .finite a, .finite b => decide (a ≤ b)
  | .finite _, .inf => true
  | .inf, .finite _ => false
  | .inf, .inf => true

private theorem costLeBool_iff (a b : Cost) : costLeBool a b = true ↔ Cost.le a b := by
  cases a with
  | finite m =>
    cases b with
    | finite k => exact decide_eq_true_iff
    | inf => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | inf =>
    cases b with
    | finite _ => exact ⟨fun h => (by cases h), fun h => False.elim h⟩
    | inf => exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- `f`-score `gScore u + h u` in `Cost`. -/
def astarFScore {α : Type} (gScore : α → Cost) (h : α → Nat) (u : α) : Cost :=
  Cost.add (gScore u) (Cost.finite (h u))

/-- Computable minimum-`f` node selector on `openSet` (`none` iff `openSet = []`). -/
def pickMinOpen {α : Type} (gScore : α → Cost) (h : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best y =>
      if costLeBool (astarFScore gScore h y) (astarFScore gScore h best) then y else best) x)

/-- Result of fuel-bounded deterministic A* search. -/
inductive AStarResult (α : Type) where
  | found (goal : α) (cost : Nat) : AStarResult α
  | unreachable : AStarResult α
  | outOfFuel : AStarResult α
  deriving DecidableEq, Repr

/-- Deterministic A* search loop running up to `fuel` pop iterations. -/
def astarLoop {α : Type} [DecidableEq α]
    (w : α → α → Nat) (h : α → Nat) (isGoal : α → Bool) (nbrs : α → List α) :
    Nat → AStarState α → AStarResult α
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match pickMinOpen st.gScore h st.openSet with
    | none => .unreachable
    | some sPop =>
      if isGoal sPop then
        match st.gScore sPop with
        | .finite c => .found sPop c
        | .inf => .outOfFuel
      else
        astarLoop w h isGoal nbrs fuel (astarStep w nbrs st sPop)

private theorem path_append_cost {α : Type} {G : TransitionSystem α} (w : α → α → Nat)
    {a b c : α} (p : AdmissiblePath G a b) (q : AdmissiblePath G b c) :
    (p.append q).cost w = p.cost w + q.cost w := by
  induction p with
  | nil _ => exact (Nat.zero_add (q.cost w)).symm
  | cons _ rest ih =>
    show w _ _ + (rest.append q).cost w = (w _ _ + rest.cost w) + q.cost w
    rw [ih, Nat.add_assoc]

private theorem consistent_path_lower_bound {α : Type} (G : TransitionSystem α)
    (w : α → α → Nat) (h : α → Nat)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    {s t : α} (p : AdmissiblePath G s t) :
    h s ≤ p.cost w + h t := by
  induction p with
  | nil u =>
    show h u ≤ 0 + h u
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | @cons a b c hEdge rest ih =>
    show h a ≤ (w a b + rest.cost w) + h c
    rw [Nat.add_assoc]
    exact Nat.le_trans (hConsistent a b hEdge) (Nat.add_le_add_left ih (w a b))

private theorem cost_le_of_add_finite_le {a b : Cost} {k : Nat}
    (h : Cost.le (Cost.add a (Cost.finite k)) (Cost.add b (Cost.finite k))) :
    Cost.le a b := by
  cases a with
  | inf =>
    cases b with
    | inf => trivial
    | finite _ => exact False.elim h
  | finite m =>
    cases b with
    | inf => trivial
    | finite n =>
      simp only [Cost.add, Cost.le] at h
      exact Nat.le_of_add_le_add_right h

private theorem pickMinOpen_spec {α : Type} (gScore : α → Cost) (h : α → Nat)
    (l : List α) (sPop : α) (hPick : pickMinOpen gScore h l = some sPop) :
    sPop ∈ l ∧ ∀ v, v ∈ l → Cost.le (astarFScore gScore h sPop) (astarFScore gScore h v) := by
  have hFold : ∀ (xs : List α) (init : α),
      let res := xs.foldl (fun best y =>
        if costLeBool (astarFScore gScore h y) (astarFScore gScore h best) then y else best) init
      (res = init ∨ res ∈ xs) ∧
      Cost.le (astarFScore gScore h res) (astarFScore gScore h init) ∧
      (∀ v, v ∈ xs → Cost.le (astarFScore gScore h res) (astarFScore gScore h v)) := by
    intro xs
    induction xs with
    | nil =>
      intro init
      exact ⟨Or.inl rfl, Cost.le_refl _, fun _ hv => by cases hv⟩
    | cons y ys ih =>
      intro init
      dsimp only [List.foldl]
      cases hCmp : costLeBool (astarFScore gScore h y) (astarFScore gScore h init) with
      | true =>
        simp only [↓reduceIte]
        have hYLe : Cost.le (astarFScore gScore h y) (astarFScore gScore h init) :=
          (costLeBool_iff _ _).mp hCmp
        rcases ih y with ⟨hMem, hLeY, hAllYs⟩
        refine ⟨?_, Cost.le_trans hLeY hYLe, ?_⟩
        · rcases hMem with hEq | hIn
          · right
            rw [hEq]
            exact List.Mem.head ys
          · exact Or.inr (List.Mem.tail y hIn)
        · intro v hv
          cases hv with
          | head => exact hLeY
          | tail _ hIn => exact hAllYs v hIn
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hInitLe : Cost.le (astarFScore gScore h init) (astarFScore gScore h y) := by
          cases ha : astarFScore gScore h y with
          | inf => exact Cost.le_inf _
          | finite fy =>
            cases hb : astarFScore gScore h init with
            | inf =>
              rw [ha, hb] at hCmp
              cases hCmp
            | finite fi =>
              rw [ha, hb] at hCmp
              simp only [costLeBool] at hCmp
              have hNot : ¬ (fy ≤ fi) := of_decide_eq_false hCmp
              exact Nat.le_of_lt (Nat.lt_of_not_ge hNot)
        rcases ih init with ⟨hMem, hLeInit, hAllYs⟩
        refine ⟨?_, hLeInit, ?_⟩
        · rcases hMem with hEq | hIn
          · exact Or.inl hEq
          · exact Or.inr (List.Mem.tail y hIn)
        · intro v hv
          cases hv with
          | head => exact Cost.le_trans hLeInit hInitLe
          | tail _ hIn => exact hAllYs v hIn
  cases l with
  | nil => cases hPick
  | cons x xs =>
    dsimp only [pickMinOpen] at hPick
    have hEq := Option.some.inj hPick
    rcases hFold xs x with ⟨hMem, hLeX, hAllXs⟩
    rw [hEq] at hMem hLeX hAllXs
    refine ⟨?_, ?_⟩
    · rcases hMem with rfl | hIn
      · exact List.Mem.head xs
      · exact List.Mem.tail x hIn
    · intro v hv
      cases hv with
      | head => exact hLeX
      | tail _ hIn => exact hAllXs v hIn

/-- Frontier crossing lemma over `Cost`: any path from a discovered state to an unclosed target crosses
    `openSet` at some node `v` whose `gScore v + suffixCost` does not exceed total path cost. -/
private theorem astar_frontier_crossing {α : Type}
    (G : TransitionSystem α) (w : α → α → Nat)
    (start : α) (st : AStarState α)
    (hInv : AStarInvariant G w start st)
    {u target : α} (p : AdmissiblePath G u target) (prefixCost : Nat)
    (hDisc : u ∈ st.openSet ∨ u ∈ st.closedSet)
    (hGLe : Cost.le (st.gScore u) (Cost.finite prefixCost))
    (hNotClosed : target ∉ st.closedSet) :
    ∃ (v : α), v ∈ st.openSet ∧
      Nonempty { q : AdmissiblePath G v target //
        Cost.le (Cost.add (st.gScore v) (Cost.finite (q.cost w))) (Cost.finite (prefixCost + p.cost w)) } := by
  induction p generalizing prefixCost with
  | nil s =>
    rcases hDisc with hOpen | hClosed
    · refine ⟨s, hOpen, ⟨⟨.nil s, ?_⟩⟩⟩
      show Cost.le (Cost.add (st.gScore s) (Cost.finite 0)) (Cost.finite (prefixCost + 0))
      rw [Cost.add_zero_right, Nat.add_zero]
      exact hGLe
    · exact False.elim (hNotClosed hClosed)
  | @cons a b c hEdge rest ih =>
    rcases hDisc with hOpen | hClosed
    · refine ⟨a, hOpen, ⟨⟨.cons hEdge rest, ?_⟩⟩⟩
      show Cost.le (Cost.add (st.gScore a) (Cost.finite (w a b + rest.cost w)))
        (Cost.add (Cost.finite prefixCost) (Cost.finite (w a b + rest.cost w)))
      exact Cost.add_le_add hGLe (Cost.le_refl _)
    · have hStep := hInv.2.2.2.2.2.2.2 a b hEdge hClosed
      have hBLe : Cost.le (st.gScore b) (Cost.finite (prefixCost + w a b)) :=
        Cost.le_trans hStep.2 (Cost.add_le_add hGLe (Cost.le_refl _))
      rcases ih (prefixCost + w a b) hStep.1 hBLe hNotClosed with ⟨v, hvOpen, ⟨⟨q, hq⟩⟩⟩
      refine ⟨v, hvOpen, ⟨⟨q, ?_⟩⟩⟩
      show Cost.le (Cost.add (st.gScore v) (Cost.finite (q.cost w)))
        (Cost.finite (prefixCost + (w a b + rest.cost w)))
      rw [← Nat.add_assoc]
      exact hq

/-- Consistent A* Pop Optimality Lemma: whenever `sPop ∈ st.openSet` minimizes `f = g + h` on `st.openSet`
    under `AStarInvariant` and `hConsistent`, `st.gScore sPop` is ALREADY globally optimal (`≤ p.cost w`)
    for EVERY admissible path `p : AdmissiblePath G start sPop`. -/
private theorem astar_pop_optimal {α : Type}
    (G : TransitionSystem α) (w : α → α → Nat) (h : α → Nat)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    (start : α) (st : AStarState α) (sPop : α)
    (hInv : AStarInvariant G w start st)
    (hPopOpen : sPop ∈ st.openSet)
    (hMinF : ∀ v, v ∈ st.openSet →
      Cost.le (astarFScore st.gScore h sPop) (astarFScore st.gScore h v))
    (p : AdmissiblePath G start sPop) :
    Cost.le (st.gScore sPop) (Cost.finite (p.cost w)) := by
  have hNotClosed : sPop ∉ st.closedSet := hInv.2.2.2.1 sPop hPopOpen
  have hStartLe : Cost.le (st.gScore start) (Cost.finite 0) := by
    rw [hInv.2.1]
    exact Cost.le_refl _
  rcases astar_frontier_crossing G w start st hInv p 0 hInv.1 hStartLe hNotClosed with
    ⟨v, hvOpen, ⟨⟨q, hq⟩⟩⟩
  rw [Nat.zero_add] at hq
  have hConsQ : h v ≤ q.cost w + h sPop := consistent_path_lower_bound G w h hConsistent q
  have hStep1 : Cost.le (Cost.add (st.gScore sPop) (Cost.finite (h sPop)))
      (Cost.add (st.gScore v) (Cost.finite (h v))) := hMinF v hvOpen
  have hStep2 : Cost.le (Cost.add (st.gScore v) (Cost.finite (h v)))
      (Cost.add (Cost.add (st.gScore v) (Cost.finite (q.cost w))) (Cost.finite (h sPop))) := by
    rw [Cost.add_assoc]
    exact Cost.add_le_add (Cost.le_refl _) hConsQ
  have hStep3 : Cost.le (Cost.add (Cost.add (st.gScore v) (Cost.finite (q.cost w))) (Cost.finite (h sPop)))
      (Cost.add (Cost.finite (p.cost w)) (Cost.finite (h sPop))) :=
    Cost.add_le_add hq (Cost.le_refl _)
  exact cost_le_of_add_finite_le (Cost.le_trans hStep1 (Cost.le_trans hStep2 hStep3))

private theorem astarRelaxList_spec {α : Type} [DecidableEq α]
    (G : TransitionSystem α) (w : α → α → Nat) (start u : α) (cU : Nat)
    (pU : AdmissiblePath G start u) (hpU : pU.cost w = cU) :
    ∀ (vs : List α) (st : AStarState α),
      (∀ v, v ∈ vs → G.edge u v) →
      (start ∈ st.openSet ∨ start ∈ st.closedSet) →
      st.gScore start = Cost.finite 0 →
      st.closedSet.Nodup →
      (∀ x, x ∈ st.openSet → x ∉ st.closedSet) →
      (∀ x, (x ∈ st.openSet ∨ x ∈ st.closedSet) → st.gScore x ≠ Cost.inf) →
      PathRealizable G w start st.gScore →
      (∀ x, x ∈ st.closedSet → ∀ p : AdmissiblePath G start x, Cost.le (st.gScore x) (Cost.finite (p.cost w))) →
      let st' := astarRelaxList w u (Cost.finite cU) vs st
      st'.closedSet = st.closedSet ∧
      (∀ x, x ∈ st.openSet → x ∈ st'.openSet) ∧
      (∀ x, Cost.le (st'.gScore x) (st.gScore x)) ∧
      (∀ x, x ∈ st.closedSet → st'.gScore x = st.gScore x) ∧
      (start ∈ st'.openSet ∨ start ∈ st'.closedSet) ∧
      st'.gScore start = Cost.finite 0 ∧
      st'.closedSet.Nodup ∧
      (∀ x, x ∈ st'.openSet → x ∉ st'.closedSet) ∧
      (∀ x, (x ∈ st'.openSet ∨ x ∈ st'.closedSet) → st'.gScore x ≠ Cost.inf) ∧
      PathRealizable G w start st'.gScore ∧
      (∀ x, x ∈ st'.closedSet → ∀ p : AdmissiblePath G start x, Cost.le (st'.gScore x) (Cost.finite (p.cost w))) ∧
      (∀ v, v ∈ vs →
        (v ∈ st'.openSet ∨ v ∈ st'.closedSet) ∧
        Cost.le (st'.gScore v) (Cost.finite (cU + w u v))) := by
  intro vs
  induction vs with
  | nil =>
    intro st _ hStart hG0 hNodup hDisj hFin hReal hClosedOpt
    exact ⟨rfl, fun _ hx => hx, fun _ => Cost.le_refl _, fun _ _ => rfl,
      hStart, hG0, hNodup, hDisj, hFin, hReal, hClosedOpt, fun _ hv => by cases hv⟩
  | cons v rest ih =>
    intro st hEdges hStart hG0 hNodup hDisj hFin hReal hClosedOpt
    have hEdgeV : G.edge u v := hEdges v (List.Mem.head rest)
    have hEdgesRest : ∀ x, x ∈ rest → G.edge u x := fun x hx => hEdges x (List.Mem.tail v hx)
    dsimp only [astarRelaxList]
    by_cases hvClosed : v ∈ st.closedSet
    · simp only [hvClosed, ↓reduceIte]
      rcases ih st hEdgesRest hStart hG0 hNodup hDisj hFin hReal hClosedOpt with
        ⟨hCl, hOpenSub, hGMono, hClEq, hS', hG0', hNd', hDj', hFn', hRl', hCO', hRest⟩
      refine ⟨hCl, hOpenSub, hGMono, hClEq, hS', hG0', hNd', hDj', hFn', hRl', hCO', ?_⟩
      intro x hx
      cases hx with
      | head =>
        refine ⟨Or.inr (hCl ▸ hvClosed), ?_⟩
        let pV : AdmissiblePath G start v := pU.append (.cons hEdgeV (.nil v))
        have hCostV : pV.cost w = cU + w u v := by
          dsimp only [pV]
          rw [path_append_cost, hpU]
          show cU + (w u v + 0) = cU + w u v
          rw [Nat.add_zero]
        rw [hClEq v hvClosed, ← hCostV]
        exact hClosedOpt v hvClosed pV
      | tail _ hIn => exact hRest x hIn
    · simp only [hvClosed, ↓reduceIte]
      let cand : Cost := Cost.add (Cost.finite cU) (Cost.finite (w u v))
      let newG : α → Cost := fun x => if x = v then Cost.min (st.gScore v) cand else st.gScore x
      let newOpen : List α := if v ∈ st.openSet then st.openSet else v :: st.openSet
      let st1 : AStarState α := { gScore := newG, openSet := newOpen, closedSet := st.closedSet }
      have hOpen1Sub : ∀ x, x ∈ st.openSet → x ∈ st1.openSet := by
        intro x hx
        dsimp only [st1, newOpen]
        split
        · exact hx
        · exact List.Mem.tail v hx
      have hvInOpen1 : v ∈ st1.openSet := by
        dsimp only [st1, newOpen]
        split
        · assumption
        · exact List.Mem.head _
      have hG1Le : ∀ x, Cost.le (st1.gScore x) (st.gScore x) := by
        intro x
        dsimp only [st1, newG]
        split
        · rename_i hEq; subst hEq; exact Cost.min_le_left _ _
        · exact Cost.le_refl _
      have hG1ClosedEq : ∀ x, x ∈ st.closedSet → st1.gScore x = st.gScore x := by
        intro x hx
        dsimp only [st1, newG]
        split
        · rename_i hEq; subst hEq; exact False.elim (hvClosed hx)
        · rfl
      have hStart1 : start ∈ st1.openSet ∨ start ∈ st1.closedSet := by
        rcases hStart with hO | hC
        · exact Or.inl (hOpen1Sub start hO)
        · exact Or.inr hC
      have hG01 : st1.gScore start = Cost.finite 0 := by
        apply Cost.le_zero_eq
        rw [← hG0]
        exact hG1Le start
      have hDisj1 : ∀ x, x ∈ st1.openSet → x ∉ st1.closedSet := by
        intro x hx
        dsimp only [st1, newOpen] at hx ⊢
        split at hx
        · exact hDisj x hx
        · cases hx with
          | head => exact hvClosed
          | tail _ hIn => exact hDisj x hIn
      have hFin1 : ∀ x, (x ∈ st1.openSet ∨ x ∈ st1.closedSet) → st1.gScore x ≠ Cost.inf := by
        intro x hx
        dsimp only [st1, newG]
        by_cases hxv : x = v
        · simp only [hxv, ↓reduceIte]
          intro hInf
          have hLe : Cost.le (Cost.min (st.gScore v) cand) cand := Cost.min_le_right _ _
          rw [hInf] at hLe
          exact False.elim hLe
        · simp only [hxv, ↓reduceIte]
          apply hFin x
          rcases hx with hO | hC
          · dsimp only [st1, newOpen] at hO
            split at hO
            · exact Or.inl hO
            · cases hO with
              | head => exact False.elim (hxv rfl)
              | tail _ hIn => exact Or.inl hIn
          · exact Or.inr hC
      have hReal1 : PathRealizable G w start st1.gScore := by
        intro x
        dsimp only [st1, newG]
        by_cases hxv : x = v
        · subst hxv
          simp only [↓reduceIte]
          rcases Cost.min_cases (st.gScore x) cand with hL | hR
          · rw [hL]
            exact hReal x
          · rw [hR]
            right
            refine ⟨cU + w u x, rfl, ⟨⟨pU.append (.cons hEdgeV (.nil x)), ?_⟩⟩⟩
            rw [path_append_cost, hpU]
            show cU + (w u x + 0) = cU + w u x
            rw [Nat.add_zero]
        · simp only [hxv, ↓reduceIte]
          exact hReal x
      have hClosedOpt1 : ∀ x, x ∈ st1.closedSet →
          ∀ p : AdmissiblePath G start x, Cost.le (st1.gScore x) (Cost.finite (p.cost w)) := by
        intro x hx p
        rw [hG1ClosedEq x hx]
        exact hClosedOpt x hx p
      rcases ih st1 hEdgesRest hStart1 hG01 hNodup hDisj1 hFin1 hReal1 hClosedOpt1 with
        ⟨hCl, hOpenSub, hGMono, hClEq, hS', hG0', hNd', hDj', hFn', hRl', hCO', hRest⟩
      refine ⟨hCl, fun x hx => hOpenSub x (hOpen1Sub x hx),
        fun x => Cost.le_trans (hGMono x) (hG1Le x),
        fun x hx => (hClEq x hx).trans (hG1ClosedEq x hx),
        hS', hG0', hNd', hDj', hFn', hRl', hCO', ?_⟩
      intro x hx
      cases hx with
      | head =>
        refine ⟨Or.inl (hOpenSub v hvInOpen1), ?_⟩
        have hVLe : Cost.le (st1.gScore v) (Cost.finite (cU + w u v)) := by
          dsimp only [st1, newG]
          simp only [↓reduceIte]
          exact Cost.min_le_right _ _
        exact Cost.le_trans (hGMono v) hVLe
      | tail _ hIn => exact hRest x hIn

private theorem astarStep_preserves_invariant {α : Type} [DecidableEq α]
    (G : TransitionSystem α) (w : α → α → Nat) (h : α → Nat) (nbrs : α → List α)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    (hNbrs : ∀ u v, G.edge u v ↔ v ∈ nbrs u)
    (start : α) (st : AStarState α) (sPop : α)
    (hInv : AStarInvariant G w start st)
    (hPopOpen : sPop ∈ st.openSet)
    (hMinF : ∀ v, v ∈ st.openSet →
      Cost.le (astarFScore st.gScore h sPop) (astarFScore st.gScore h v)) :
    AStarInvariant G w start (astarStep w nbrs st sPop) ∧
    (astarStep w nbrs st sPop).closedSet = sPop :: st.closedSet ∧
    (∀ x, x ∈ st.closedSet → (astarStep w nbrs st sPop).gScore x = st.gScore x) := by
  have hPopNotClosed : sPop ∉ st.closedSet := hInv.2.2.2.1 sPop hPopOpen
  have hPopFin : st.gScore sPop ≠ Cost.inf := hInv.2.2.2.2.1 sPop (Or.inl hPopOpen)
  have hPopReal : ∃ cPop : Nat, st.gScore sPop = Cost.finite cPop ∧
      Nonempty { p : AdmissiblePath G start sPop // p.cost w = cPop } := by
    rcases hInv.2.2.2.2.2.1 sPop with hInf | hWit
    · exact False.elim (hPopFin hInf)
    · exact hWit
  rcases hPopReal with ⟨cPop, hGPopEq, ⟨⟨pPop, hpPop⟩⟩⟩
  let popped : AStarState α :=
    { gScore := st.gScore
      openSet := st.openSet.filter (fun x => decide (x ≠ sPop))
      closedSet := sPop :: st.closedSet }
  have hPopStart : start ∈ popped.openSet ∨ start ∈ popped.closedSet := by
    by_cases hEq : start = sPop
    · exact Or.inr (hEq ▸ List.Mem.head _)
    · rcases hInv.1 with hO | hC
      · exact Or.inl (List.mem_filter.mpr ⟨hO, decide_eq_true hEq⟩)
      · exact Or.inr (List.Mem.tail sPop hC)
  have hPopNodup : popped.closedSet.Nodup :=
    List.nodup_cons.mpr ⟨hPopNotClosed, hInv.2.2.1⟩
  have hPopDisj : ∀ x, x ∈ popped.openSet → x ∉ popped.closedSet := by
    intro x hx hxC
    rcases List.mem_filter.mp hx with ⟨hxO, hNe⟩
    have hNe' : x ≠ sPop := of_decide_eq_true hNe
    cases hxC with
    | head => exact hNe' rfl
    | tail _ hIn => exact hInv.2.2.2.1 x hxO hIn
  have hPopFinAll : ∀ x, (x ∈ popped.openSet ∨ x ∈ popped.closedSet) → popped.gScore x ≠ Cost.inf := by
    intro x hx
    apply hInv.2.2.2.2.1 x
    rcases hx with hO | hC
    · exact Or.inl (List.mem_filter.mp hO).1
    · cases hC with
      | head => exact Or.inl hPopOpen
      | tail _ hIn => exact Or.inr hIn
  have hPopClosedOpt : ∀ x, x ∈ popped.closedSet →
      ∀ p : AdmissiblePath G start x, Cost.le (popped.gScore x) (Cost.finite (p.cost w)) := by
    intro x hx p
    cases hx with
    | head => exact astar_pop_optimal G w h hConsistent start st sPop hInv hPopOpen hMinF p
    | tail _ hIn => exact hInv.2.2.2.2.2.2.1 x hIn p
  have hEdgesPop : ∀ v, v ∈ nbrs sPop → G.edge sPop v := fun v hv => (hNbrs sPop v).mpr hv
  have hRel := astarRelaxList_spec G w start sPop cPop pPop hpPop (nbrs sPop) popped
    hEdgesPop hPopStart hInv.2.1 hPopNodup hPopDisj hPopFinAll hInv.2.2.2.2.2.1 hPopClosedOpt
  dsimp only [astarStep]
  rw [hGPopEq]
  rcases hRel with ⟨hCl, hOpenSub, hGMono, hClEq, hS', hG0', hNd', hDj', hFn', hRl', hCO', hNbrsRel⟩
  refine ⟨⟨hS', hG0', hNd', hDj', hFn', hRl', hCO', ?_⟩, hCl, fun x hx => hClEq x (List.Mem.tail sPop hx)⟩
  intro u v hEdge huCl
  rw [hCl] at huCl
  cases huCl with
  | head =>
    have hvIn : v ∈ nbrs sPop := (hNbrs sPop v).mp hEdge
    rcases hNbrsRel v hvIn with ⟨hDiscV, hLeV⟩
    have hPopG : (astarRelaxList w sPop (Cost.finite cPop) (nbrs sPop) popped).gScore sPop = Cost.finite cPop := by
      rw [hClEq sPop (List.Mem.head _)]
      exact hGPopEq
    rw [hPopG]
    exact ⟨hDiscV, hLeV⟩
  | tail _ huOld =>
    rcases hInv.2.2.2.2.2.2.2 u v hEdge huOld with ⟨hDiscV, hLeV⟩
    have huEq : (astarRelaxList w sPop (Cost.finite cPop) (nbrs sPop) popped).gScore u = st.gScore u :=
      hClEq u (List.Mem.tail sPop huOld)
    refine ⟨?_, ?_⟩
    · by_cases hvEq : v = sPop
      · exact Or.inr (hCl ▸ hvEq ▸ List.Mem.head _)
      · rcases hDiscV with hO | hC
        · exact Or.inl (hOpenSub v (List.mem_filter.mpr ⟨hO, decide_eq_true hvEq⟩))
        · exact Or.inr (hCl ▸ List.Mem.tail sPop hC)
    · rw [huEq]
      exact Cost.le_trans (hGMono v) hLeV

private def eraseElem {α : Type} [DecidableEq α] (t : α) : List α → List α
  | [] => []
  | x :: xs => if x = t then xs else x :: eraseElem t xs

private theorem mem_eraseElem_of_ne {α : Type} [DecidableEq α] {x t : α} {l : List α}
    (hne : x ≠ t) (hx : x ∈ l) : x ∈ eraseElem t l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    dsimp only [eraseElem]
    by_cases hyt : y = t
    · simp only [hyt, ↓reduceIte]
      cases hx with
      | head => exact False.elim (hne hyt)
      | tail _ hIn => exact hIn
    · simp only [hyt, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hIn => exact List.Mem.tail y (ih hIn)

private theorem length_eraseElem_of_mem {α : Type} [DecidableEq α] {t : α} {l : List α}
    (ht : t ∈ l) : (eraseElem t l).length + 1 = l.length := by
  induction l with
  | nil => cases ht
  | cons y ys ih =>
    dsimp only [eraseElem]
    by_cases hyt : y = t
    · simp only [hyt, ↓reduceIte]
      rfl
    · simp only [hyt, ↓reduceIte]
      cases ht with
      | head => exact False.elim (hyt rfl)
      | tail _ hIn =>
        show (eraseElem t ys).length + 1 + 1 = ys.length + 1
        exact congrArg Nat.succ (ih hIn)

private theorem nodup_length_le_universe {α : Type} [DecidableEq α]
    (l u : List α) (hnd : l.Nodup) (hSub : ∀ x, x ∈ l → x ∈ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hP := List.nodup_cons.mp hnd
    have hxU : x ∈ u := hSub x (List.Mem.head xs)
    have hSub' : ∀ y, y ∈ xs → y ∈ eraseElem x u := by
      intro y hy
      have hne : y ≠ x := fun hEq => hP.1 (hEq ▸ hy)
      exact mem_eraseElem_of_ne hne (hSub y (List.Mem.tail x hy))
    have hLe := ih (eraseElem x u) hP.2 hSub'
    rw [← length_eraseElem_of_mem hxU]
    exact Nat.succ_le_succ hLe

private theorem astarLoop_sound_and_terminates {α : Type} [DecidableEq α]
    (G : TransitionSystem α) (w : α → α → Nat)
    (h : α → Nat) (isGoal : α → Bool) (nbrs : α → List α)
    (stateSpace : List α) (start : α)
    (hGoalZero : ∀ g, isGoal g = true → h g = 0)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    (hNbrs : ∀ u v, G.edge u v ↔ v ∈ nbrs u)
    (hUniv : ∀ x : α, x ∈ stateSpace) :
    ∀ (fuel : Nat) (st : AStarState α),
      AStarInvariant G w start st →
      (∀ g, isGoal g = true → g ∉ st.closedSet) →
      stateSpace.length - st.closedSet.length + 1 ≤ fuel →
      match astarLoop w h isGoal nbrs fuel st with
      | .outOfFuel => False
      | .found gOpt c =>
        isGoal gOpt = true ∧
        Nonempty { pOpt : AdmissiblePath G start gOpt // pOpt.cost w = c } ∧
        (∀ (g : α) (p : AdmissiblePath G start g), isGoal g = true → c ≤ p.cost w) ∧
        (∀ (p : AdmissiblePath G start gOpt), c ≤ p.cost w)
      | .unreachable =>
        ∀ (g : α), AdmissiblePath G start g → isGoal g = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro st _ _ hFuel
    exact Nat.not_succ_le_zero _ hFuel
  | succ k ih =>
    intro st hInv hNoGoal hFuel
    dsimp only [astarLoop]
    cases hPick : pickMinOpen st.gScore h st.openSet with
    | none =>
      have hOpenNil : st.openSet = [] := by
        cases hO : st.openSet with
        | nil => rfl
        | cons _ _ =>
          rw [hO] at hPick
          cases hPick
      intro g p hGTrue
      have hStartLe : Cost.le (st.gScore start) (Cost.finite 0) := by
        rw [hInv.2.1]; exact Cost.le_refl _
      rcases astar_frontier_crossing G w start st hInv p 0 hInv.1 hStartLe (hNoGoal g hGTrue) with
        ⟨v, hvOpen, _⟩
      rw [hOpenNil] at hvOpen
      cases hvOpen
    | some sPop =>
      rcases pickMinOpen_spec st.gScore h st.openSet sPop hPick with ⟨hPopOpen, hMinF⟩
      cases hGoalPop : isGoal sPop with
      | true =>
        simp only [hGoalPop, ↓reduceIte]
        have hPopFin : st.gScore sPop ≠ Cost.inf := hInv.2.2.2.2.1 sPop (Or.inl hPopOpen)
        rcases hInv.2.2.2.2.2.1 sPop with hInf | ⟨c, hGPop, hWit⟩
        · exact False.elim (hPopFin hInf)
        · rw [hGPop]
          refine ⟨hGoalPop, hWit, ?_, ?_⟩
          · intro g p hGTrue
            have hStartLe : Cost.le (st.gScore start) (Cost.finite 0) := by
              rw [hInv.2.1]; exact Cost.le_refl _
            rcases astar_frontier_crossing G w start st hInv p 0 hInv.1 hStartLe (hNoGoal g hGTrue) with
              ⟨v, hvOpen, ⟨⟨q, hq⟩⟩⟩
            rw [Nat.zero_add] at hq
            have hAdmiss : Cost.le (Cost.finite (h v)) (Cost.finite (q.cost w)) :=
              admissible_heuristic_lower_bound G w h g (hGoalZero g hGTrue) hConsistent q
            have hPopZero : h sPop = 0 := hGoalZero sPop hGoalPop
            have hFMin : Cost.le (st.gScore sPop) (Cost.add (st.gScore v) (Cost.finite (h v))) := by
              have h0 := hMinF v hvOpen
              unfold astarFScore at h0
              rw [hPopZero, Cost.add_zero_right] at h0
              exact h0
            have hComb := Cost.le_trans hFMin (Cost.le_trans (Cost.add_le_add (Cost.le_refl _) hAdmiss) hq)
            rw [hGPop] at hComb
            exact hComb
          · intro p
            have hOpt := astar_pop_optimal G w h hConsistent start st sPop hInv hPopOpen hMinF p
            rw [hGPop] at hOpt
            exact hOpt
      | false =>
        simp only [hGoalPop, Bool.false_eq_true, ↓reduceIte]
        rcases astarStep_preserves_invariant G w h nbrs hConsistent hNbrs start st sPop hInv hPopOpen hMinF with
          ⟨hInv', hClosed', _⟩
        have hNoGoal' : ∀ g, isGoal g = true → g ∉ (astarStep w nbrs st sPop).closedSet := by
          intro g hg hgCl
          rw [hClosed'] at hgCl
          cases hgCl with
          | head => rw [hg] at hGoalPop; cases hGoalPop
          | tail _ hIn => exact hNoGoal g hg hIn
        have hClosedLe : (astarStep w nbrs st sPop).closedSet.length ≤ stateSpace.length :=
          nodup_length_le_universe _ stateSpace hInv'.2.2.1 (fun x _ => hUniv x)
        have hLenSucc : (astarStep w nbrs st sPop).closedSet.length = st.closedSet.length + 1 := by
          rw [hClosed']; rfl
        have hFuel' : stateSpace.length - (astarStep w nbrs st sPop).closedSet.length + 1 ≤ k := by omega
        exact ih (astarStep w nbrs st sPop) hInv' hNoGoal' hFuel'

/-- Verified Deterministic A* Completeness, Consistency Step-Preservation, Exact Optimality, and Finite Termination Theorem:
1. `astarInit start` (`gScore start = 0`, `gScore u = ∞` for `u ≠ start`) satisfies the full `AStarInvariant` including `PathRealizable`.
2. Pop + `astarRelaxList` step preservation: under consistent `h` (`h u ≤ w u v + h v`), every minimum-`f` expansion preserves `AStarInvariant` and strictly adds `sPop` to duplicate-free `closedSet` (`|closedSet'| = |closedSet| + 1`).
3. Exact goal-pop optimality: popping a minimum-`f` goal `sPop` guarantees `st.gScore sPop = Cost.finite c` realized by an actual admissible path `pOpt : AdmissiblePath G start sPop` with `c = d*(start, sPop) ≤ p.cost w` for EVERY goal `g` and EVERY path `p : AdmissiblePath G start g`.
4. Finite termination in `≤ |S|` pops: on any finite state list `stateSpace` (`∀ x, x ∈ stateSpace`), `astarLoop` with `stateSpace.length + 1` fuel NEVER runs out of fuel, terminating with either an exact globally optimal goal path `.found gOpt c` or certified `.unreachable`. -/
theorem astar_consistent_optimal {α : Type} [DecidableEq α]
    (G : TransitionSystem α) (w : α → α → Nat)
    (h : α → Nat) (isGoal : α → Bool) (nbrs : α → List α) (start : α)
    (hGoalZero : ∀ g, isGoal g = true → h g = 0)
    (hConsistent : ∀ u v, G.edge u v → h u ≤ w u v + h v)
    (hNbrs : ∀ u v, G.edge u v ↔ v ∈ nbrs u) :
    AStarInvariant G w start (astarInit start) ∧
    (∀ (st : AStarState α) (sPop : α),
      AStarInvariant G w start st →
      sPop ∈ st.openSet →
      (∀ v, v ∈ st.openSet →
        Cost.le (astarFScore st.gScore h sPop) (astarFScore st.gScore h v)) →
      AStarInvariant G w start (astarStep w nbrs st sPop) ∧
      (astarStep w nbrs st sPop).closedSet.length = st.closedSet.length + 1) ∧
    (∀ (st : AStarState α) (sPop : α),
      AStarInvariant G w start st →
      (∀ g, isGoal g = true → g ∉ st.closedSet) →
      sPop ∈ st.openSet →
      (∀ v, v ∈ st.openSet →
        Cost.le (astarFScore st.gScore h sPop) (astarFScore st.gScore h v)) →
      isGoal sPop = true →
      ∃ c : Nat,
        st.gScore sPop = Cost.finite c ∧
        Nonempty { pOpt : AdmissiblePath G start sPop // pOpt.cost w = c } ∧
        (∀ (g : α) (p : AdmissiblePath G start g), isGoal g = true → c ≤ p.cost w) ∧
        (∀ (p : AdmissiblePath G start sPop), c ≤ p.cost w)) ∧
    (∀ (stateSpace : List α), (∀ x : α, x ∈ stateSpace) →
      match astarLoop w h isGoal nbrs (stateSpace.length + 1) (astarInit start) with
      | .outOfFuel => False
      | .found gOpt c =>
        isGoal gOpt = true ∧
        Nonempty { pOpt : AdmissiblePath G start gOpt // pOpt.cost w = c } ∧
        (∀ (g : α) (p : AdmissiblePath G start g), isGoal g = true → c ≤ p.cost w) ∧
        (∀ (p : AdmissiblePath G start gOpt), c ≤ p.cost w)
      | .unreachable =>
        ∀ (g : α), AdmissiblePath G start g → isGoal g = true → False) := by
  have hInit : AStarInvariant G w start (astarInit start) := by
    refine ⟨Or.inl (List.Mem.head []), by simp [astarInit], List.nodup_nil,
      fun _ _ hC => (by cases hC), ?_, ?_, fun _ hC => (by cases hC), fun _ _ _ hC => (by cases hC)⟩
    · intro u hu
      rcases hu with hO | hC
      · cases hO with
        | head => simp [astarInit]
        | tail _ hNil => cases hNil
      · cases hC
    · intro u
      dsimp only [astarInit]
      by_cases hEq : u = start
      · subst hEq
        simp only [↓reduceIte]
        exact Or.inr ⟨0, rfl, ⟨⟨.nil u, rfl⟩⟩⟩
      · left
        simp only [hEq, ↓reduceIte]
  refine ⟨hInit, ?_, ?_, ?_⟩
  · intro st sPop hInv hPopOpen hMinF
    rcases astarStep_preserves_invariant G w h nbrs hConsistent hNbrs start st sPop hInv hPopOpen hMinF with
      ⟨hInv', hCl', _⟩
    exact ⟨hInv', by rw [hCl']; rfl⟩
  · intro st sPop hInv hNoGoal hPopOpen hMinF hPopGoal
    have hPopFin : st.gScore sPop ≠ Cost.inf := hInv.2.2.2.2.1 sPop (Or.inl hPopOpen)
    rcases hInv.2.2.2.2.2.1 sPop with hInf | ⟨c, hGPop, hWit⟩
    · exact False.elim (hPopFin hInf)
    · refine ⟨c, hGPop, hWit, ?_, ?_⟩
      · intro g p hGTrue
        have hStartLe : Cost.le (st.gScore start) (Cost.finite 0) := by
          rw [hInv.2.1]; exact Cost.le_refl _
        rcases astar_frontier_crossing G w start st hInv p 0 hInv.1 hStartLe (hNoGoal g hGTrue) with
          ⟨v, hvOpen, ⟨⟨q, hq⟩⟩⟩
        rw [Nat.zero_add] at hq
        have hAdmiss : Cost.le (Cost.finite (h v)) (Cost.finite (q.cost w)) :=
          admissible_heuristic_lower_bound G w h g (hGoalZero g hGTrue) hConsistent q
        have hPopZero : h sPop = 0 := hGoalZero sPop hPopGoal
        have hFMin : Cost.le (st.gScore sPop) (Cost.add (st.gScore v) (Cost.finite (h v))) := by
          have h0 := hMinF v hvOpen
          unfold astarFScore at h0
          rw [hPopZero, Cost.add_zero_right] at h0
          exact h0
        have hComb := Cost.le_trans hFMin (Cost.le_trans (Cost.add_le_add (Cost.le_refl _) hAdmiss) hq)
        rw [hGPop] at hComb
        exact hComb
      · intro p
        have hOpt := astar_pop_optimal G w h hConsistent start st sPop hInv hPopOpen hMinF p
        rw [hGPop] at hOpt
        exact hOpt
  · intro stateSpace hUniv
    exact astarLoop_sound_and_terminates G w h isGoal nbrs stateSpace start
      hGoalZero hConsistent hNbrs hUniv (stateSpace.length + 1) (astarInit start)
      hInit (fun _ _ hC => by cases hC) (by simp [astarInit])

end Link
