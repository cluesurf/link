import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Exact Break-Even Abstraction Threshold
-/

/-- Exact break-even abstraction economics: for any upfront discovery cost `cDisc`, baseline per-problem cost `cBase`, and strictly cheaper reuse cost `cReuse < cBase`, strict net savings hold iff `cDisc < n * (cBase - cReuse)`, the exact minimum integer horizon `nStar = cDisc / (cBase - cReuse) + 1` achieves strict net savings, and every horizon at or below `nBelow = cDisc / (cBase - cReuse)` achieves zero net amortization. -/
theorem break_even_abstraction_exact (cDisc cBase cReuse n : Nat) (h : cReuse < cBase) :
    let nStar := cDisc / (cBase - cReuse) + 1
    let nBelow := cDisc / (cBase - cReuse)
    (cDisc + n * cReuse < n * cBase ↔ cDisc < n * (cBase - cReuse)) ∧
    cDisc + nStar * cReuse < nStar * cBase ∧
    nBelow * cBase ≤ cDisc + nBelow * cReuse ∧
    (∀ m : Nat, m ≤ nBelow → m * cBase ≤ cDisc + m * cReuse) := by
  dsimp only
  have hBaseEq : cBase = (cBase - cReuse) + cReuse :=
    (Nat.sub_add_cancel (Nat.le_of_lt h)).symm
  have hDiffPos : 0 < cBase - cReuse :=
    Nat.sub_pos_of_lt h
  have hDivMod : (cBase - cReuse) * (cDisc / (cBase - cReuse)) + cDisc % (cBase - cReuse) = cDisc :=
    Nat.div_add_mod cDisc (cBase - cReuse)
  have hModLt : cDisc % (cBase - cReuse) < cBase - cReuse :=
    Nat.mod_lt cDisc hDiffPos
  have hMulBase : ∀ k : Nat, k * cBase = k * (cBase - cReuse) + k * cReuse := by
    intro k
    calc
      k * cBase = k * ((cBase - cReuse) + cReuse) := congrArg (k * ·) hBaseEq
      _ = k * (cBase - cReuse) + k * cReuse := Nat.mul_add k (cBase - cReuse) cReuse
  have hBelowLe : (cDisc / (cBase - cReuse)) * (cBase - cReuse) ≤ cDisc := by
    calc
      (cDisc / (cBase - cReuse)) * (cBase - cReuse)
        = (cBase - cReuse) * (cDisc / (cBase - cReuse)) := Nat.mul_comm _ _
      _ ≤ (cBase - cReuse) * (cDisc / (cBase - cReuse)) + cDisc % (cBase - cReuse) :=
          Nat.le_add_right _ _
      _ = cDisc := hDivMod
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMulBase n]
    exact ⟨Nat.lt_of_add_lt_add_right, fun hlt => Nat.add_lt_add_right hlt (n * cReuse)⟩
  · have hStarLt : cDisc < (cDisc / (cBase - cReuse) + 1) * (cBase - cReuse) := by
      calc
        cDisc = (cBase - cReuse) * (cDisc / (cBase - cReuse)) + cDisc % (cBase - cReuse) :=
            hDivMod.symm
        _ < (cBase - cReuse) * (cDisc / (cBase - cReuse)) + (cBase - cReuse) :=
            Nat.add_lt_add_left hModLt _
        _ = (cDisc / (cBase - cReuse)) * (cBase - cReuse) + 1 * (cBase - cReuse) := by
            rw [Nat.mul_comm, Nat.one_mul]
        _ = (cDisc / (cBase - cReuse) + 1) * (cBase - cReuse) :=
            (Nat.add_mul _ _ _).symm
    rw [hMulBase (cDisc / (cBase - cReuse) + 1)]
    exact Nat.add_lt_add_right hStarLt _
  · rw [hMulBase (cDisc / (cBase - cReuse))]
    exact Nat.add_le_add_right hBelowLe _
  · intro m hm
    have hStep : m * (cBase - cReuse) ≤ (cDisc / (cBase - cReuse)) * (cBase - cReuse) :=
      Nat.mul_le_mul_right (cBase - cReuse) hm
    rw [hMulBase m]
    exact Nat.add_le_add_right (Nat.le_trans hStep hBelowLe) _

/-!
## 2. Greedy Width-1 Trap vs Frontier Width-2 Escape
-/

/-- Explicit 4-state non-convex meta-space separating greedy width-1 search from frontier width-2 search. -/
inductive MetaTrapState where
  | Start
  | SteppingStone
  | LocalPeak
  | GlobalPeak
  deriving DecidableEq, Repr

/-- Exact scalar score function over the 4-state non-convex meta-space. -/
def metaTrapScore : MetaTrapState → Nat
  | .Start => 0
  | .SteppingStone => 0
  | .LocalPeak => 1
  | .GlobalPeak => 10

/-- Directed neighbor transitions: `Start -> LocalPeak`, `Start -> SteppingStone`, `SteppingStone -> GlobalPeak`. -/
def metaTrapNeighbors : MetaTrapState → List MetaTrapState
  | .Start => [.LocalPeak, .SteppingStone]
  | .SteppingStone => [.GlobalPeak]
  | .LocalPeak => []
  | .GlobalPeak => []

/-- Expand one frontier state into its outgoing neighbors, retaining terminal states unchanged. -/
def expandMetaTrap (s : MetaTrapState) : List MetaTrapState :=
  match metaTrapNeighbors s with
  | [] => [s]
  | ns => ns

/-- Insert a state into a deduplicated candidate list sorted by descending `metaTrapScore`. -/
def insertByScoreDesc (x : MetaTrapState) : List MetaTrapState → List MetaTrapState
  | [] => [x]
  | y :: ys =>
    if x = y then
      y :: ys
    else if metaTrapScore x > metaTrapScore y then
      x :: y :: ys
    else
      y :: insertByScoreDesc x ys

/-- Deduplicate and sort a candidate pool by descending `metaTrapScore`. -/
def sortByScoreDesc : List MetaTrapState → List MetaTrapState
  | [] => []
  | x :: xs => insertByScoreDesc x (sortByScoreDesc xs)

/-- Maximum score attained across all states in a frontier. -/
def frontierMaxScore : List MetaTrapState → Nat
  | [] => 0
  | s :: rest => Nat.max (metaTrapScore s) (frontierMaxScore rest)

/-- Single step of width-`w` frontier search over the non-convex meta-space. -/
def frontierStep (w : Nat) (frontier : List MetaTrapState) : List MetaTrapState :=
  (sortByScoreDesc (frontier.flatMap expandMetaTrap)).take w

/-- Frontier state after `t` steps of width-`w` search starting from `[.Start]`. -/
def frontierRun (w : Nat) : Nat → List MetaTrapState
  | 0 => [.Start]
  | t + 1 => frontierStep w (frontierRun w t)

/-- Score achieved by greedy width-1 search (`w = 1`) at step `t`. -/
def greedyScore (t : Nat) : Nat :=
  frontierMaxScore (frontierRun 1 t)

/-- Score achieved by frontier width-2 search (`w = 2`) at step `t`. -/
def frontierTwoScore (t : Nat) : Nat :=
  frontierMaxScore (frontierRun 2 t)

private theorem greedy_frontier_trapped :
    ∀ t : Nat, frontierRun 1 (t + 1) = [.LocalPeak] := by
  intro t
  induction t with
  | zero =>
    rfl
  | succ k ih =>
    change frontierStep 1 (frontierRun 1 (k + 1)) = [.LocalPeak]
    rw [ih]
    rfl

private theorem frontier_two_global_peak :
    ∀ t : Nat, frontierRun 2 (t + 2) = [.GlobalPeak, .LocalPeak] := by
  intro t
  induction t with
  | zero =>
    rfl
  | succ k ih =>
    change frontierStep 2 (frontierRun 2 (k + 2)) = [.GlobalPeak, .LocalPeak]
    rw [ih]
    rfl

/-- Stepping-stone separation theorem: on the explicit 4-state non-convex meta-space, greedy width-1 search commits to `LocalPeak` and stays permanently trapped at `score = 1` for all `t ≥ 1`, whereas frontier width-2 search retains the zero-gain `SteppingStone` at step 1 and reaches `GlobalPeak` (`score = 10 > 1`) at step 2. -/
theorem greedy_width_one_trapped_vs_frontier_two :
    (∀ t : Nat, frontierRun 1 (t + 1) = [.LocalPeak]) ∧
    (∀ t : Nat, greedyScore (t + 1) = 1) ∧
    (MetaTrapState.SteppingStone ∈ frontierRun 2 1) ∧
    (MetaTrapState.GlobalPeak ∈ frontierRun 2 2) ∧
    frontierTwoScore 2 = 10 ∧
    (∀ t : Nat, frontierTwoScore (t + 2) = 10) ∧
    greedyScore 2 < frontierTwoScore 2 := by
  refine ⟨greedy_frontier_trapped, ?_, ?_, ?_, rfl, ?_, by decide⟩
  · intro t
    unfold greedyScore
    rw [greedy_frontier_trapped t]
    rfl
  · decide
  · decide
  · intro t
    unfold frontierTwoScore
    rw [frontier_two_global_peak t]
    rfl

/-!
## 3. Exact Finite No-Free-Lunch Conservation
-/

/-- Sum of solved indicators `(if g ∈ q then 1 else 0)` across a target universe list `u`. -/
def hitSum {α : Type} [DecidableEq α] (u q : List α) : Nat :=
  (u.map (fun g => if g ∈ q then 1 else 0)).sum

/-- Total number of single-target problems on `Fin n` solved by a fixed query list `q` summed over all targets `g ∈ List.finRange n`. -/
def totalSolved {n : Nat} (q : List (Fin n)) : Nat :=
  hitSum (List.finRange n) q

private theorem hitSum_nil {α : Type} [DecidableEq α] (u : List α) :
    hitSum u [] = 0 := by
  induction u with
  | nil =>
    rfl
  | cons x xs ih =>
    change (if x ∈ ([] : List α) then 1 else 0) + hitSum xs [] = 0
    rw [ih]
    rfl

private theorem hitSum_cons_of_not_mem {α : Type} [DecidableEq α]
    (u : List α) (a : α) (rest : List α) (haNotInU : a ∉ u) :
    hitSum u (a :: rest) = hitSum u rest := by
  induction u with
  | nil =>
    rfl
  | cons x xs ih =>
    have hxa : x ≠ a := fun h => haNotInU (h ▸ List.Mem.head xs)
    have haNotInXs : a ∉ xs := fun h => haNotInU (List.Mem.tail x h)
    have hTail := ih haNotInXs
    have hMem : (x ∈ a :: rest) ↔ (x ∈ rest) := by
      simp [List.mem_cons, hxa]
    unfold hitSum at hTail ⊢
    simp only [List.map_cons, List.sum_cons, hMem]
    omega

private theorem hitSum_cons_of_mem {α : Type} [DecidableEq α]
    (u : List α) (a : α) (rest : List α)
    (hu : u.Nodup) (haInU : a ∈ u) (haNotInRest : a ∉ rest) :
    hitSum u (a :: rest) = hitSum u rest + 1 := by
  induction u with
  | nil =>
    cases haInU
  | cons x xs ih =>
    rcases List.nodup_cons.mp hu with ⟨hxNotInXs, hxsNodup⟩
    cases decEq x a with
    | isTrue hxa =>
      subst hxa
      have hTail := hitSum_cons_of_not_mem xs x rest hxNotInXs
      unfold hitSum at hTail ⊢
      simp only [List.map_cons, List.sum_cons, List.mem_cons_self, ↓reduceIte, haNotInRest]
      omega
    | isFalse hxa =>
      have haInXs : a ∈ xs := by
        rcases List.mem_cons.mp haInU with hEq | hIn
        · exact False.elim (hxa hEq.symm)
        · exact hIn
      have hTail := ih hxsNodup haInXs
      have hMem : (x ∈ a :: rest) ↔ (x ∈ rest) := by
        simp [List.mem_cons, hxa]
      unfold hitSum at hTail ⊢
      simp only [List.map_cons, List.sum_cons, hMem]
      omega

private theorem hitSum_eq_length {α : Type} [DecidableEq α]
    (u q : List α) (hu : u.Nodup) (hq : q.Nodup) (hsub : ∀ x, x ∈ q → x ∈ u) :
    hitSum u q = q.length := by
  induction q with
  | nil =>
    exact hitSum_nil u
  | cons a rest ih =>
    rcases List.nodup_cons.mp hq with ⟨haNotInRest, hrestNodup⟩
    have haInU : a ∈ u := hsub a (List.Mem.head rest)
    have hsubRest : ∀ x, x ∈ rest → x ∈ u := fun x hx => hsub x (List.Mem.tail a hx)
    rw [hitSum_cons_of_mem u a rest hu haInU haNotInRest, ih hrestNodup hsubRest]
    rfl

private theorem totalSolved_eq_length {n : Nat} (q : List (Fin n)) (hq : q.Nodup) :
    totalSolved q = q.length :=
  hitSum_eq_length (List.finRange n) q (List.nodup_finRange n) hq (fun x _ => List.mem_finRange x)

/-- Exact finite No-Free-Lunch conservation on `Fin n`: any two non-repeating query strategies `q1` and `q2` of identical budget length `k` solve the exact same total number `k` of single-target problems summed uniformly over all targets `g ∈ List.finRange n`. -/
theorem finite_no_free_lunch_conservation {n k : Nat} (q1 q2 : List (Fin n))
    (hnd1 : q1.Nodup) (hnd2 : q2.Nodup)
    (hlen1 : q1.length = k) (hlen2 : q2.length = k) :
    totalSolved q1 = k ∧ totalSolved q2 = k ∧ totalSolved q1 = totalSolved q2 := by
  have h1 : totalSolved q1 = k := by
    rw [totalSolved_eq_length q1 hnd1, hlen1]
  have h2 : totalSolved q2 = k := by
    rw [totalSolved_eq_length q2 hnd2, hlen2]
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-!
## 4. Morphism Equate Strict Execution Shortcut
-/

/-- Weighted path category semantics assigning every path an executable transition and an additive execution cost. -/
structure WeightedPathSemantics (S Path : Type) where
  eval : Path → S → S
  comp : Path → Path → Path
  execCost : Path → Nat
  eval_comp : ∀ p q s, eval (comp p q) s = eval q (eval p s)
  cost_comp : ∀ p q, execCost (comp p q) = execCost p + execCost q

/-- Move 2b (Equate) strict execution shortcut and contextual congruence: replacing a path `p1` with a semantically equivalent cheaper path `p2` preserves exact goal satisfaction `G (eval p2 s) = G (eval p1 s)` while strictly decreasing true execution cost `execCost p2 < execCost p1`, both directly and inside any surrounding composition `pre ∘ p ∘ post`. -/
theorem morphism_equate_strict_execution_shortcut {S Path : Type}
    (W : WeightedPathSemantics S Path) (G : S → Bool) (p1 p2 : Path)
    (hEquiv : ∀ s : S, W.eval p2 s = W.eval p1 s)
    (hCheaper : W.execCost p2 < W.execCost p1) :
    (∀ s : S, G (W.eval p2 s) = G (W.eval p1 s)) ∧
    W.execCost p2 < W.execCost p1 ∧
    (∀ (pre post : Path) (s : S),
      G (W.eval (W.comp (W.comp pre p2) post) s) =
        G (W.eval (W.comp (W.comp pre p1) post) s) ∧
      W.execCost (W.comp (W.comp pre p2) post) <
        W.execCost (W.comp (W.comp pre p1) post)) := by
  refine ⟨?_, hCheaper, ?_⟩
  · intro s
    rw [hEquiv s]
  · intro pre post s
    constructor
    · rw [W.eval_comp, W.eval_comp, W.eval_comp, W.eval_comp, hEquiv (W.eval pre s)]
    · rw [W.cost_comp, W.cost_comp, W.cost_comp, W.cost_comp]
      omega

/-!
## 5. Meta-Category Lawvere Self-Application
-/

/-- Minimum of two extended natural costs in `ℕ ∪ {∞}`. -/
def Cost.min : Cost → Cost → Cost
  | .finite a, .finite b => .finite (Nat.min a b)
  | .finite a, .inf => .finite a
  | .inf, .finite b => .finite b
  | .inf, .inf => .inf

private theorem mk_cost_le_refl (a : Cost) : Cost.le a a := by
  cases a with
  | finite n => exact Nat.le_refl n
  | inf => trivial

private theorem mk_cost_le_trans {a b c : Cost}
    (hab : Cost.le a b) (hbc : Cost.le b c) : Cost.le a c := by
  cases a <;> cases b <;> cases c <;> simp only [Cost.le] at hab hbc ⊢
  all_goals first | trivial | exact False.elim hab | exact False.elim hbc | omega

private theorem mk_cost_zero_le (a : Cost) : Cost.le (.finite 0) a := by
  cases a with
  | finite n => exact Nat.zero_le n
  | inf => trivial

private theorem mk_cost_le_zero_eq {a : Cost} (h : Cost.le a (.finite 0)) : a = .finite 0 := by
  cases a with
  | finite n =>
    simp only [Cost.le] at h
    have hn : n = 0 := by omega
    rw [hn]
  | inf =>
    exact False.elim h

private theorem mk_cost_add_zero_left (a : Cost) : Cost.add (.finite 0) a = a := by
  cases a with
  | finite n =>
    simp [Cost.add]
  | inf =>
    rfl

private theorem mk_cost_add_zero_right (a : Cost) : Cost.add a (.finite 0) = a := by
  cases a with
  | finite n =>
    simp [Cost.add]
  | inf =>
    rfl

private theorem mk_cost_add_assoc (a b c : Cost) :
    Cost.add (Cost.add a b) c = Cost.add a (Cost.add b c) := by
  cases a <;> cases b <;> cases c <;> simp [Cost.add, Nat.add_assoc]

private theorem mk_cost_add_le_add {a1 a2 b1 b2 : Cost}
    (ha : Cost.le a1 a2) (hb : Cost.le b1 b2) :
    Cost.le (Cost.add a1 b1) (Cost.add a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp only [Cost.add, Cost.le] at ha hb ⊢
  all_goals first | trivial | exact False.elim ha | exact False.elim hb | omega

private theorem mk_cost_le_add_right (a b : Cost) : Cost.le a (Cost.add a b) := by
  cases a <;> cases b <;> simp only [Cost.add, Cost.le]
  all_goals first | trivial | omega

private theorem mk_cost_le_add_left (a b : Cost) : Cost.le b (Cost.add a b) := by
  cases a <;> cases b <;> simp only [Cost.add, Cost.le]
  all_goals first | trivial | omega

private theorem mk_cost_min_le_left (a b : Cost) : Cost.le (Cost.min a b) a := by
  cases a <;> cases b <;> simp only [Cost.min, Cost.le]
  all_goals first | trivial | exact Nat.min_le_left _ _ | exact Nat.le_refl _

private theorem mk_cost_min_le_right (a b : Cost) : Cost.le (Cost.min a b) b := by
  cases a <;> cases b <;> simp only [Cost.min, Cost.le]
  all_goals first | trivial | exact Nat.min_le_right _ _ | exact Nat.le_refl _

private theorem mk_cost_min_cases (a b : Cost) : Cost.min a b = a ∨ Cost.min a b = b := by
  cases a with
  | inf =>
    cases b with
    | inf => exact Or.inl rfl
    | finite n => exact Or.inr rfl
  | finite m =>
    cases b with
    | inf => exact Or.inl rfl
    | finite n =>
      cases Nat.le_total m n with
      | inl h =>
        left
        simp [Cost.min, Nat.min_eq_left h]
      | inr h =>
        right
        simp [Cost.min, Nat.min_eq_right h]

/-- Finite agent configuration `(quotientId, libraryId, searchId)` forming a meta-state in `S_meta`. -/
structure AgentState (nQ nL nS : Nat) where
  quotientId : Fin nQ
  libraryId : Fin nL
  searchId : Fin nS
  deriving DecidableEq, Repr

/-- Complete finite enumeration of all agent configurations in `AgentState nQ nL nS`. -/
def allAgentStates (nQ nL nS : Nat) : List (AgentState nQ nL nS) :=
  (List.finRange nQ).flatMap fun q =>
    (List.finRange nL).flatMap fun l =>
      (List.finRange nS).map fun s =>
        { quotientId := q, libraryId := l, searchId := s }

private theorem mem_allAgentStates {nQ nL nS : Nat} (a : AgentState nQ nL nS) :
    a ∈ allAgentStates nQ nL nS := by
  unfold allAgentStates
  refine List.mem_flatMap.mpr ⟨a.quotientId, List.mem_finRange a.quotientId, ?_⟩
  refine List.mem_flatMap.mpr ⟨a.libraryId, List.mem_finRange a.libraryId, ?_⟩
  refine List.mem_map.mpr ⟨a.searchId, List.mem_finRange a.searchId, ?_⟩
  cases a
  rfl

/-- Elementary direct agent edit witnessed by a finite entry in `editCost`. -/
def directEdit {α : Type} (editCost : α → α → Cost) (a b : α) (c : Nat) : Prop :=
  editCost a b = Cost.finite c

/-- Composable meta-morphisms (edit sequences) between finite agent configurations. -/
inductive MetaMor {α : Type} (step : α → α → Nat → Prop) : α → α → Type where
  | id (a : α) : MetaMor step a a
  | edit {a b : α} {c : Nat} (h : step a b c) : MetaMor step a b
  | comp {a b c : α} (f : MetaMor step a b) (g : MetaMor step b c) : MetaMor step a c

/-- Additive meta-cost over composable meta-morphisms (`metaCost id = 0`, `metaCost (comp f g) = metaCost f + metaCost g`). -/
def metaCost {α : Type} {step : α → α → Nat → Prop} {a b : α} : MetaMor step a b → Nat
  | .id _ => 0
  | .edit (c := c) _ => c
  | .comp f g => metaCost f + metaCost g

/-- Base distance table initialized with zero self-cost and direct edit costs. -/
def initMetaDist {α : Type} [DecidableEq α] (editCost : α → α → Cost) (x y : α) : Cost :=
  if x = y then Cost.finite 0 else editCost x y

/-- One Floyd-Warshall relaxation pass through intermediate agent state `u`. -/
def fwStep {α : Type} (u : α) (d : α → α → Cost) (x y : α) : Cost :=
  Cost.min (d x y) (Cost.add (d x u) (d u y))

/-- Iterated Floyd-Warshall shortest-path closure over a finite list of intermediate states. -/
def fwLoop {α : Type} : List α → (α → α → Cost) → (α → α → Cost)
  | [], d => d
  | u :: us, d => fwLoop us (fwStep u d)

/-- Exact constructive shortest-path Lawvere distance over finite agent configurations `AgentState nQ nL nS`. -/
def metaDist {nQ nL nS : Nat}
    (editCost : AgentState nQ nL nS → AgentState nQ nL nS → Cost) :
    AgentState nQ nL nS → AgentState nQ nL nS → Cost :=
  fwLoop (allAgentStates nQ nL nS) (initMetaDist editCost)

private theorem fwStep_le {α : Type} (u : α) (d : α → α → Cost) (x y : α) :
    Cost.le (fwStep u d x y) (d x y) :=
  mk_cost_min_le_left _ _

private theorem fwLoop_le {α : Type} (us : List α) (d : α → α → Cost) (x y : α) :
    Cost.le (fwLoop us d x y) (d x y) := by
  induction us generalizing d with
  | nil =>
    exact mk_cost_le_refl _
  | cons u rest ih =>
    exact mk_cost_le_trans (ih (fwStep u d)) (fwStep_le u d x y)

private theorem fwStep_invariant {α : Type}
    (u : α) (seen : List α) (d : α → α → Cost)
    (hZero : ∀ x, d x x = .finite 0)
    (hTri : ∀ x y, ∀ v ∈ seen, Cost.le (d x y) (Cost.add (d x v) (d v y))) :
    (∀ x, fwStep u d x x = .finite 0) ∧
    (∀ x y, ∀ v ∈ u :: seen,
      Cost.le (fwStep u d x y) (Cost.add (fwStep u d x v) (fwStep u d v y))) := by
  have hZero' : ∀ x, fwStep u d x x = .finite 0 := by
    intro x
    have hLe : Cost.le (fwStep u d x x) (d x x) := fwStep_le u d x x
    rw [hZero x] at hLe
    exact mk_cost_le_zero_eq hLe
  have hFixRight : ∀ x, fwStep u d x u = d x u := by
    intro x
    unfold fwStep
    rcases mk_cost_min_cases (d x u) (Cost.add (d x u) (d u u)) with hL | hR
    · exact hL
    · rw [hR, hZero u, mk_cost_add_zero_right]
  have hFixLeft : ∀ y, fwStep u d u y = d u y := by
    intro y
    unfold fwStep
    rcases mk_cost_min_cases (d u y) (Cost.add (d u u) (d u y)) with hL | hR
    · exact hL
    · rw [hR, hZero u, mk_cost_add_zero_left]
  refine ⟨hZero', ?_⟩
  intro x y v hv
  rcases List.mem_cons.mp hv with rfl | hvSeen
  · rw [hFixRight x, hFixLeft y]
    exact mk_cost_min_le_right _ _
  · unfold fwStep
    rcases mk_cost_min_cases (d x v) (Cost.add (d x u) (d u v)) with h1 | h1 <;>
    rcases mk_cost_min_cases (d v y) (Cost.add (d v u) (d u y)) with h2 | h2
    · rw [h1, h2]
      exact mk_cost_le_trans (mk_cost_min_le_left _ _) (hTri x y v hvSeen)
    · rw [h1, h2, ← mk_cost_add_assoc]
      exact mk_cost_le_trans (mk_cost_min_le_right _ _)
        (mk_cost_add_le_add (hTri x u v hvSeen) (mk_cost_le_refl _))
    · rw [h1, h2, mk_cost_add_assoc]
      exact mk_cost_le_trans (mk_cost_min_le_right _ _)
        (mk_cost_add_le_add (mk_cost_le_refl _) (hTri u y v hvSeen))
    · rw [h1, h2]
      exact mk_cost_le_trans (mk_cost_min_le_right _ _)
        (mk_cost_add_le_add (mk_cost_le_add_right _ _) (mk_cost_le_add_left _ _))

private theorem fwLoop_invariant {α : Type}
    (todo seen : List α) (d : α → α → Cost)
    (hZero : ∀ x, d x x = .finite 0)
    (hTri : ∀ x y, ∀ v ∈ seen, Cost.le (d x y) (Cost.add (d x v) (d v y))) :
    (∀ x, fwLoop todo d x x = .finite 0) ∧
    (∀ x y, ∀ v ∈ todo ++ seen,
      Cost.le (fwLoop todo d x y) (Cost.add (fwLoop todo d x v) (fwLoop todo d v y))) := by
  induction todo generalizing seen d with
  | nil =>
    exact ⟨hZero, hTri⟩
  | cons u rest ih =>
    rcases fwStep_invariant u seen d hZero hTri with ⟨hZero', hTri'⟩
    rcases ih (u :: seen) (fwStep u d) hZero' hTri' with ⟨hFinalZero, hFinalTri⟩
    refine ⟨hFinalZero, ?_⟩
    intro x y v hv
    have hv' : v ∈ rest ++ (u :: seen) := by
      rcases List.mem_append.mp hv with hInCons | hInSeen
      · rcases List.mem_cons.mp hInCons with rfl | hInRest
        · exact List.mem_append.mpr (Or.inr (List.Mem.head seen))
        · exact List.mem_append.mpr (Or.inl hInRest)
      · exact List.mem_append.mpr (Or.inr (List.Mem.tail u hInSeen))
    exact hFinalTri x y v hv'

private def MetaRealizable {α : Type} (editCost : α → α → Cost) (d : α → α → Cost) : Prop :=
  ∀ (a b : α) (c : Nat), d a b = Cost.finite c →
    Nonempty { m : MetaMor (directEdit editCost) a b // metaCost m = c }

private theorem initMetaDist_realizable {α : Type} [DecidableEq α]
    (editCost : α → α → Cost) :
    MetaRealizable editCost (initMetaDist editCost) := by
  intro a b c hEq
  unfold initMetaDist at hEq
  cases decEq a b with
  | isTrue hab =>
    subst hab
    simp only [↓reduceIte] at hEq
    cases hEq
    exact ⟨⟨MetaMor.id a, rfl⟩⟩
  | isFalse hab =>
    simp only [hab, ↓reduceIte] at hEq
    exact ⟨⟨MetaMor.edit hEq, rfl⟩⟩

private theorem fwStep_realizable {α : Type}
    (editCost : α → α → Cost) (u : α) (d : α → α → Cost)
    (hReal : MetaRealizable editCost d) :
    MetaRealizable editCost (fwStep u d) := by
  intro a b c hEq
  unfold fwStep at hEq
  rcases mk_cost_min_cases (d a b) (Cost.add (d a u) (d u b)) with hL | hR
  · rw [hL] at hEq
    exact hReal a b c hEq
  · rw [hR] at hEq
    cases h1 : d a u with
    | inf =>
      rw [h1] at hEq
      cases hEq
    | finite c1 =>
      cases h2 : d u b with
      | inf =>
        rw [h1, h2] at hEq
        cases hEq
      | finite c2 =>
        rw [h1, h2] at hEq
        cases hEq
        rcases hReal a u c1 h1 with ⟨⟨m1, hm1⟩⟩
        rcases hReal u b c2 h2 with ⟨⟨m2, hm2⟩⟩
        exact ⟨⟨MetaMor.comp m1 m2, by simp [metaCost, hm1, hm2]⟩⟩

private theorem fwLoop_realizable {α : Type}
    (editCost : α → α → Cost) (us : List α) (d : α → α → Cost)
    (hReal : MetaRealizable editCost d) :
    MetaRealizable editCost (fwLoop us d) := by
  induction us generalizing d with
  | nil =>
    exact hReal
  | cons u rest ih =>
    exact ih (fwStep u d) (fwStep_realizable editCost u d hReal)

private theorem initMetaDist_zero_self {α : Type} [DecidableEq α]
    (editCost : α → α → Cost) (x : α) :
    initMetaDist editCost x x = .finite 0 := by
  simp [initMetaDist]

private theorem initMetaDist_le_editCost {α : Type} [DecidableEq α]
    (editCost : α → α → Cost) (x y : α) :
    Cost.le (initMetaDist editCost x y) (editCost x y) := by
  unfold initMetaDist
  cases decEq x y with
  | isTrue hxy =>
    simp only [hxy, ↓reduceIte]
    exact mk_cost_zero_le _
  | isFalse hxy =>
    simp only [hxy, ↓reduceIte]
    exact mk_cost_le_refl _

/-- Exact `LawvereSpace` over finite agent configurations `AgentState nQ nL nS` induced by composable meta-edits `editCost`, formally realizing self-application with zero new primitives. -/
def metaLawvereSpace {nQ nL nS : Nat}
    (editCost : AgentState nQ nL nS → AgentState nQ nL nS → Cost) :
    LawvereSpace (AgentState nQ nL nS) where
  dist := metaDist editCost
  zero_self := by
    have hInv := fwLoop_invariant
      (allAgentStates nQ nL nS) [] (initMetaDist editCost)
      (initMetaDist_zero_self editCost)
      (fun _ _ _ hv => nomatch hv)
    exact hInv.1
  triangle := by
    have hInv := fwLoop_invariant
      (allAgentStates nQ nL nS) [] (initMetaDist editCost)
      (initMetaDist_zero_self editCost)
      (fun _ _ _ hv => nomatch hv)
    intro x y z
    have hy : y ∈ allAgentStates nQ nL nS ++ [] :=
      List.mem_append.mpr (Or.inl (mem_allAgentStates y))
    exact hInv.2 x z y hy

private theorem metaDist_le_metaCost {nQ nL nS : Nat}
    (editCost : AgentState nQ nL nS → AgentState nQ nL nS → Cost)
    {a b : AgentState nQ nL nS} (m : MetaMor (directEdit editCost) a b) :
    Cost.le ((metaLawvereSpace editCost).dist a b) (Cost.finite (metaCost m)) := by
  induction m with
  | id x =>
    rw [(metaLawvereSpace editCost).zero_self x]
    exact mk_cost_le_refl _
  | @edit u v c hEdit =>
    have hStep1 : Cost.le (metaDist editCost u v) (initMetaDist editCost u v) :=
      fwLoop_le (allAgentStates nQ nL nS) (initMetaDist editCost) u v
    have hStep2 : Cost.le (initMetaDist editCost u v) (editCost u v) :=
      initMetaDist_le_editCost editCost u v
    have hLe : Cost.le (metaDist editCost u v) (editCost u v) :=
      mk_cost_le_trans hStep1 hStep2
    rw [hEdit] at hLe
    exact hLe
  | @comp u v w f g ihf ihg =>
    have hTri := (metaLawvereSpace editCost).triangle u v w
    have hAdd := mk_cost_add_le_add ihf ihg
    exact mk_cost_le_trans hTri hAdd

/-- Self-application theorem: the meta-space of finite agent states `AgentState nQ nL nS` equipped with composable edits `MetaMor` and additive `metaCost` induces an exact `LawvereSpace` (`dist x x = Cost.finite 0` and directed triangle inequality), where `dist` universally lower-bounds every composable edit sequence and is attained by an explicit composable `MetaMor` whenever finite. -/
theorem meta_category_lawvere_self_application {nQ nL nS : Nat}
    (editCost : AgentState nQ nL nS → AgentState nQ nL nS → Cost) :
    let M : LawvereSpace (AgentState nQ nL nS) := metaLawvereSpace editCost
    (∀ a : AgentState nQ nL nS,
      metaCost (MetaMor.id (step := directEdit editCost) a) = 0) ∧
    (∀ {a b c : AgentState nQ nL nS}
      (f : MetaMor (directEdit editCost) a b)
      (g : MetaMor (directEdit editCost) b c),
      metaCost (MetaMor.comp f g) = metaCost f + metaCost g) ∧
    (∀ x : AgentState nQ nL nS, M.dist x x = Cost.finite 0) ∧
    (∀ x y z : AgentState nQ nL nS,
      Cost.le (M.dist x z) (Cost.add (M.dist x y) (M.dist y z))) ∧
    (∀ (a b : AgentState nQ nL nS) (m : MetaMor (directEdit editCost) a b),
      Cost.le (M.dist a b) (Cost.finite (metaCost m))) ∧
    (∀ (a b : AgentState nQ nL nS) (d : Nat),
      M.dist a b = Cost.finite d →
      Nonempty { m : MetaMor (directEdit editCost) a b // metaCost m = d }) := by
  dsimp only
  refine ⟨?_, ?_, (metaLawvereSpace editCost).zero_self,
    (metaLawvereSpace editCost).triangle, ?_, ?_⟩
  · intro _
    rfl
  · intro _ _ _ _ _
    rfl
  · intro a b m
    exact metaDist_le_metaCost editCost m
  · exact fwLoop_realizable editCost (allAgentStates nQ nL nS)
      (initMetaDist editCost) (initMetaDist_realizable editCost)

end Link
