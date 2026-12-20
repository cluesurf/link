import Link.AdaptiveRealizability

/-!
# Link.ParametricConceptWorld: Structural Isomorphism & Zero-Exploration Schema Transfer

This module proves that structural isomorphisms between discrete deterministic concept worlds
transfer verified solutions with exact step-length and execution-cost preservation, yielding
a strict zero-exploration transfer advantage over cold-start search on parametric `k`-stage
chains while failing closed whenever structural isomorphism is broken.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Formalizes `ConceptWorldIso` between arbitrary deterministic option-valued transition
  problems `W1 : DetProblem S1 A1` and `W2 : DetProblem S2 A2` (`mapState`, `invState`,
  `mapAction`, `invAction`, left and right inverses, initial-state preservation, transition
  preservation, additive cost preservation, and goal preservation).
- Defines `transferSolution` lifting any `Solution W1.toProblem` along `ConceptWorldIso W1 W2`
  to a verified `Solution W2.toProblem` whose action sequence is `List.map iso.mapAction`
  with identical step length and identical `detExecCost`.
- Instantiates a parametric `k`-stage chain concept world (`k ≥ 2`) together with a genuinely
  non-identity renamed twin world (`TwinStage k`, `TwinOperator k`, reversed stage and operator
  indexing), proving zero-exploration transfer (`0` exploration steps) strictly beats the
  exact `≥ k` transition lower bound required to solve the twin world from scratch (`0 < k`).
- Constructs a parametric broken-isomorphism negative control (`brokenTwinChainWorld k`, where
  the final unlock operator is rewired to a self-loop) and proves both that the transferred
  action plan fails the goal (`isValidPlan = false`) and that no `ConceptWorldIso` exists.

Does not prove:
- Automatic discovery of an unknown `ConceptWorldIso` from unlabeled black-box interaction:
  the isomorphism `iso` is supplied or verified rather than solved automatically on
  worst-case graph-isomorphism-hard unlabeled graphs.
- Incomplete or approximate analogies and non-bijective homomorphisms (even between discrete
  deterministic concept worlds, as well as stochastic or continuous state spaces), which
  fall outside exact bijective `ConceptWorldIso`.
- An adversarial black-box exploration query-complexity lower bound over arbitrary learning
  or exploration algorithms: Part (b) proves a universal plan-length lower bound
  (`k ≤ acts.length`) on `twinChainWorld k` paired with declarative `discoverySteps = 0` on
  `transferredTwinSolver k`, and does not establish lower bounds on non-chain graph
  topologies beyond the proved parametric `k`-stage chain family.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Structural Isomorphism Between Deterministic Concept Worlds
-/

/-- Exact structural isomorphism between two deterministic discrete concept worlds `W1` and `W2`,
    witnessed by explicit state and action bijections preserving initial state, transitions,
    integer step costs, and goal predicates. -/
structure ConceptWorldIso {S1 A1 S2 A2 : Type}
    (W1 : DetProblem S1 A1) (W2 : DetProblem S2 A2) where
  mapState : S1 → S2
  invState : S2 → S1
  mapAction : A1 → A2
  invAction : A2 → A1
  leftInvState : ∀ s : S1, invState (mapState s) = s
  rightInvState : ∀ s : S2, mapState (invState s) = s
  leftInvAction : ∀ a : A1, invAction (mapAction a) = a
  rightInvAction : ∀ a : A2, mapAction (invAction a) = a
  mapCurrent : mapState W1.current = W2.current
  preserveNext : ∀ (s : S1) (a : A1),
    W2.graph.next (mapState s) (mapAction a) = (W1.graph.next s a).map mapState
  preserveCost : ∀ (s : S1) (a : A1),
    W2.graph.cost (mapState s) (mapAction a) = W1.graph.cost s a
  preserveGoal : ∀ (s : S1),
    W2.desired (mapState s) = W1.desired s

private def castWorldPathStart {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) : ActionPath G u' v :=
  h ▸ p

private theorem castWorldPathStart_length {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) :
    (castWorldPathStart h p).length = p.length := by
  subst h
  rfl

private theorem castWorldPathStart_execCost {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) :
    (castWorldPathStart h p).execCost = p.execCost := by
  subst h
  rfl

private theorem castWorldPathStart_actions {S A : Type} {G : ActionGraph S A} {u u' v : S}
    (h : u = u') (p : ActionPath G u v) :
    (castWorldPathStart h p).actions = p.actions := by
  subst h
  rfl

/-- Lift a valid `ActionPath` in `W1` directly into `W2` via `iso`. -/
private def mapActionPath {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) :
    {u v : S1} → ActionPath W1.graph.toActionGraph u v →
    ActionPath W2.graph.toActionGraph (iso.mapState u) (iso.mapState v)
  | _, _, .nil s => .nil (iso.mapState s)
  | _, _, .cons (u := u) (v := v) a hStep rest =>
    have hStep2 : W2.graph.toActionGraph.step (iso.mapState u) (iso.mapAction a) (iso.mapState v) := by
      show W2.graph.next (iso.mapState u) (iso.mapAction a) = some (iso.mapState v)
      rw [iso.preserveNext u a]
      have h1 : W1.graph.next u a = some v := hStep
      rw [h1]
      rfl
    .cons (iso.mapAction a) hStep2 (mapActionPath iso rest)

private theorem mapActionPath_actions {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) :
    {u v : S1} → (p : ActionPath W1.graph.toActionGraph u v) →
    (mapActionPath iso p).actions = p.actions.map iso.mapAction
  | _, _, .nil _ => rfl
  | _, _, .cons a _ rest => by
    show iso.mapAction a :: (mapActionPath iso rest).actions =
      iso.mapAction a :: rest.actions.map iso.mapAction
    rw [mapActionPath_actions iso rest]

private theorem mapActionPath_length {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) :
    {u v : S1} → (p : ActionPath W1.graph.toActionGraph u v) →
    (mapActionPath iso p).length = p.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by
    show (mapActionPath iso rest).length + 1 = rest.length + 1
    rw [mapActionPath_length iso rest]

private theorem mapActionPath_execCost {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) :
    {u v : S1} → (p : ActionPath W1.graph.toActionGraph u v) →
    (mapActionPath iso p).execCost = p.execCost
  | _, _, .nil _ => rfl
  | _, _, .cons (u := u) a _ rest => by
    show W2.graph.cost (iso.mapState u) (iso.mapAction a) + (mapActionPath iso rest).execCost =
      W1.graph.cost u a + rest.execCost
    rw [iso.preserveCost u a, mapActionPath_execCost iso rest]

private theorem execActions_of_actionPath {S A : Type} (G : DetGraph S A) :
    {u v : S} → (p : ActionPath G.toActionGraph u v) →
    execActions G u p.actions = some v
  | _, _, .nil _ => rfl
  | _, _, .cons (u := u) (v := mid) a hStep rest => by
    show (match G.next u a with | none => none | some s' => execActions G s' rest.actions) = some _
    have h1 : G.next u a = some mid := hStep
    rw [h1]
    exact execActions_of_actionPath G rest

private theorem detExecCost_of_actionPath {S A : Type} (G : DetGraph S A) :
    {u v : S} → (p : ActionPath G.toActionGraph u v) →
    detExecCost G u p.actions = p.execCost
  | _, _, .nil _ => rfl
  | _, _, .cons (u := u) (v := mid) a hStep rest => by
    show (match G.next u a with | none => 0 | some s' => G.cost u a + detExecCost G s' rest.actions) =
      G.cost u a + rest.execCost
    have h1 : G.next u a = some mid := hStep
    rw [h1]
    dsimp only
    rw [detExecCost_of_actionPath G rest]

/-- Transfer any verified `Solution` for `W1` into a verified `Solution` for `W2` via `iso`. -/
def transferSolution {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) (sol1 : Solution W1.toProblem) :
    Solution W2.toProblem where
  target := iso.mapState sol1.target
  path := castWorldPathStart (G := W2.graph.toActionGraph) iso.mapCurrent (mapActionPath iso sol1.path)
  reachesDesired := by
    show W2.desired (iso.mapState sol1.target) = true
    rw [iso.preserveGoal sol1.target]
    exact sol1.reachesDesired

private theorem transferSolution_actions {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) (sol1 : Solution W1.toProblem) :
    (transferSolution iso sol1).path.actions = sol1.path.actions.map iso.mapAction := by
  show (castWorldPathStart (G := W2.graph.toActionGraph) iso.mapCurrent
    (mapActionPath iso sol1.path)).actions = sol1.path.actions.map iso.mapAction
  rw [castWorldPathStart_actions]
  exact mapActionPath_actions iso sol1.path

private theorem transferSolution_length {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) (sol1 : Solution W1.toProblem) :
    (transferSolution iso sol1).path.length = sol1.path.length := by
  show (castWorldPathStart (G := W2.graph.toActionGraph) iso.mapCurrent
    (mapActionPath iso sol1.path)).length = sol1.path.length
  rw [castWorldPathStart_length]
  exact mapActionPath_length iso sol1.path

private theorem transferSolution_execCost {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) (sol1 : Solution W1.toProblem) :
    (transferSolution iso sol1).path.execCost = sol1.path.execCost := by
  show (castWorldPathStart (G := W2.graph.toActionGraph) iso.mapCurrent
    (mapActionPath iso sol1.path)).execCost = sol1.path.execCost
  rw [castWorldPathStart_execCost]
  exact mapActionPath_execCost iso sol1.path

private theorem transferSolution_detExecCost {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (iso : ConceptWorldIso W1 W2) (sol1 : Solution W1.toProblem) :
    detExecCost W2.graph W2.current (transferSolution iso sol1).path.actions =
      detExecCost W1.graph W1.current sol1.path.actions := by
  have hCost2 : detExecCost W2.graph W2.current (transferSolution iso sol1).path.actions =
      (transferSolution iso sol1).path.execCost :=
    detExecCost_of_actionPath W2.graph (u := W2.current) (transferSolution iso sol1).path
  have hCost1 : detExecCost W1.graph W1.current sol1.path.actions = sol1.path.execCost :=
    detExecCost_of_actionPath W1.graph (u := W1.current) sol1.path
  rw [hCost2, hCost1]
  exact transferSolution_execCost iso sol1

/-!
## 2. Parametric `k`-Stage Chain World, Renamed Twin World & Broken Negative Control
-/

/-- Parametric `k`-stage chain concept world: starts at stage `0`, unlocks stage `j -> j + 1`
    under operator `j`, and reaches the goal at stage `k`. -/
def parametricChainGraph (k : Nat) : DetGraph (Fin (k + 1)) (Fin k) where
  next s a :=
    match Nat.decEq s.val a.val with
    | isTrue _ => some ⟨s.val + 1, by have := a.isLt; omega⟩
    | isFalse _ => some s
  cost _ _ := 1

def parametricChainWorld (k : Nat) : DetProblem (Fin (k + 1)) (Fin k) where
  graph := parametricChainGraph k
  current := ⟨0, Nat.zero_lt_succ k⟩
  desired s := decide (s.val = k)

/-- Distinct renamed state type for the isomorphic twin world. -/
structure TwinStage (k : Nat) where
  remaining : Fin (k + 1)
  deriving DecidableEq

/-- Distinct renamed operator type for the isomorphic twin world. -/
structure TwinOperator (k : Nat) where
  channel : Fin k
  deriving DecidableEq

/-- Isomorphic renamed twin world: starts at `remaining = k`, decrements `channel + 1 -> channel`
    under `TwinOperator.mk channel`, and reaches the goal at `remaining = 0`. -/
def twinChainGraph (k : Nat) : DetGraph (TwinStage k) (TwinOperator k) where
  next s a :=
    match Nat.decEq s.remaining.val (a.channel.val + 1) with
    | isTrue _ => some ⟨⟨a.channel.val, by have := a.channel.isLt; omega⟩⟩
    | isFalse _ => some s
  cost _ _ := 1

def twinChainWorld (k : Nat) : DetProblem (TwinStage k) (TwinOperator k) where
  graph := twinChainGraph k
  current := ⟨⟨k, Nat.lt_succ_self k⟩⟩
  desired s := decide (s.remaining.val = 0)

/-- Broken negative-control twin world: identical to `twinChainWorld k` EXCEPT the final unlock
    operator (`channel = 0`, which unlocked `1 -> 0`) is rewired to a self-loop. -/
def brokenTwinChainGraph (k : Nat) : DetGraph (TwinStage k) (TwinOperator k) where
  next s a :=
    match Nat.decEq a.channel.val 0 with
    | isTrue _ => some s
    | isFalse _ =>
      match Nat.decEq s.remaining.val (a.channel.val + 1) with
      | isTrue _ => some ⟨⟨a.channel.val, by have := a.channel.isLt; omega⟩⟩
      | isFalse _ => some s
  cost _ _ := 1

def brokenTwinChainWorld (k : Nat) : DetProblem (TwinStage k) (TwinOperator k) where
  graph := brokenTwinChainGraph k
  current := ⟨⟨k, Nat.lt_succ_self k⟩⟩
  desired s := decide (s.remaining.val = 0)

/-- Non-identity reversing structural isomorphism from `parametricChainWorld k` to `twinChainWorld k`. -/
def chainTwinIso (k : Nat) :
    ConceptWorldIso (parametricChainWorld k) (twinChainWorld k) where
  mapState s := ⟨⟨k - s.val, by omega⟩⟩
  invState t := ⟨k - t.remaining.val, by omega⟩
  mapAction a := ⟨⟨k - 1 - a.val, by have := a.isLt; omega⟩⟩
  invAction b := ⟨k - 1 - b.channel.val, by have := b.channel.isLt; omega⟩
  leftInvState s := by
    apply Fin.ext
    dsimp only
    have := s.isLt
    omega
  rightInvState t := by
    cases t with
    | mk rem =>
      apply congrArg TwinStage.mk
      apply Fin.ext
      dsimp only
      have := rem.isLt
      omega
  leftInvAction a := by
    apply Fin.ext
    dsimp only
    have := a.isLt
    omega
  rightInvAction b := by
    cases b with
    | mk ch =>
      apply congrArg TwinOperator.mk
      apply Fin.ext
      dsimp only
      have := ch.isLt
      omega
  mapCurrent := by
    apply congrArg TwinStage.mk
    apply Fin.ext
    simp [parametricChainWorld]
  preserveNext s a := by
    have hs := s.isLt
    have ha := a.isLt
    show (twinChainGraph k).next ⟨⟨k - s.val, by omega⟩⟩ ⟨⟨k - 1 - a.val, by omega⟩⟩ =
      ((parametricChainGraph k).next s a).map
        (fun x : Fin (k + 1) => TwinStage.mk ⟨k - x.val, by omega⟩)
    unfold twinChainGraph parametricChainGraph
    dsimp only
    match hEq : Nat.decEq s.val a.val with
    | isTrue hT =>
      have hTwin : k - s.val = k - 1 - a.val + 1 := by omega
      match hTwinDec : Nat.decEq (k - s.val) (k - 1 - a.val + 1) with
      | isTrue _ =>
        dsimp only [Option.map]
        apply congrArg some
        apply congrArg TwinStage.mk
        apply Fin.ext
        dsimp only
        omega
      | isFalse hTwinF =>
        exact absurd hTwin hTwinF
    | isFalse hF =>
      have hTwinNe : k - s.val ≠ k - 1 - a.val + 1 := by omega
      match hTwinDec : Nat.decEq (k - s.val) (k - 1 - a.val + 1) with
      | isTrue hTwinT =>
        exact absurd hTwinT hTwinNe
      | isFalse _ =>
        rfl
  preserveCost _ _ := rfl
  preserveGoal s := by
    have hs := s.isLt
    show decide (k - s.val = 0) = decide (s.val = k)
    match Nat.decEq s.val k with
    | isTrue hEq =>
      simp [hEq]
    | isFalse hNe =>
      have hSub : k - s.val ≠ 0 := by omega
      simp [hNe, hSub]

private def chainPathFrom (k : Nat) :
    (remaining : Nat) → (hLe : remaining ≤ k) →
    ActionPath (parametricChainGraph k).toActionGraph
      ⟨k - remaining, by omega⟩ ⟨k, Nat.lt_succ_self k⟩
  | 0, _ =>
    castWorldPathStart
      (G := (parametricChainGraph k).toActionGraph)
      (u := (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))
      (u' := (⟨k - 0, by omega⟩ : Fin (k + 1)))
      (by apply Fin.ext; simp)
      (ActionPath.nil (G := (parametricChainGraph k).toActionGraph) ⟨k, Nat.lt_succ_self k⟩)
  | r + 1, hLe =>
    let cur : Fin (k + 1) := ⟨k - (r + 1), by omega⟩
    let act : Fin k := ⟨k - (r + 1), by omega⟩
    let nxt : Fin (k + 1) := ⟨k - r, by omega⟩
    have hStep : (parametricChainGraph k).toActionGraph.step cur act nxt := by
      show (parametricChainGraph k).next cur act = some nxt
      unfold parametricChainGraph
      dsimp only [cur, act, nxt]
      match hDec : Nat.decEq (k - (r + 1)) (k - (r + 1)) with
      | isTrue _ =>
        apply congrArg some
        apply Fin.ext
        dsimp only
        omega
      | isFalse hNe =>
        exact absurd rfl hNe
    .cons act hStep (chainPathFrom k r (by omega))

private theorem chainPathFrom_length (k remaining : Nat) (hLe : remaining ≤ k) :
    (chainPathFrom k remaining hLe).length = remaining := by
  induction remaining with
  | zero =>
    unfold chainPathFrom
    rw [castWorldPathStart_length]
    rfl
  | succ r ih =>
    unfold chainPathFrom
    show (chainPathFrom k r (by omega)).length + 1 = r + 1
    rw [ih (by omega)]

private theorem chainPathFrom_execCost (k remaining : Nat) (hLe : remaining ≤ k) :
    (chainPathFrom k remaining hLe).execCost = remaining := by
  induction remaining with
  | zero =>
    unfold chainPathFrom
    rw [castWorldPathStart_execCost]
    rfl
  | succ r ih =>
    unfold chainPathFrom
    show 1 + (chainPathFrom k r (by omega)).execCost = r + 1
    rw [ih (by omega)]
    omega

/-- Canonical optimal `k`-step solution for `parametricChainWorld k`. -/
def chainCanonicalSolution (k : Nat) : Solution (parametricChainWorld k).toProblem where
  target := ⟨k, Nat.lt_succ_self k⟩
  path := castWorldPathStart
    (G := (parametricChainGraph k).toActionGraph)
    (u := (⟨k - k, by omega⟩ : Fin (k + 1)))
    (u' := (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)))
    (by apply Fin.ext; simp)
    (chainPathFrom k k (Nat.le_refl k))
  reachesDesired := by
    show decide (k = k) = true
    simp

private theorem chainCanonicalSolution_length (k : Nat) :
    (chainCanonicalSolution k).path.length = k := by
  show (castWorldPathStart
    (G := (parametricChainGraph k).toActionGraph)
    (u := (⟨k - k, by omega⟩ : Fin (k + 1)))
    (u' := (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)))
    (by apply Fin.ext; simp)
    (chainPathFrom k k (Nat.le_refl k))).length = k
  rw [castWorldPathStart_length, chainPathFrom_length]

private theorem chainCanonicalSolution_execCost (k : Nat) :
    (chainCanonicalSolution k).path.execCost = k := by
  show (castWorldPathStart
    (G := (parametricChainGraph k).toActionGraph)
    (u := (⟨k - k, by omega⟩ : Fin (k + 1)))
    (u' := (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)))
    (by apply Fin.ext; simp)
    (chainPathFrom k k (Nat.le_refl k))).execCost = k
  rw [castWorldPathStart_execCost, chainPathFrom_execCost]

/-- Metered zero-exploration transfer solver on `twinChainWorld k`: replays the schema-mapped
    action plan directly with `0` exploration steps on the unseen twin world. -/
def transferredTwinSolver (k : Nat) : BoundedSolver (TwinStage k) (TwinOperator k) where
  descriptionBits := k * natBitWidth (k + 1) + 1
  solve _ := (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).path.actions
  discoverySteps _ := 0
  peakMemory _ := k + 1

/-- Every single step in `twinChainGraph k` reduces `remaining.val` by at most `1`. -/
private theorem twinChainGraph_step_drop_le_one (k : Nat) (s s' : TwinStage k) (a : TwinOperator k)
    (hStep : (twinChainGraph k).next s a = some s') :
    s.remaining.val ≤ s'.remaining.val + 1 := by
  unfold twinChainGraph at hStep
  dsimp only at hStep
  match hEq : Nat.decEq s.remaining.val (a.channel.val + 1) with
  | isTrue hT =>
    rw [hEq] at hStep
    dsimp only at hStep
    injection hStep with hsEq
    rw [← hsEq]
    dsimp only
    omega
  | isFalse _ =>
    rw [hEq] at hStep
    dsimp only at hStep
    injection hStep with hsEq
    rw [← hsEq]
    omega

/-- Along any action list of length `L`, `twinChainGraph k` reduces `remaining.val` by at most `L`. -/
private theorem twinChainGraph_exec_drop_le_length (k : Nat) :
    ∀ (acts : List (TwinOperator k)) (s t : TwinStage k),
      execActions (twinChainGraph k) s acts = some t →
      s.remaining.val ≤ t.remaining.val + acts.length
  | [], s, t, hExec => by
    simp only [execActions] at hExec
    injection hExec with hsEq
    rw [hsEq]
    exact Nat.le_refl _
  | a :: rest, s, t, hExec => by
    simp only [execActions] at hExec
    cases hNext : (twinChainGraph k).next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some mid =>
      rw [hNext] at hExec
      have h1 := twinChainGraph_step_drop_le_one k s mid a hNext
      have hRest := twinChainGraph_exec_drop_le_length k rest mid t hExec
      show s.remaining.val ≤ t.remaining.val + (rest.length + 1)
      omega

/-- Every valid plan solving `twinChainWorld k` has length at least `k`. -/
private theorem twinChainWorld_plan_length_ge (k : Nat) (acts : List (TwinOperator k))
    (hValid : isValidPlan (twinChainWorld k) acts = true) :
    k ≤ acts.length := by
  unfold isValidPlan at hValid
  cases hExec : execActions (twinChainWorld k).graph (twinChainWorld k).current acts with
  | none =>
    rw [hExec] at hValid
    cases hValid
  | some t =>
    rw [hExec] at hValid
    simp only [twinChainWorld, decide_eq_true_eq] at hValid
    have hDrop := twinChainGraph_exec_drop_le_length k acts (twinChainWorld k).current t hExec
    have hCur : (twinChainWorld k).current.remaining.val = k := rfl
    omega

/-- In `brokenTwinChainGraph k`, no transition can ever enter `remaining = 0` from `remaining ≥ 1`. -/
private theorem brokenTwinChainGraph_step_preserves_pos (k : Nat) (s s' : TwinStage k)
    (a : TwinOperator k) (hPos : 1 ≤ s.remaining.val)
    (hStep : (brokenTwinChainGraph k).next s a = some s') :
    1 ≤ s'.remaining.val := by
  unfold brokenTwinChainGraph at hStep
  dsimp only at hStep
  match hZero : Nat.decEq a.channel.val 0 with
  | isTrue _ =>
    rw [hZero] at hStep
    dsimp only at hStep
    injection hStep with hsEq
    rw [← hsEq]
    exact hPos
  | isFalse hNz =>
    rw [hZero] at hStep
    dsimp only at hStep
    match hEq : Nat.decEq s.remaining.val (a.channel.val + 1) with
    | isTrue _ =>
      rw [hEq] at hStep
      dsimp only at hStep
      injection hStep with hsEq
      rw [← hsEq]
      dsimp only
      omega
    | isFalse _ =>
      rw [hEq] at hStep
      dsimp only at hStep
      injection hStep with hsEq
      rw [← hsEq]
      exact hPos

private theorem brokenTwinChainGraph_exec_preserves_pos (k : Nat) :
    ∀ (acts : List (TwinOperator k)) (s t : TwinStage k),
      1 ≤ s.remaining.val →
      execActions (brokenTwinChainGraph k) s acts = some t →
      1 ≤ t.remaining.val
  | [], s, t, hPos, hExec => by
    simp only [execActions] at hExec
    injection hExec with hsEq
    rw [← hsEq]
    exact hPos
  | a :: rest, s, t, hPos, hExec => by
    simp only [execActions] at hExec
    cases hNext : (brokenTwinChainGraph k).next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some mid =>
      rw [hNext] at hExec
      have hMid := brokenTwinChainGraph_step_preserves_pos k s mid a hPos hNext
      exact brokenTwinChainGraph_exec_preserves_pos k rest mid t hMid hExec

private theorem brokenTwinChainWorld_never_valid (k : Nat) (hk : 2 ≤ k)
    (acts : List (TwinOperator k)) :
    isValidPlan (brokenTwinChainWorld k) acts = false := by
  unfold isValidPlan
  cases hExec : execActions (brokenTwinChainWorld k).graph (brokenTwinChainWorld k).current acts with
  | none => rfl
  | some t =>
    have hPos : 1 ≤ t.remaining.val :=
      brokenTwinChainGraph_exec_preserves_pos k acts (brokenTwinChainWorld k).current t
        (by show 1 ≤ k; omega) hExec
    show decide (t.remaining.val = 0) = false
    have hNe : t.remaining.val ≠ 0 := by omega
    simp [hNe]

/-!
## 3. Headline Theorem: Schema-Isomorphic Concept World Transfer
-/

/-- **Theorem (`schema_isomorphic_concept_world_transfer`)**:
    1. *Exact Soundness & Cost Preservation*: For any structural isomorphism
       `iso : ConceptWorldIso W1 W2` and any verified `sol1 : Solution W1.toProblem`,
       `transferSolution iso sol1` is a valid `Solution W2.toProblem` whose action sequence
       is `sol1.path.actions.map iso.mapAction`, with identical step length, identical
       `ActionPath.execCost`, identical `detExecCost`, and verified deterministic execution
       to `iso.mapState sol1.target` satisfying `W2.desired`.
    2. *Zero-Exploration Transfer Advantage*: For every parametric chain depth `k ≥ 2`,
       `transferredTwinSolver k` solves the genuinely renamed `twinChainWorld k` with
       `0` exploration steps (`discoverySteps = 0`) and exact plan length/cost `k`, whereas
       EVERY valid plan solving `twinChainWorld k` requires at least `k` transitions
       (`k ≤ acts.length`, strictly beating zero exploration since `0 < k`).
    3. *Broken-Isomorphism Negative Control*: For every `k ≥ 2`, on `brokenTwinChainWorld k`
       (where the final unlock operator is rewired to a self-loop), the transferred action plan
       fails the goal (`isValidPlan = false`) and no `ConceptWorldIso` exists between
       `parametricChainWorld k` and `brokenTwinChainWorld k`. -/
theorem schema_isomorphic_concept_world_transfer :
    (∀ {S1 A1 S2 A2 : Type} {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
      (iso : ConceptWorldIso W1 W2) (sol1 : Solution W1.toProblem),
      let sol2 := transferSolution iso sol1
      sol2.path.actions = sol1.path.actions.map iso.mapAction ∧
      sol2.path.length = sol1.path.length ∧
      sol2.path.execCost = sol1.path.execCost ∧
      detExecCost W2.graph W2.current sol2.path.actions =
        detExecCost W1.graph W1.current sol1.path.actions ∧
      execActions W2.graph W2.current sol2.path.actions = some (iso.mapState sol1.target) ∧
      W2.desired (iso.mapState sol1.target) = true) ∧
    (∀ (k : Nat), 2 ≤ k →
      let transferred := transferSolution (chainTwinIso k) (chainCanonicalSolution k)
      let solver := transferredTwinSolver k
      solver.discoverySteps (twinChainWorld k) = 0 ∧
      isValidPlan (twinChainWorld k) (solver.solve (twinChainWorld k)) = true ∧
      transferred.path.length = k ∧
      detExecCost (twinChainWorld k).graph (twinChainWorld k).current transferred.path.actions = k ∧
      (∀ acts : List (TwinOperator k),
        isValidPlan (twinChainWorld k) acts = true →
        solver.discoverySteps (twinChainWorld k) < k ∧ k ≤ acts.length)) ∧
    (∀ (k : Nat), 2 ≤ k →
      let transferredActs :=
        (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).path.actions
      isValidPlan (brokenTwinChainWorld k) transferredActs = false ∧
      ¬ Nonempty (ConceptWorldIso (parametricChainWorld k) (brokenTwinChainWorld k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S1 A1 S2 A2 W1 W2 iso sol1
    dsimp only
    refine ⟨transferSolution_actions iso sol1,
            transferSolution_length iso sol1,
            transferSolution_execCost iso sol1,
            transferSolution_detExecCost iso sol1,
            execActions_of_actionPath W2.graph (u := W2.current) (transferSolution iso sol1).path,
            (transferSolution iso sol1).reachesDesired⟩
  · intro k hk
    dsimp only
    have hExec : execActions (twinChainWorld k).graph (twinChainWorld k).current
        (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).path.actions =
        some (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).target :=
      execActions_of_actionPath (twinChainWorld k).graph (u := (twinChainWorld k).current)
        (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).path
    have hGoal : (twinChainWorld k).desired
        (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).target = true :=
      (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).reachesDesired
    have hValid : isValidPlan (twinChainWorld k)
        ((transferredTwinSolver k).solve (twinChainWorld k)) = true := by
      unfold isValidPlan transferredTwinSolver
      dsimp only
      rw [hExec]
      exact hGoal
    have hLen : (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).path.length = k := by
      rw [transferSolution_length, chainCanonicalSolution_length]
    have hCostSrc : detExecCost (parametricChainWorld k).graph (parametricChainWorld k).current
        (chainCanonicalSolution k).path.actions = k :=
      Eq.trans
        (detExecCost_of_actionPath (parametricChainWorld k).graph
          (u := (parametricChainWorld k).current) (chainCanonicalSolution k).path)
        (chainCanonicalSolution_execCost k)
    have hCost : detExecCost (twinChainWorld k).graph (twinChainWorld k).current
        (transferSolution (chainTwinIso k) (chainCanonicalSolution k)).path.actions = k := by
      rw [transferSolution_detExecCost, hCostSrc]
    refine ⟨rfl, hValid, hLen, hCost, ?_⟩
    intro acts hActs
    exact ⟨by show 0 < k; omega, twinChainWorld_plan_length_ge k acts hActs⟩
  · intro k hk
    dsimp only
    refine ⟨brokenTwinChainWorld_never_valid k hk _, ?_⟩
    rintro ⟨isoBad⟩
    have hSolBad := transferSolution isoBad (chainCanonicalSolution k)
    have hExecBad : execActions (brokenTwinChainWorld k).graph (brokenTwinChainWorld k).current
        hSolBad.path.actions = some hSolBad.target :=
      execActions_of_actionPath (brokenTwinChainWorld k).graph
        (u := (brokenTwinChainWorld k).current) hSolBad.path
    have hValidBad : isValidPlan (brokenTwinChainWorld k) hSolBad.path.actions = true := by
      unfold isValidPlan
      rw [hExecBad]
      exact hSolBad.reachesDesired
    have hFalseBad := brokenTwinChainWorld_never_valid k hk hSolBad.path.actions
    rw [hFalseBad] at hValidBad
    cases hValidBad

end Link
