import Link.PureObservationSplitting

/-!
# Link.ResetFreeHomingProbe: Reset-Free Viable Homing Probes for Irreversible Worlds

This module extends `Link.PureObservationSplitting` from resettable counterfactual
probing to strictly irreversible, reset-free worlds where executing an active probe
permanently mutates the live world state and hazardous probes can enter non-viable traps.

In Link Theory's scale-invariant problem-solving ontology (`Link.IntelligenceFoundation`),
reset-free viable homing is itself a standard deterministic problem (`homingBeliefProblem`
as a `DetProblem (HomingBeliefState S O) A`):
- *Current state*: the ambiguous viable belief state over candidate hidden states
  `initList.map (fun s => (s, [sys.obs s]))`.
- *Admissible transitions*: viable world actions that keep every candidate state viable
  and refine each branch's live observation trace.
- *Desired state*: a resolved viable belief where every observable trace uniquely
  identifies a single live post-probe landing state (`|B| = 1` per trace).
- *Solution*: a finite viable homing sequence `h : List A`, which then chains seamlessly
  into solving the outer object-level `viableGoalProblem : DetProblem S A` from the
  identified live post-probe state without ever rewinding.

The single public headline theorem (`reset_free_viable_homing_identifies_live_state`)
establishes four tightly coupled constructive guarantees with zero classical choice:
1. *General Soundness & Belief-Problem Equivalence*: Every viable homing sequence keeps
   every prefix and landing state viable, any pure-observation decoder matching witness
   traces uniquely recovers the live post-probe state `runProbePath sys s h` without
   rewinding, and solving the standard `DetProblem` `homingBeliefProblem sys V initList`
   is logically equivalent to `IsViableHomingSequence sys V (· ∈ initList) h`.
2. *Irreversible Consumable Witness*: On the 6-state `consumableVialSystem`,
   `untestedAcid ≠ untestedBase` share coarse observation `clearLiquid`, dipping the
   indicator `[.dipIndicator]` is strictly irreversible (no action can return
   `testedAcid` or `testedBase` to any untested state), `[.dipIndicator]` is a viable
   homing sequence solving `homingBeliefProblem` (which has a genuine `HasGap`), and
   the post-homing closed-loop policy solves the outer `viableGoalProblem` for both
   hidden initial states to `neutralizedGoal` with 100% viability.
3. *Open-Loop Failure Separation*: No open-loop action sequence `acts : List VialAction`
   of any finite length can solve both `untestedAcid` and `untestedBase` to
   `neutralizedGoal`, proving live observation-conditioned homing is strictly necessary.
4. *Destructive-Probe Impossibility Boundary*: On the 4-state `destructiveBoxSystem`,
   `boxA ≠ boxB` share `sealedBox` and can be separated by `[.smash]` if viability is
   ignored, yet no finite action sequence `h` is a viable homing sequence and the
   belief-space problem `homingBeliefProblem` is provably unsolvable (`¬ Solvable`).

Scope:
- Operates over a known finite deterministic transition/observation/viability model
  `(sys, V)` and a known initial candidate belief set `initList` for offline
  belief-space planning prior to executing once live without reset.
- Formalizes prefix-viable paths (`IsViablePath`), reset-free viable preset homing
  sequences (`IsViableHomingSequence`), the belief-space `DetProblem` formulation
  (`homingBeliefProblem`) and its exact equivalence with `IsViableHomingSequence`,
  the object-level `viableGoalProblem`, pure-observation post-probe decoder soundness,
  a concrete irreversible consumable vial witness with open-loop separation, and a
  concrete destructive-probe impossibility boundary.

Does not prove:
- Non-resettable black-box model learning (discovering unknown transition, observation,
  or viability dynamics online without resets; offline homing synthesis here assumes
  `(sys, V)` and `initList` are known).
- Adaptive branching homing trees where intermediate probe actions depend on earlier
  observations within the homing phase (this theorem formalizes preset homing sequences
  followed by observation-conditioned closed-loop control).
- Polynomial-time complexity bounds for synthesizing minimum-length viable homing
  sequences across arbitrary finite-state machines.
- Stochastic or noisy observation channels (all transitions and observations are
  strictly discrete and deterministic).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Prefix-Viable Paths, Reset-Free Viable Homing, and Belief-Space `DetProblem`
-/

/-- Every state visited along executing `acts` from `s` (including `s`, every intermediate
    prefix landing state, and the final landing state) satisfies viability `V = true`. -/
def IsViablePath {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool) : S → List A → Prop
  | s, [] => V s = true
  | s, act :: rest => V s = true ∧ IsViablePath sys V (sys.step s act) rest

/-- A finite action sequence `h` is a reset-free viable homing sequence for initial belief
    set `initSet` under viability `V` when:
    1. Executing `h` from every `s ∈ initSet` visits only viable states, and
    2. Identical pure-observation traces `probeResponse sys s1 h = probeResponse sys s2 h`
       force identical live post-probe landing states `runProbePath sys s1 h = runProbePath sys s2 h`,
       enabling post-probe state identification without ever rewinding to `s`. -/
def IsViableHomingSequence {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool)
    (initSet : S → Prop) (h : List A) : Prop :=
  (∀ s : S, initSet s → IsViablePath sys V s h) ∧
  (∀ s1 s2 : S, initSet s1 → initSet s2 →
    probeResponse sys s1 h = probeResponse sys s2 h →
    runProbePath sys s1 h = runProbePath sys s2 h)

/-- Belief-space state for reset-free homing: pairs each candidate branch's current live
    landing state with the pure-observation trace emitted so far. -/
abbrev HomingBeliefState (S O : Type) := List (S × List O)

/-- One viable step of belief-space evolution under action `act`. -/
def stepBeliefEntries {S A O : Type} (sys : ObsSystem S A O)
    (belief : HomingBeliefState S O) (act : A) : HomingBeliefState S O :=
  belief.map (fun p =>
    let s' := sys.step p.1 act
    (s', p.2 ++ [sys.obs s']))

/-- Desired belief predicate: every candidate branch is viable and every observation trace
    uniquely determines a singleton live landing state (`|B| = 1` per trace). -/
def isResolvedViableBelief {S O : Type} [DecidableEq S] [DecidableEq O]
    (V : S → Bool) (belief : HomingBeliefState S O) : Bool :=
  belief.all (fun p => V p.1) &&
  belief.all (fun p1 => belief.all (fun p2 => !(p1.2 == p2.2) || (p1.1 == p2.1)))

/-- Standard Link Theory `DetProblem` on belief space for reset-free viable homing:
    current state is the initial ambiguous viable belief, admissible moves are viable
    actions refining traces, and desired state is a resolved singleton-per-trace belief. -/
def homingBeliefProblem {S A O : Type} [DecidableEq S] [DecidableEq O]
    (sys : ObsSystem S A O) (V : S → Bool) (initList : List S) :
    DetProblem (HomingBeliefState S O) A where
  graph := {
    next := fun belief act =>
      if belief.all (fun p => V p.1) then
        let nextBelief := stepBeliefEntries sys belief act
        if nextBelief.all (fun p => V p.1) then some nextBelief else none
      else
        none
    cost := fun _ _ => 1
  }
  current := initList.map (fun s => (s, [sys.obs s]))
  desired := isResolvedViableBelief V

/-- Standard Link Theory object-level `DetProblem` from an identified live post-probe
    state `start` to viable goal predicate `fun s => V s && isGoal s`, restricted
    strictly to viable transitions. -/
def viableGoalProblem {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool)
    (isGoal : S → Bool) (start : S) : DetProblem S A where
  graph := {
    next := fun s act =>
      if V s then
        let s' := sys.step s act
        if V s' then some s' else none
      else
        none
    cost := fun _ _ => 1
  }
  current := start
  desired := fun s => V s && isGoal s

private theorem viablePath_prefix_viable {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool) :
    ∀ (p q : List A) (s : S),
      IsViablePath sys V s (p ++ q) → V (runProbePath sys s p) = true
  | [], [], _, hV => hV
  | [], _ :: _, _, hV => hV.1
  | act :: rest, q, s, hV => viablePath_prefix_viable sys V rest q (sys.step s act) hV.2

private theorem viablePath_landing_viable {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool)
    (s : S) (h : List A) (hV : IsViablePath sys V s h) :
    V (runProbePath sys s h) = true := by
  have hApp : IsViablePath sys V s (h ++ []) := by
    simpa [List.append_nil] using hV
  exact viablePath_prefix_viable sys V h [] s hApp

private theorem viableHoming_soundness {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool)
    (initSet : S → Prop) (h : List A)
    (hHoming : IsViableHomingSequence sys V initSet h) :
    (∀ s : S, initSet s →
      V (runProbePath sys s h) = true ∧
      (∀ p q : List A, p ++ q = h → V (runProbePath sys s p) = true)) ∧
    (∀ (decode : List O → Option S),
      (∀ s : S, initSet s →
        ∃ w : S, initSet w ∧
          probeResponse sys w h = probeResponse sys s h ∧
          decode (probeResponse sys s h) = some (runProbePath sys w h)) →
      ∀ s : S, initSet s →
        decode (probeResponse sys s h) = some (runProbePath sys s h)) := by
  rcases hHoming with ⟨hViableAll, hUniqueLanding⟩
  refine ⟨?_, ?_⟩
  · intro s hInit
    have hPath := hViableAll s hInit
    refine ⟨viablePath_landing_viable sys V s h hPath, ?_⟩
    intro p q hSplit
    rw [← hSplit] at hPath
    exact viablePath_prefix_viable sys V p q s hPath
  · intro decode hTable s hInit
    rcases hTable s hInit with ⟨w, hInitW, hRespEq, hDecEq⟩
    have hLandingEq := hUniqueLanding w s hInitW hInit hRespEq
    rw [hDecEq, hLandingEq]

private theorem probeResponse_head_tail {S A O : Type} (sys : ObsSystem S A O)
    (s : S) (h : List A) :
    [sys.obs s] ++ (probeResponse sys s h).tail = probeResponse sys s h := by
  cases h with
  | nil => rfl
  | cons act rest => rfl

private theorem list_map_pair_eta {α β : Type} :
    ∀ (L : List (α × β)), L.map (fun p => (p.1, p.2)) = L
  | [] => rfl
  | (a, b) :: tl => congrArg ((a, b) :: ·) (list_map_pair_eta tl)

private theorem execActions_homingBelief_general {S A O : Type} [DecidableEq S] [DecidableEq O]
    (sys : ObsSystem S A O) (V : S → Bool) (initList : List S) :
    ∀ (h : List A) (belief : HomingBeliefState S O),
      (∀ p ∈ belief, V p.1 = true) →
      (execActions (homingBeliefProblem sys V initList).graph belief h =
        some (belief.map (fun p => (runProbePath sys p.1 h, p.2 ++ (probeResponse sys p.1 h).tail))) ↔
       ∀ p ∈ belief, IsViablePath sys V p.1 h)
  | [], belief, hAllV => by
    constructor
    · intro _ p hMem
      exact hAllV p hMem
    · intro _
      simp only [execActions, runProbePath, probeResponse, List.tail_cons, List.append_nil]
      exact congrArg some (list_map_pair_eta belief).symm
  | act :: rest, belief, hAllV => by
    have hAllBool : belief.all (fun p => V p.1) = true :=
      List.all_eq_true.2 hAllV
    let nextBelief := stepBeliefEntries sys belief act
    have hMapStep :
        nextBelief.map (fun p => (runProbePath sys p.1 rest, p.2 ++ (probeResponse sys p.1 rest).tail)) =
        belief.map (fun p => (runProbePath sys p.1 (act :: rest), p.2 ++ (probeResponse sys p.1 (act :: rest)).tail)) := by
      simp only [nextBelief, stepBeliefEntries, List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, runProbePath, probeResponse, List.tail_cons, List.append_assoc]
      rw [probeResponse_head_tail sys (sys.step p.1 act) rest]
    constructor
    · intro hExec p hMem
      cases hNextBool : nextBelief.all (fun q => V q.1) with
      | false =>
        have hNone : (homingBeliefProblem sys V initList).graph.next belief act = none := by
          change (if belief.all (fun q => V q.1) then
            if nextBelief.all (fun q => V q.1) then some nextBelief else none else none) = none
          rw [hAllBool, hNextBool]
          rfl
        simp only [execActions, hNone] at hExec
        cases hExec
      | true =>
        have hSome : (homingBeliefProblem sys V initList).graph.next belief act = some nextBelief := by
          change (if belief.all (fun q => V q.1) then
            if nextBelief.all (fun q => V q.1) then some nextBelief else none else none) = some nextBelief
          rw [hAllBool, hNextBool]
          rfl
        simp only [execActions, hSome] at hExec
        have hNextAllV : ∀ q ∈ nextBelief, V q.1 = true := List.all_eq_true.1 hNextBool
        have hExecNext :
            execActions (homingBeliefProblem sys V initList).graph nextBelief rest =
            some (nextBelief.map (fun q => (runProbePath sys q.1 rest, q.2 ++ (probeResponse sys q.1 rest).tail))) := by
          rw [hMapStep]
          exact hExec
        have hRestViable :=
          (execActions_homingBelief_general sys V initList rest nextBelief hNextAllV).1 hExecNext
        have hStepMem : (sys.step p.1 act, p.2 ++ [sys.obs (sys.step p.1 act)]) ∈ nextBelief :=
          List.mem_map.2 ⟨p, hMem, rfl⟩
        exact ⟨hAllV p hMem, hRestViable _ hStepMem⟩
    · intro hViableAll
      have hNextAllV : ∀ q ∈ nextBelief, V q.1 = true := by
        intro q hQ
        rcases List.mem_map.1 hQ with ⟨p, hP, rfl⟩
        have hRest := (hViableAll p hP).2
        cases rest with
        | nil => exact hRest
        | cons _ _ => exact hRest.1
      have hNextBool : nextBelief.all (fun q => V q.1) = true :=
        List.all_eq_true.2 hNextAllV
      have hRestViable : ∀ q ∈ nextBelief, IsViablePath sys V q.1 rest := by
        intro q hQ
        rcases List.mem_map.1 hQ with ⟨p, hP, rfl⟩
        exact (hViableAll p hP).2
      have hExecRest :=
        (execActions_homingBelief_general sys V initList rest nextBelief hNextAllV).2 hRestViable
      have hSome : (homingBeliefProblem sys V initList).graph.next belief act = some nextBelief := by
        change (if belief.all (fun q => V q.1) then
          if nextBelief.all (fun q => V q.1) then some nextBelief else none else none) = some nextBelief
        rw [hAllBool, hNextBool]
        rfl
      simp only [execActions, hSome]
      rw [hExecRest, hMapStep]

private theorem execActions_homingBelief_eq_some_implies_all_viable {S A O : Type}
    [DecidableEq S] [DecidableEq O]
    (sys : ObsSystem S A O) (V : S → Bool) (initList : List S)
    (h : List A) (belief finalBelief : HomingBeliefState S O)
    (hExec : execActions (homingBeliefProblem sys V initList).graph belief h = some finalBelief)
    (hFinalV : finalBelief.all (fun p => V p.1) = true) :
    ∀ p ∈ belief, V p.1 = true := by
  cases h with
  | nil =>
    simp only [execActions] at hExec
    injection hExec with hEq
    subst hEq
    exact List.all_eq_true.1 hFinalV
  | cons act rest =>
    simp only [execActions, homingBeliefProblem] at hExec
    cases hB : belief.all (fun p => V p.1) with
    | true => exact List.all_eq_true.1 hB
    | false =>
      simp only [hB] at hExec
      cases hExec

private theorem homingBeliefProblem_iff_viableHoming {S A O : Type} [DecidableEq S] [DecidableEq O]
    (sys : ObsSystem S A O) (V : S → Bool) (initList : List S) (h : List A) :
    (∃ finalBelief : HomingBeliefState S O,
      execActions (homingBeliefProblem sys V initList).graph
        (homingBeliefProblem sys V initList).current h = some finalBelief ∧
      (homingBeliefProblem sys V initList).desired finalBelief = true) ↔
    IsViableHomingSequence sys V (fun s => s ∈ initList) h := by
  let P := homingBeliefProblem sys V initList
  have hInitMap :
      P.current.map (fun p => (runProbePath sys p.1 h, p.2 ++ (probeResponse sys p.1 h).tail)) =
      initList.map (fun s => (runProbePath sys s h, probeResponse sys s h)) := by
    simp only [P, homingBeliefProblem, List.map_map]
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, probeResponse_head_tail]
  constructor
  · rintro ⟨finalBelief, hExec, hDesired⟩
    have hDesSplit :
        finalBelief.all (fun p => V p.1) = true ∧
        finalBelief.all (fun p1 => finalBelief.all (fun p2 => !(p1.2 == p2.2) || (p1.1 == p2.1))) = true := by
      simpa [P, homingBeliefProblem, isResolvedViableBelief, Bool.and_eq_true] using hDesired
    have hInitAllV : ∀ p ∈ P.current, V p.1 = true :=
      execActions_homingBelief_eq_some_implies_all_viable sys V initList h P.current finalBelief hExec hDesSplit.1
    have hExecKnown :=
      (execActions_homingBelief_general sys V initList h P.current hInitAllV)
    have hFinalEq : finalBelief = initList.map (fun s => (runProbePath sys s h, probeResponse sys s h)) := by
      -- First prove all paths viable via induction on `execActions`
      have hViableInit : ∀ p ∈ P.current, IsViablePath sys V p.1 h := by
        -- Run `execActions` forward along `P.current`: since `execActions` returned `some finalBelief`,
        -- it must equal the mapped list whenever it succeeds from a viable belief.
        have hDet :
            ∀ (acts : List A) (b fin : HomingBeliefState S O),
              (∀ q ∈ b, V q.1 = true) →
              execActions (homingBeliefProblem sys V initList).graph b acts = some fin →
              fin = b.map (fun q => (runProbePath sys q.1 acts, q.2 ++ (probeResponse sys q.1 acts).tail)) := by
          intro acts
          induction acts with
          | nil =>
            intro b fin _ hE
            simp only [execActions] at hE
            injection hE with hEq
            subst hEq
            simp only [runProbePath, probeResponse, List.tail_cons, List.append_nil]
            exact (list_map_pair_eta b).symm
          | cons a rs ih =>
            intro b fin hBV hE
            have hBBool : b.all (fun q => V q.1) = true := List.all_eq_true.2 hBV
            let nb := stepBeliefEntries sys b a
            cases hNB : nb.all (fun q => V q.1) with
            | false =>
              have hNone : (homingBeliefProblem sys V initList).graph.next b a = none := by
                change (if b.all (fun q => V q.1) then
                  if nb.all (fun q => V q.1) then some nb else none else none) = none
                rw [hBBool, hNB]
                rfl
              simp only [execActions, hNone] at hE
              cases hE
            | true =>
              have hSome : (homingBeliefProblem sys V initList).graph.next b a = some nb := by
                change (if b.all (fun q => V q.1) then
                  if nb.all (fun q => V q.1) then some nb else none else none) = some nb
                rw [hBBool, hNB]
                rfl
              simp only [execActions, hSome] at hE
              have hFinEq := ih nb fin (List.all_eq_true.1 hNB) hE
              rw [hFinEq]
              simp only [nb, stepBeliefEntries, List.map_map]
              apply List.map_congr_left
              intro q _
              simp only [Function.comp_apply, runProbePath, probeResponse, List.tail_cons, List.append_assoc]
              rw [probeResponse_head_tail sys (sys.step q.1 a) rs]
        have hFinEqRaw := hDet h P.current finalBelief hInitAllV hExec
        rw [hFinEqRaw] at hExec
        exact hExecKnown.1 hExec
      have hExecMapped := hExecKnown.2 hViableInit
      rw [hExecMapped] at hExec
      injection hExec with hEq
      rw [← hEq, hInitMap]
    have hViableInit : ∀ p ∈ P.current, IsViablePath sys V p.1 h := by
      rw [hFinalEq, ← hInitMap] at hExec
      exact hExecKnown.1 hExec
    refine ⟨?_, ?_⟩
    · intro s hMem
      exact hViableInit (s, [sys.obs s]) (List.mem_map.2 ⟨s, hMem, rfl⟩)
    · intro s1 s2 h1 h2 hRespEq
      rw [hFinalEq] at hDesSplit
      have hAll1 := List.all_eq_true.1 hDesSplit.2
      have hMem1 : (runProbePath sys s1 h, probeResponse sys s1 h) ∈
          initList.map (fun s => (runProbePath sys s h, probeResponse sys s h)) :=
        List.mem_map.2 ⟨s1, h1, rfl⟩
      have hMem2 : (runProbePath sys s2 h, probeResponse sys s2 h) ∈
          initList.map (fun s => (runProbePath sys s h, probeResponse sys s h)) :=
        List.mem_map.2 ⟨s2, h2, rfl⟩
      have hAll2 := List.all_eq_true.1 (hAll1 _ hMem1) _ hMem2
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hAll2
      rcases hAll2 with hNe | hEq
      · exact absurd hRespEq hNe
      · exact hEq
  · intro hHoming
    rcases hHoming with ⟨hViableAll, hUniqueLanding⟩
    have hInitAllV : ∀ p ∈ P.current, V p.1 = true := by
      intro p hMem
      rcases List.mem_map.1 hMem with ⟨s, hS, rfl⟩
      have hPath := hViableAll s hS
      cases h with
      | nil => exact hPath
      | cons _ _ => exact hPath.1
    have hViableEntries : ∀ p ∈ P.current, IsViablePath sys V p.1 h := by
      intro p hMem
      rcases List.mem_map.1 hMem with ⟨s, hS, rfl⟩
      exact hViableAll s hS
    have hExec := (execActions_homingBelief_general sys V initList h P.current hInitAllV).2 hViableEntries
    rw [hInitMap] at hExec
    refine ⟨initList.map (fun s => (runProbePath sys s h, probeResponse sys s h)), hExec, ?_⟩
    simp only [homingBeliefProblem, isResolvedViableBelief, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 ?_, List.all_eq_true.2 ?_⟩
    · intro p hMem
      rcases List.mem_map.1 hMem with ⟨s, hS, rfl⟩
      exact viablePath_landing_viable sys V s h (hViableAll s hS)
    · intro p1 hMem1
      apply List.all_eq_true.2
      intro p2 hMem2
      rcases List.mem_map.1 hMem1 with ⟨s1, hS1, rfl⟩
      rcases List.mem_map.1 hMem2 with ⟨s2, hS2, rfl⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
      match decEq (probeResponse sys s1 h) (probeResponse sys s2 h) with
      | isTrue hEq => exact Or.inr (hUniqueLanding s1 s2 hS1 hS2 hEq)
      | isFalse hNe => exact Or.inl hNe

private theorem actionPath_to_execActions {S A : Type} (G : DetGraph S A) :
    ∀ {u v : S} (p : ActionPath G.toActionGraph u v),
      execActions G u p.actions = some v
  | _, _, .nil _ => rfl
  | _, _, .cons act hStep rest => by
    have hNext : G.next _ act = some _ := hStep
    simp only [ActionPath.actions, execActions, hNext]
    exact actionPath_to_execActions G rest

/-!
## 2. Concrete Irreversible Consumable World (`consumableVialSystem`)
-/

/-- Concrete 6-state irreversible consumable vial state space. -/
inductive VialState where
  | untestedAcid : VialState
  | untestedBase : VialState
  | testedAcid : VialState
  | testedBase : VialState
  | neutralizedGoal : VialState
  | ruinedTrap : VialState
  deriving DecidableEq

/-- Actions available in the consumable vial world. -/
inductive VialAction where
  | dipIndicator : VialAction
  | addBase : VialAction
  | addAcid : VialAction
  deriving DecidableEq

/-- Coarse observations in the consumable vial world (`untestedAcid` and `untestedBase`
    share `clearLiquid`; dipping the indicator permanently reveals `litmusRed` or `litmusBlue`). -/
inductive VialObservation where
  | clearLiquid : VialObservation
  | litmusRed : VialObservation
  | litmusBlue : VialObservation
  | neutralClear : VialObservation
  | ruinedSludge : VialObservation
  deriving DecidableEq

/-- Concrete 6-state deterministic irreversible vial system. -/
def consumableVialSystem : ObsSystem VialState VialAction VialObservation where
  step := fun s act =>
    match s, act with
    | .untestedAcid, .dipIndicator => .testedAcid
    | .untestedBase, .dipIndicator => .testedBase
    | .untestedAcid, .addBase => .neutralizedGoal
    | .untestedAcid, .addAcid => .ruinedTrap
    | .untestedBase, .addAcid => .neutralizedGoal
    | .untestedBase, .addBase => .ruinedTrap
    | .testedAcid, .dipIndicator => .testedAcid
    | .testedAcid, .addBase => .neutralizedGoal
    | .testedAcid, .addAcid => .ruinedTrap
    | .testedBase, .dipIndicator => .testedBase
    | .testedBase, .addAcid => .neutralizedGoal
    | .testedBase, .addBase => .ruinedTrap
    | .neutralizedGoal, _ => .neutralizedGoal
    | .ruinedTrap, _ => .ruinedTrap
  obs := fun s =>
    match s with
    | .untestedAcid => .clearLiquid
    | .untestedBase => .clearLiquid
    | .testedAcid => .litmusRed
    | .testedBase => .litmusBlue
    | .neutralizedGoal => .neutralClear
    | .ruinedTrap => .ruinedSludge

/-- Viability predicate for the consumable vial world: every state except `ruinedTrap` is viable. -/
def vialViable : VialState → Bool
  | .ruinedTrap => false
  | _ => true

/-- Goal predicate for the consumable vial world. -/
def vialIsGoal : VialState → Bool
  | .neutralizedGoal => true
  | _ => false

/-- Finite list of hidden initial candidate vials. -/
def vialInitList : List VialState :=
  [.untestedAcid, .untestedBase]

/-- Hidden initial belief set containing the two coarse-aliased untested vials. -/
def vialInit (s : VialState) : Prop :=
  s = .untestedAcid ∨ s = .untestedBase

/-- Standard belief-space `DetProblem` for homing the consumable vial world. -/
def vialHomingProblem : DetProblem (HomingBeliefState VialState VialObservation) VialAction :=
  homingBeliefProblem consumableVialSystem vialViable vialInitList

/-- Length-1 reset-free viable homing probe for the consumable vial world. -/
def vialHomingSequence : List VialAction :=
  [.dipIndicator]

/-- Pure observation-conditioned post-homing action policy reading only `List VialObservation`. -/
def vialPostHomingAction : List VialObservation → VialAction
  | [.clearLiquid, .litmusRed] => .addBase
  | [.clearLiquid, .litmusBlue] => .addAcid
  | _ => .dipIndicator

private theorem vial_ruinedTrap_absorbing :
    ∀ (acts : List VialAction),
      runProbePath consumableVialSystem .ruinedTrap acts = .ruinedTrap
  | [] => rfl
  | act :: rest => by
    cases act <;> exact vial_ruinedTrap_absorbing rest

private theorem vial_open_loop_cannot_solve_pair :
    ∀ (acts : List VialAction) (s1 s2 : VialState),
      ((s1 = .untestedAcid ∧ s2 = .untestedBase) ∨ (s1 = .testedAcid ∧ s2 = .testedBase)) →
      ¬ (runProbePath consumableVialSystem s1 acts = .neutralizedGoal ∧
         runProbePath consumableVialSystem s2 acts = .neutralizedGoal)
  | [], s1, s2, hPair => by
    intro hBoth
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hBoth.1
    · cases hBoth.1
  | act :: rest, s1, s2, hPair => by
    intro hBoth
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases act with
      | dipIndicator =>
        exact vial_open_loop_cannot_solve_pair rest .testedAcid .testedBase (Or.inr ⟨rfl, rfl⟩) hBoth
      | addBase =>
        have hTrap : runProbePath consumableVialSystem .ruinedTrap rest = .neutralizedGoal := hBoth.2
        rw [vial_ruinedTrap_absorbing rest] at hTrap
        cases hTrap
      | addAcid =>
        have hTrap : runProbePath consumableVialSystem .ruinedTrap rest = .neutralizedGoal := hBoth.1
        rw [vial_ruinedTrap_absorbing rest] at hTrap
        cases hTrap
    · cases act with
      | dipIndicator =>
        exact vial_open_loop_cannot_solve_pair rest .testedAcid .testedBase (Or.inr ⟨rfl, rfl⟩) hBoth
      | addBase =>
        have hTrap : runProbePath consumableVialSystem .ruinedTrap rest = .neutralizedGoal := hBoth.2
        rw [vial_ruinedTrap_absorbing rest] at hTrap
        cases hTrap
      | addAcid =>
        have hTrap : runProbePath consumableVialSystem .ruinedTrap rest = .neutralizedGoal := hBoth.1
        rw [vial_ruinedTrap_absorbing rest] at hTrap
        cases hTrap

private theorem vial_homing_valid :
    IsViableHomingSequence consumableVialSystem vialViable vialInit vialHomingSequence := by
  refine ⟨?_, ?_⟩
  · intro s hInit
    rcases hInit with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · intro s1 s2 h1 h2 hResp
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · cases hResp
    · cases hResp
    · rfl

private theorem vial_closed_loop_solves_init :
    ∀ s : VialState, vialInit s →
      let postAct := vialPostHomingAction (probeResponse consumableVialSystem s vialHomingSequence)
      let livePostState := runProbePath consumableVialSystem s vialHomingSequence
      let closedLoopPlan := vialHomingSequence ++ [postAct]
      IsViablePath consumableVialSystem vialViable s closedLoopPlan ∧
      runProbePath consumableVialSystem s closedLoopPlan = .neutralizedGoal ∧
      execActions (viableGoalProblem consumableVialSystem vialViable vialIsGoal livePostState).graph
        livePostState [postAct] = some .neutralizedGoal := by
  intro s hInit
  rcases hInit with rfl | rfl
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-!
## 3. Destructive-Probe Impossibility Boundary (`destructiveBoxSystem`)
-/

/-- Concrete 4-state destructive-probe state space where every distinguishing action
    destroys viability. -/
inductive DestructiveState where
  | boxA : DestructiveState
  | boxB : DestructiveState
  | smashedA : DestructiveState
  | smashedB : DestructiveState
  deriving DecidableEq

/-- Actions available in the destructive-probe impossibility world. -/
inductive DestructiveAction where
  | wait : DestructiveAction
  | smash : DestructiveAction
  deriving DecidableEq

/-- Observations in the destructive-probe world. -/
inductive DestructiveObservation where
  | sealedBox : DestructiveObservation
  | debrisA : DestructiveObservation
  | debrisB : DestructiveObservation
  deriving DecidableEq

/-- Concrete 4-state deterministic destructive-probe system. -/
def destructiveBoxSystem : ObsSystem DestructiveState DestructiveAction DestructiveObservation where
  step := fun s act =>
    match s, act with
    | .boxA, .wait => .boxA
    | .boxB, .wait => .boxB
    | .boxA, .smash => .smashedA
    | .boxB, .smash => .smashedB
    | .smashedA, _ => .smashedA
    | .smashedB, _ => .smashedB
  obs := fun s =>
    match s with
    | .boxA => .sealedBox
    | .boxB => .sealedBox
    | .smashedA => .debrisA
    | .smashedB => .debrisB

/-- Viability predicate for the destructive-probe world: smashed boxes are non-viable. -/
def destructiveViable : DestructiveState → Bool
  | .boxA => true
  | .boxB => true
  | .smashedA => false
  | .smashedB => false

/-- Finite list of hidden initial sealed boxes. -/
def destructiveInitList : List DestructiveState :=
  [.boxA, .boxB]

/-- Hidden initial belief set containing the two sealed boxes `boxA` and `boxB`. -/
def destructiveInit (s : DestructiveState) : Prop :=
  s = .boxA ∨ s = .boxB

/-- Standard belief-space `DetProblem` for homing the destructive-probe world. -/
def destructiveHomingProblem :
    DetProblem (HomingBeliefState DestructiveState DestructiveObservation) DestructiveAction :=
  homingBeliefProblem destructiveBoxSystem destructiveViable destructiveInitList

private theorem destructive_viablePath_invariant :
    ∀ (h : List DestructiveAction),
      IsViablePath destructiveBoxSystem destructiveViable .boxA h →
      runProbePath destructiveBoxSystem .boxA h = .boxA ∧
      runProbePath destructiveBoxSystem .boxB h = .boxB ∧
      probeResponse destructiveBoxSystem .boxA h = probeResponse destructiveBoxSystem .boxB h
  | [], _ => ⟨rfl, rfl, rfl⟩
  | act :: rest, hViable => by
    cases act with
    | wait =>
      have ih := destructive_viablePath_invariant rest hViable.2
      refine ⟨ih.1, ih.2.1, ?_⟩
      exact congrArg (DestructiveObservation.sealedBox :: ·) ih.2.2
    | smash =>
      have hSmashedViable : IsViablePath destructiveBoxSystem destructiveViable .smashedA rest :=
        hViable.2
      cases rest with
      | nil => cases hSmashedViable
      | cons _ _ => cases hSmashedViable.1

private theorem destructive_no_viable_homing :
    ∀ h : List DestructiveAction,
      ¬ IsViableHomingSequence destructiveBoxSystem destructiveViable destructiveInit h := by
  intro h hHoming
  rcases hHoming with ⟨hViableAll, hUniqueLanding⟩
  have hInv := destructive_viablePath_invariant h (hViableAll .boxA (Or.inl rfl))
  have hLandingEq :=
    hUniqueLanding .boxA .boxB (Or.inl rfl) (Or.inr rfl) hInv.2.2
  rw [hInv.1, hInv.2.1] at hLandingEq
  cases hLandingEq

private theorem destructive_homingProblem_unsolvable :
    ¬ Solvable destructiveHomingProblem.toProblem := by
  rintro ⟨sol⟩
  have hExec := actionPath_to_execActions destructiveHomingProblem.graph sol.path
  have hHomingList :
      IsViableHomingSequence destructiveBoxSystem destructiveViable
        (fun s => s ∈ destructiveInitList) sol.path.actions :=
    (homingBeliefProblem_iff_viableHoming destructiveBoxSystem destructiveViable
      destructiveInitList sol.path.actions).1 ⟨sol.target, hExec, sol.reachesDesired⟩
  have hHomingInit :
      IsViableHomingSequence destructiveBoxSystem destructiveViable
        destructiveInit sol.path.actions := by
    refine ⟨?_, ?_⟩
    · intro s hInit
      apply hHomingList.1 s
      rcases hInit with rfl | rfl <;> simp [destructiveInitList]
    · intro s1 s2 h1 h2 hResp
      apply hHomingList.2 s1 s2
      · rcases h1 with rfl | rfl <;> simp [destructiveInitList]
      · rcases h2 with rfl | rfl <;> simp [destructiveInitList]
      · exact hResp
  exact destructive_no_viable_homing sol.path.actions hHomingInit

/-!
## 4. Headline Theorem: Reset-Free Viable Homing Identifies Live State
-/

/-- **Theorem (`reset_free_viable_homing_identifies_live_state`)**:
    1. *General Soundness & Scale-Invariant Belief-Problem Equivalence*:
       For any `IsViableHomingSequence sys V initSet h`, every `s ∈ initSet` remains viable
       at every prefix and landing state, and any pure-observation decoder matching witness
       traces uniquely recovers `runProbePath sys s h` without rewinding. Moreover, over any
       finite candidate list `initList`, solving the standard belief-space `DetProblem`
       `homingBeliefProblem sys V initList` with action list `h` is logically equivalent to
       `IsViableHomingSequence sys V (fun s => s ∈ initList) h`.
    2. *Irreversible Consumable Witness*: On `consumableVialSystem`, `untestedAcid` and
       `untestedBase` are distinct, share coarse observation `clearLiquid`, dipping the
       indicator is strictly irreversible, `vialHomingProblem` has a non-trivial `HasGap`
       and is solved constructively by `[.dipIndicator]`, `[.dipIndicator]` is a viable
       homing sequence, and the observation-conditioned closed-loop policy solves the outer
       object-level `viableGoalProblem` for both hidden initial states to `neutralizedGoal`
       with 100% viability.
    3. *Open-Loop Failure Separation*: No finite open-loop action sequence solves both
       `untestedAcid` and `untestedBase` to `neutralizedGoal`.
    4. *Destructive-Probe Impossibility Boundary*: On `destructiveBoxSystem`, `boxA` and
       `boxB` are distinct, share `sealedBox`, and can be distinguished by `[.smash]` if
       viability is ignored, yet no finite action sequence is a viable homing sequence and
       `destructiveHomingProblem` is provably unsolvable (`¬ Solvable`). -/
theorem reset_free_viable_homing_identifies_live_state :
    ((∀ {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool)
        (initSet : S → Prop) (h : List A),
       IsViableHomingSequence sys V initSet h →
       (∀ s : S, initSet s →
         V (runProbePath sys s h) = true ∧
         (∀ p q : List A, p ++ q = h → V (runProbePath sys s p) = true)) ∧
       (∀ (decode : List O → Option S),
         (∀ s : S, initSet s →
           ∃ w : S, initSet w ∧
             probeResponse sys w h = probeResponse sys s h ∧
             decode (probeResponse sys s h) = some (runProbePath sys w h)) →
         ∀ s : S, initSet s →
           decode (probeResponse sys s h) = some (runProbePath sys s h))) ∧
     (∀ {S A O : Type} [DecidableEq S] [DecidableEq O]
        (sys : ObsSystem S A O) (V : S → Bool) (initList : List S) (h : List A),
       (∃ finalBelief : HomingBeliefState S O,
         execActions (homingBeliefProblem sys V initList).graph
           (homingBeliefProblem sys V initList).current h = some finalBelief ∧
         (homingBeliefProblem sys V initList).desired finalBelief = true) ↔
       IsViableHomingSequence sys V (fun s => s ∈ initList) h)) ∧
    (VialState.untestedAcid ≠ VialState.untestedBase ∧
     consumableVialSystem.obs .untestedAcid = .clearLiquid ∧
     consumableVialSystem.obs .untestedBase = .clearLiquid ∧
     (∀ a : VialAction,
       consumableVialSystem.step .testedAcid a ≠ .untestedAcid ∧
       consumableVialSystem.step .testedAcid a ≠ .untestedBase ∧
       consumableVialSystem.step .testedBase a ≠ .untestedAcid ∧
       consumableVialSystem.step .testedBase a ≠ .untestedBase) ∧
     HasGap vialHomingProblem.toProblem ∧
     Solvable vialHomingProblem.toProblem ∧
     IsViableHomingSequence consumableVialSystem vialViable vialInit vialHomingSequence ∧
     (∀ s : VialState, vialInit s →
       let postAct := vialPostHomingAction (probeResponse consumableVialSystem s vialHomingSequence)
       let livePostState := runProbePath consumableVialSystem s vialHomingSequence
       let closedLoopPlan := vialHomingSequence ++ [postAct]
       IsViablePath consumableVialSystem vialViable s closedLoopPlan ∧
       runProbePath consumableVialSystem s closedLoopPlan = .neutralizedGoal ∧
       execActions (viableGoalProblem consumableVialSystem vialViable vialIsGoal livePostState).graph
         livePostState [postAct] = some .neutralizedGoal)) ∧
    (∀ acts : List VialAction,
      ¬ (runProbePath consumableVialSystem .untestedAcid acts = .neutralizedGoal ∧
         runProbePath consumableVialSystem .untestedBase acts = .neutralizedGoal)) ∧
    (DestructiveState.boxA ≠ DestructiveState.boxB ∧
     destructiveBoxSystem.obs .boxA = .sealedBox ∧
     destructiveBoxSystem.obs .boxB = .sealedBox ∧
     probeResponse destructiveBoxSystem .boxA [.smash] ≠
       probeResponse destructiveBoxSystem .boxB [.smash] ∧
     (∀ h : List DestructiveAction,
       ¬ IsViableHomingSequence destructiveBoxSystem destructiveViable destructiveInit h) ∧
     ¬ Solvable destructiveHomingProblem.toProblem) := by
  have hVialSolvable : Solvable vialHomingProblem.toProblem :=
    ⟨detSolution vialHomingProblem vialHomingSequence
      [(.testedAcid, [.clearLiquid, .litmusRed]), (.testedBase, [.clearLiquid, .litmusBlue])]
      rfl rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro S A O sys V initSet h hHoming
    exact viableHoming_soundness sys V initSet h hHoming
  · intro S A O _ _ sys V initList h
    exact homingBeliefProblem_iff_viableHoming sys V initList h
  · refine ⟨by decide, rfl, rfl, ?_, rfl, hVialSolvable, vial_homing_valid, vial_closed_loop_solves_init⟩
    intro a
    cases a <;> exact ⟨by decide, by decide, by decide, by decide⟩
  · intro acts
    exact vial_open_loop_cannot_solve_pair acts .untestedAcid .untestedBase (Or.inl ⟨rfl, rfl⟩)
  · exact ⟨by decide, rfl, rfl, by decide, destructive_no_viable_homing, destructive_homingProblem_unsolvable⟩

end Link
