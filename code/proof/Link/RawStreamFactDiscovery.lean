import Link.AutonomousSubgoalDiscovery

/-!
# Link.RawStreamFactDiscovery: Autonomous Feature Projection & Exact Sound Quotient

This module removes the hand-supplied factored-slot assumption on raw unfactored
integer sensor streams `RawVec m := Fin m → Nat`, casting raw-fact discovery itself as
a scale-invariant meta-level `Link.DetProblem` (`featureMaskProblem`) over channel masks
`Fin m → Bool` whose solutions lift object-level problems via `Link.SpaceCompression`:

1. **Theorem (`relevant_feature_projection_is_exact_sound_quotient`)**:
   - *Scale-Invariant Meta-to-Object Quotient Compression (`SpaceCompression` Bridge)*:
     Models channel-mask discovery as a standard `DetProblem (Fin m → Bool) (Fin m)`
     (`featureMaskProblem`: current state = empty mask `fun _ => false`, moves = adding
     an inactive channel `j : Fin m` at cost `1`, goal = contradiction-free sufficient
     mask). Whenever a channel mask `mask` (in particular, the terminal mask of any
     meta-level `Solution (featureMaskProblem m desiredMask).toProblem`) satisfies
     `SufficientFeatureMask W mask` on any deterministic raw-stream problem
     `W : DetProblem (RawVec m) A`, the zero-masking projection `projectMask mask` induces
     a constructive `Link.SpaceCompression` quotient `projectedProblem W mask`. Every
     abstract `Solution` on the projected problem lifts via `liftAbstractSolution` into a
     concrete `Solution` on `W` preserving exact action sequence, path length,
     `ActionPath.execCost`, `detExecCost`, and verified `execActions` endpoint.
   - *Sensitivity Necessity (Exact Minimal Lower Bound)*: For every channel `j : Fin m`,
     whenever `HasSensitivityWitness W j` holds (via direct goal, cost, or availability
     disagreement across a single-channel contrast, or inductively via a single-channel
     transition contrast whose successors disagree on an already-sensitive channel),
     EVERY `SufficientFeatureMask W mask` MUST satisfy `mask j = true`. Moreover, any
     channel flagged by the pure computable extractor `discoverMaskFromPairs` on valid
     goal-contrast pairs necessarily satisfies `HasSensitivityWitness W j`.
   - *Exponential Distractor Collapse & Meta-Problem Solution*: On the concrete
     `(r + d)`-channel `distractorUnlockWorld r d` (`r` sequential unlock channels plus
     `d ≥ 1` cycling noise distractor channels), the `r`-step channel-addition sequence
     solves `featureMaskProblem` from `fun _ => false` to `relevantPrefixMask r d` in
     exact `r` steps (`detExecCost = r`), `relevantPrefixMask r d` is sufficient and
     minimal on all `r` relevant channels, the entire `2 ^ (r + d)` Boolean raw state
     table collapses into a projected image of cardinality `2 ^ r`, and
     `2 ^ r < 2 ^ (r + d)`.
   - *Negative-Control Parity/XOR Interaction & Shortest Meta-Solution*: On the
     3-channel world `xorParityWorld` (`b0`, `b1`, irrelevant cycling distractor `b2`)
     with goal `b0 % 2 ≠ b1 % 2`, all four single-bit marginals over the 4 `(b0, b1)`
     assignments are exact 50/50 balanced (`1` goal state out of `2` for each bit value),
     `featureMaskProblem 3 xorMaskGoal` has a genuine gap (`HasGap`) with zero 1-step
     solutions, the 2-step meta-action path `[0, 1]` solves `featureMaskProblem 3 xorMaskGoal`
     reaching `discoverMaskFromPairs 3 xorContrastPairs` (`[true, true, false]`), that
     mask satisfies `SufficientFeatureMask xorParityWorld`, and dropping either `b0` or
     `b1` strictly refutes `SufficientFeatureMask`.

All proofs are 100% constructive and kernel-checked with zero classical choice and zero
custom postulates.

Scope:
- Proves scale-invariant meta-level `DetProblem` representation (`featureMaskProblem`)
  and exact constructive object-level quotient lifting (`SpaceCompression` +
  `liftAbstractSolution`) for any `DetProblem (RawVec m) A` possessing a
  `SufficientFeatureMask`.
- Proves necessity of every channel carrying an inductive single-channel sensitivity
  witness (`HasSensitivityWitness`), bridging `discoverMaskFromPairs` on goal-contrast
  pairs directly to `SufficientFeatureMask` minimality.
- Proves parameterized exponential Boolean-state collapse `2 ^ (r + d) → 2 ^ r` and
  exact `r`-step meta-problem reachability on `distractorUnlockWorld r d` for all
  `r : Nat` and `d ≥ 1`, plus exact non-marginal XOR channel recovery, 2-step minimal
  meta-solution, and single-channel drop refutations on `xorParityWorld`.

Does not prove:
- Noise-tolerant or stochastic feature discovery: this module assumes strictly
  noise-free deterministic transitions and deterministic goal labels (no stochastic
  observation noise or non-deterministic dynamics).
- Continuous real-valued or infinite-channel sensor streams: every observation vector
  lives in a finite discrete integer channel space `RawVec m := Fin m → Nat`.
- Non-axis-aligned latent feature synthesis: linear combinations, polynomial invariants,
  or general nonlinear coordinate rotations lie outside axis-aligned channel masks
  `mask : Fin m → Bool`.
- Sample complexity or passive-log sufficiency for guaranteeing that single-channel
  contrasting pairs appear in an arbitrary uncontrolled observation stream without
  active probes or sufficient observational coverage, or tractability when channels
  interact solely through unobserved higher-order multi-bit locks.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Raw Multi-Channel Integer Vectors, Masks, and Sufficient Feature Projections
-/

/-- Raw `m`-channel discrete integer observation vector. -/
abbrev RawVec (m : Nat) : Type := Fin m → Nat

/-- Two raw vectors agree on every channel selected by `mask`. -/
def MaskAgree {m : Nat} (mask : Fin m → Bool) (u v : RawVec m) : Prop :=
  ∀ j : Fin m, mask j = true → u j = v j

/-- Zero out every channel excluded by `mask`, retaining only masked channels. -/
def projectMask {m : Nat} (mask : Fin m → Bool) (u : RawVec m) : RawVec m :=
  fun j => if mask j then u j else 0

private theorem maskAgree_symm {m : Nat} {mask : Fin m → Bool} {u v : RawVec m}
    (h : MaskAgree mask u v) : MaskAgree mask v u :=
  fun j hM => (h j hM).symm

private theorem maskAgree_projectMask_left {m : Nat} (mask : Fin m → Bool) (u : RawVec m) :
    MaskAgree mask (projectMask mask u) u := by
  intro j hM
  unfold projectMask
  simp [hM]

private theorem maskAgree_projectMask_right {m : Nat} (mask : Fin m → Bool) (u : RawVec m) :
    MaskAgree mask u (projectMask mask u) :=
  maskAgree_symm (maskAgree_projectMask_left mask u)

private theorem projectMask_idem {m : Nat} (mask : Fin m → Bool) (u : RawVec m) :
    projectMask mask (projectMask mask u) = projectMask mask u := by
  funext j
  unfold projectMask
  cases mask j <;> rfl

private theorem projectMask_eq_of_maskAgree {m : Nat} (mask : Fin m → Bool) (u v : RawVec m)
    (h : MaskAgree mask u v) :
    projectMask mask u = projectMask mask v := by
  funext j
  unfold projectMask
  cases hM : mask j with
  | false => rfl
  | true => exact h j hM

/-- A channel mask `mask` is sufficient for `W` iff agreement on masked channels implies:
    1. identical goal labels `W.desired u = W.desired v`,
    2. identical step costs `W.graph.cost u a = W.graph.cost v a`,
    3. identical transition availability (`none ↔ none`), and
    4. masked agreement on all successor states. -/
def SufficientFeatureMask {m : Nat} {A : Type}
    (W : DetProblem (RawVec m) A) (mask : Fin m → Bool) : Prop :=
  ∀ u v : RawVec m, MaskAgree mask u v →
    W.desired u = W.desired v ∧
    ∀ a : A,
      W.graph.cost u a = W.graph.cost v a ∧
      (W.graph.next u a = none ↔ W.graph.next v a = none) ∧
      (∀ u' v' : RawVec m,
        W.graph.next u a = some u' →
        W.graph.next v a = some v' →
        MaskAgree mask u' v')

/-- Quotient deterministic action graph induced by `projectMask mask`. -/
def projectedDetGraph {m : Nat} {A : Type}
    (G : DetGraph (RawVec m) A) (mask : Fin m → Bool) : DetGraph (RawVec m) A where
  next q a :=
    match G.next (projectMask mask q) a with
    | none => none
    | some q' => some (projectMask mask q')
  cost q a := G.cost (projectMask mask q) a

/-- Quotient deterministic problem induced by `projectMask mask`. -/
def projectedProblem {m : Nat} {A : Type}
    (W : DetProblem (RawVec m) A) (mask : Fin m → Bool) : DetProblem (RawVec m) A where
  graph := projectedDetGraph W.graph mask
  current := projectMask mask W.current
  desired q := W.desired (projectMask mask q)

/-- Constructive `SpaceCompression` morphism induced by any `SufficientFeatureMask`. -/
def featureSpaceCompression {m : Nat} {A : Type}
    (W : DetProblem (RawVec m) A) (mask : Fin m → Bool)
    (hSuff : SufficientFeatureMask W mask) :
    SpaceCompression W.toProblem.graph (projectedProblem W mask).toProblem.graph
      W.toProblem.desired (projectedProblem W mask).toProblem.desired where
  project := projectMask mask
  goalSound s hDesAbs := by
    have hEq := (hSuff (projectMask mask s) s (maskAgree_projectMask_left mask s)).1
    dsimp only [DetProblem.toProblem, projectedProblem] at hDesAbs ⊢
    rw [projectMask_idem] at hDesAbs
    exact hEq.symm.trans hDesAbs
  liftStep s a qMid hStep :=
    match hNextS : W.graph.next s a with
    | none =>
      False.elim (by
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedProblem,
          projectedDetGraph] at hStep
        rw [projectMask_idem] at hStep
        have hRel := (hSuff s (projectMask mask s) (maskAgree_projectMask_right mask s)).2 a
        have hProjNone : W.graph.next (projectMask mask s) a = none := hRel.2.1.1 hNextS
        rw [hProjNone] at hStep
        cases hStep)
    | some s' =>
      ⟨s', .cons a hNextS (.nil s'), ⟨by
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedProblem,
          projectedDetGraph] at hStep
        rw [projectMask_idem] at hStep
        cases hNextProj : W.graph.next (projectMask mask s) a with
        | none =>
          rw [hNextProj] at hStep
          cases hStep
        | some q' =>
          rw [hNextProj] at hStep
          have hMidEq : projectMask mask q' = qMid := Option.some.inj hStep
          have hRel := (hSuff s (projectMask mask s) (maskAgree_projectMask_right mask s)).2 a
          have hAgreeNext : MaskAgree mask s' q' := hRel.2.2 s' q' hNextS hNextProj
          exact (projectMask_eq_of_maskAgree mask s' q' hAgreeNext).trans hMidEq⟩⟩

/-!
## 2. Scale-Invariant Meta-Level Feature Discovery `DetProblem`
-/

/-- Update a channel mask by activating channel `j`. -/
def addMaskChannel {m : Nat} (mask : Fin m → Bool) (j : Fin m) : Fin m → Bool :=
  fun i => if i = j then true else mask i

/-- Standard `DetGraph` on the feature-mask space `Fin m → Bool`:
    an admissible action `j : Fin m` activates inactive channel `j` at unit cost `1`. -/
def featureMaskGraph (m : Nat) : DetGraph (Fin m → Bool) (Fin m) where
  next mask j := if mask j then none else some (addMaskChannel mask j)
  cost _ _ := 1

/-- Scale-invariant meta-level `DetProblem` for autonomous feature discovery:
    - `current`: empty channel mask `fun _ => false`,
    - `graph`: monotone single-channel activation `featureMaskGraph m`,
    - `desired`: computable contradiction-free mask predicate `desiredMask`.
    Any general `DetProblem` solver can solve `featureMaskProblem` directly without
    special-case feature-discovery solver logic. -/
def featureMaskProblem (m : Nat) (desiredMask : (Fin m → Bool) → Bool) :
    DetProblem (Fin m → Bool) (Fin m) where
  graph := featureMaskGraph m
  current := fun _ => false
  desired := desiredMask

private theorem detExecCost_of_actionPath {S A : Type} (G : DetGraph S A) :
    ∀ {u v : S} (p : ActionPath G.toActionGraph u v),
      detExecCost G u p.actions = p.execCost
  | _, _, .nil _ => rfl
  | u, _, .cons a hStep rest => by
    show (match G.next u a with | none => 0 | some s' => G.cost u a + detExecCost G s' rest.actions) =
      G.cost u a + rest.execCost
    have hNext : G.next u a = some _ := hStep
    rw [hNext]
    dsimp only
    rw [detExecCost_of_actionPath G rest]

private theorem execActions_of_actionPath {S A : Type} (G : DetGraph S A) :
    ∀ {u v : S} (p : ActionPath G.toActionGraph u v),
      execActions G u p.actions = some v
  | u, _, .nil _ => rfl
  | u, _, .cons a hStep rest => by
    show (match G.next u a with | none => none | some s' => execActions G s' rest.actions) = some _
    have hNext : G.next u a = some _ := hStep
    rw [hNext]
    exact execActions_of_actionPath G rest

private theorem liftFeaturePath_preserves {m : Nat} {A : Type}
    (W : DetProblem (RawVec m) A) (mask : Fin m → Bool)
    (hSuff : SufficientFeatureMask W mask) :
    ∀ {q1 q2 : RawVec m} (p : ActionPath (projectedProblem W mask).toProblem.graph q1 q2)
      (s : RawVec m) (hProj : projectMask mask s = q1),
      let lifted := liftAbstractPath (featureSpaceCompression W mask hSuff) p s hProj
      lifted.2.1.actions = p.actions ∧
      lifted.2.1.length = p.length ∧
      lifted.2.1.execCost = p.execCost
  | _, _, .nil _, _, _ => ⟨rfl, rfl, rfl⟩
  | q1, q2, .cons (v := qMid) a hStep rest, s, hProj => by
    dsimp only [liftAbstractPath]
    let hStep' : (projectedProblem W mask).toProblem.graph.step (projectMask mask s) a qMid :=
      hProj.symm ▸ hStep
    cases hNextS : W.graph.next s a with
    | none =>
      exfalso
      have hStepCopy := hStep'
      dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedProblem,
        projectedDetGraph] at hStepCopy
      rw [projectMask_idem] at hStepCopy
      have hRel := (hSuff s (projectMask mask s) (maskAgree_projectMask_right mask s)).2 a
      have hProjNone : W.graph.next (projectMask mask s) a = none := hRel.2.1.1 hNextS
      rw [hProjNone] at hStepCopy
      cases hStepCopy
    | some sMid =>
      have hMid : projectMask mask sMid = qMid := by
        have hStepCopy := hStep'
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedProblem,
          projectedDetGraph] at hStepCopy
        rw [projectMask_idem] at hStepCopy
        cases hNextProj : W.graph.next (projectMask mask s) a with
        | none =>
          rw [hNextProj] at hStepCopy
          cases hStepCopy
        | some q' =>
          rw [hNextProj] at hStepCopy
          have hMidEq : projectMask mask q' = qMid := Option.some.inj hStepCopy
          have hRel := (hSuff s (projectMask mask s) (maskAgree_projectMask_right mask s)).2 a
          have hAgreeNext : MaskAgree mask sMid q' := hRel.2.2 sMid q' hNextS hNextProj
          exact (projectMask_eq_of_maskAgree mask sMid q' hAgreeNext).trans hMidEq
      have hLiftEq :
          (featureSpaceCompression W mask hSuff).liftStep s a qMid hStep' =
            ⟨sMid, .cons a hNextS (.nil sMid), ⟨hMid⟩⟩ := by
        dsimp only [featureSpaceCompression]
        split
        · rename_i hNone
          rw [hNextS] at hNone
          cases hNone
        · rename_i sMid' hSome
          rw [hNextS] at hSome
          have hEqS : sMid = sMid' := Option.some.inj hSome
          subst hEqS
          rfl
      change
        (let x := (featureSpaceCompression W mask hSuff).liftStep s a qMid hStep'
         let y := liftAbstractPath (featureSpaceCompression W mask hSuff) rest x.1 x.2.2.down
         (x.2.1.append y.2.1).actions = a :: rest.actions ∧
         (x.2.1.append y.2.1).length = rest.length + 1 ∧
         (x.2.1.append y.2.1).execCost =
           (projectedDetGraph W.graph mask).cost q1 a + rest.execCost)
      rw [hLiftEq]
      dsimp only [ActionPath.append, ActionPath.actions, ActionPath.length, ActionPath.execCost]
      have ih := liftFeaturePath_preserves W mask hSuff rest sMid hMid
      have hCostEq : W.toProblem.graph.cost s a = (projectedDetGraph W.graph mask).cost q1 a := by
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedDetGraph]
        rw [← hProj, projectMask_idem]
        exact ((hSuff s (projectMask mask s) (maskAgree_projectMask_right mask s)).2 a).1
      exact ⟨congrArg (a :: ·) ih.1, congrArg (· + 1) ih.2.1,
        (congrArg (· + _) hCostEq).trans (congrArg (_ + ·) ih.2.2)⟩

/-!
## 3. Sensitivity Witnesses, Pure Pair-Based Discovery, and Exact Minimality
-/

/-- Two raw vectors agree on every channel `i ≠ j`. -/
def DiffersOnlyAt {m : Nat} (j : Fin m) (u v : RawVec m) : Prop :=
  ∀ i : Fin m, i ≠ j → u i = v i

private theorem maskAgree_of_differsOnlyAt_false {m : Nat}
    (mask : Fin m → Bool) (j : Fin m) (u v : RawVec m)
    (hMaskFalse : mask j = false) (hOnly : DiffersOnlyAt j u v) :
    MaskAgree mask u v := by
  intro i hMaskTrue
  have hNe : i ≠ j := by
    intro hEq
    subst hEq
    rw [hMaskFalse] at hMaskTrue
    cases hMaskTrue
  exact hOnly i hNe

/-- Inductive single-channel sensitivity witness proving channel `j` is causally or
    directly relevant to `W`:
    - `goalDiff`: a single-channel contrast at `j` changes `W.desired`;
    - `costDiff`: a single-channel contrast at `j` changes `W.graph.cost` on some action `a`;
    - `domainDiff`: a single-channel contrast at `j` changes transition availability on `a`;
    - `causalPred`: a single-channel contrast at `j` transitions under `a` to successor
      states disagreeing on an already-sensitive channel `r`. -/
inductive HasSensitivityWitness {m : Nat} {A : Type} (W : DetProblem (RawVec m) A) : Fin m → Prop where
  | goalDiff (j : Fin m) (u v : RawVec m)
      (hOnly : DiffersOnlyAt j u v)
      (hDiff : W.desired u ≠ W.desired v) :
      HasSensitivityWitness W j
  | costDiff (j : Fin m) (u v : RawVec m) (a : A)
      (hOnly : DiffersOnlyAt j u v)
      (hDiff : W.graph.cost u a ≠ W.graph.cost v a) :
      HasSensitivityWitness W j
  | domainDiff (j : Fin m) (u v : RawVec m) (a : A)
      (hOnly : DiffersOnlyAt j u v)
      (hDiff : (W.graph.next u a = none ∧ ∃ v', W.graph.next v a = some v') ∨
               (∃ u', W.graph.next u a = some u' ∧ W.graph.next v a = none)) :
      HasSensitivityWitness W j
  | causalPred (j r : Fin m) (u v u' v' : RawVec m) (a : A)
      (hOnly : DiffersOnlyAt j u v)
      (hNextU : W.graph.next u a = some u')
      (hNextV : W.graph.next v a = some v')
      (hSensR : HasSensitivityWitness W r)
      (hDiffR : u' r ≠ v' r) :
      HasSensitivityWitness W j

private theorem sensitivity_necessity {m : Nat} {A : Type}
    (W : DetProblem (RawVec m) A) (mask : Fin m → Bool)
    (hSuff : SufficientFeatureMask W mask)
    (j : Fin m) (hWit : HasSensitivityWitness W j) :
    mask j = true := by
  induction hWit with
  | goalDiff j u v hOnly hDiff =>
    cases hM : mask j with
    | true => rfl
    | false =>
      have hAgree := maskAgree_of_differsOnlyAt_false mask j u v hM hOnly
      exact False.elim (hDiff (hSuff u v hAgree).1)
  | costDiff j u v a hOnly hDiff =>
    cases hM : mask j with
    | true => rfl
    | false =>
      have hAgree := maskAgree_of_differsOnlyAt_false mask j u v hM hOnly
      exact False.elim (hDiff ((hSuff u v hAgree).2 a).1)
  | domainDiff j u v a hOnly hDiff =>
    cases hM : mask j with
    | true => rfl
    | false =>
      have hAgree := maskAgree_of_differsOnlyAt_false mask j u v hM hOnly
      have hDom := ((hSuff u v hAgree).2 a).2.1
      rcases hDiff with ⟨hUNone, v', hVSome⟩ | ⟨u', hUSome, hVNone⟩
      · have hVNone := hDom.1 hUNone
        rw [hVSome] at hVNone
        cases hVNone
      · have hUNone := hDom.2 hVNone
        rw [hUSome] at hUNone
        cases hUNone
  | causalPred j r u v u' v' a hOnly hNextU hNextV _ hDiffR ih =>
    cases hM : mask j with
    | true => rfl
    | false =>
      have hAgree := maskAgree_of_differsOnlyAt_false mask j u v hM hOnly
      have hAgreeNext := ((hSuff u v hAgree).2 a).2.2 u' v' hNextU hNextV
      exact False.elim (hDiffR (hAgreeNext r ih))

/-- Pure decidable check that two `m`-channel vectors differ at channel `j` and agree
    on every channel `i ≠ j`. -/
def isSingleChannelContrast {m : Nat} (j : Fin m) (u v : RawVec m) : Bool :=
  decide (u j ≠ v j) &&
  (List.finRange m).all (fun i => decide (i = j) || decide (u i = v i))

/-- Pure deterministic extractor marking channel `j` relevant iff some contrasting
    witness pair `(u, v) ∈ pairs` differs strictly at channel `j`. -/
def discoverMaskFromPairs (m : Nat) (pairs : List (RawVec m × RawVec m)) (j : Fin m) : Bool :=
  pairs.any (fun p => isSingleChannelContrast j p.1 p.2)

private theorem differsOnlyAt_of_isSingleChannelContrast {m : Nat} (j : Fin m) (u v : RawVec m)
    (h : isSingleChannelContrast j u v = true) :
    DiffersOnlyAt j u v ∧ u j ≠ v j := by
  unfold isSingleChannelContrast at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, of_decide_eq_true h.1⟩
  intro i hNe
  have hAll := List.all_eq_true.1 h.2 i (List.mem_finRange i)
  rw [Bool.or_eq_true] at hAll
  rcases hAll with hEq | hVal
  · exact False.elim (hNe (of_decide_eq_true hEq))
  · exact of_decide_eq_true hVal

private theorem discoverMaskFromPairs_goal_sound {m : Nat} {A : Type}
    (W : DetProblem (RawVec m) A)
    (pairs : List (RawVec m × RawVec m))
    (hPairsGoal : ∀ p ∈ pairs, W.desired p.1 ≠ W.desired p.2)
    (j : Fin m)
    (hFlag : discoverMaskFromPairs m pairs j = true) :
    HasSensitivityWitness W j := by
  unfold discoverMaskFromPairs at hFlag
  rcases List.any_eq_true.1 hFlag with ⟨⟨u, v⟩, hMem, hContrast⟩
  have hOnly := (differsOnlyAt_of_isSingleChannelContrast j u v hContrast).1
  exact HasSensitivityWitness.goalDiff j u v hOnly (hPairsGoal (u, v) hMem)

/-!
## 4. Exponential Distractor Collapse Witness & Meta-Problem Reachability
-/

/-- Prefix mask selecting the `r` relevant channels inside an `(r + d)`-channel stream. -/
def relevantPrefixMask (r d : Nat) : Fin (r + d) → Bool :=
  fun j => decide (j.val < r)

/-- Predicate stating that every channel of `u` takes a Boolean value (`0` or `1`). -/
def IsBoolVec {m : Nat} (u : RawVec m) : Prop :=
  ∀ j : Fin m, u j = 0 ∨ u j = 1

/-- Prepend a channel value `b` onto an `n`-channel vector. -/
def prependChannel {n : Nat} (b : Nat) (v : RawVec n) : RawVec (n + 1) :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by omega⟩

/-- Complete deterministic enumeration of all `2 ^ n` Boolean `n`-channel vectors. -/
def boolVectors : (n : Nat) → List (RawVec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (boolVectors n).map (prependChannel 0) ++ (boolVectors n).map (prependChannel 1)

/-- Pad an `r`-channel vector with `d` zeroed distractor channels. -/
def padDistractorZeros (r d : Nat) (v : RawVec r) : RawVec (r + d) :=
  fun j => if h : j.val < r then v ⟨j.val, h⟩ else 0

/-- Complete projected Boolean image of `relevantPrefixMask r d` (size `2 ^ r`). -/
def projectedBoolImage (r d : Nat) : List (RawVec (r + d)) :=
  (boolVectors r).map (padDistractorZeros r d)

private theorem boolVectors_length (n : Nat) : (boolVectors n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [boolVectors, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ, Nat.mul_two]

private theorem prependChannel_injective {n : Nat} (b : Nat) :
    ∀ u v : RawVec n, prependChannel b u = prependChannel b v → u = v := by
  intro u v hEq
  funext i
  have hAt := congrFun hEq ⟨i.val + 1, by omega⟩
  unfold prependChannel at hAt
  simpa only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] using hAt

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hInj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hNodup => by
    rw [List.nodup_cons] at hNodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f hInj xs hNodup.2⟩
    intro hMem
    rcases List.mem_map.1 hMem with ⟨y, hy, hEq⟩
    have hXY : y = x := hInj y x hEq
    subst hXY
    exact hNodup.1 hy

private theorem boolVectors_nodup (n : Nat) : (boolVectors n).Nodup := by
  induction n with
  | zero =>
    unfold boolVectors
    exact List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
  | succ k ih =>
    unfold boolVectors
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (prependChannel 0) (prependChannel_injective 0) (boolVectors k) ih,
      nodup_map_of_inj (prependChannel 1) (prependChannel_injective 1) (boolVectors k) ih, ?_⟩
    intro x hx y hy hEq
    rcases List.mem_map.1 hx with ⟨u, _, rfl⟩
    rcases List.mem_map.1 hy with ⟨v, _, rfl⟩
    have hZero := congrFun hEq ⟨0, Nat.zero_lt_succ k⟩
    unfold prependChannel at hZero
    simp only [↓reduceDIte] at hZero
    cases hZero

private theorem projectedBoolImage_length (r d : Nat) :
    (projectedBoolImage r d).length = 2 ^ r := by
  unfold projectedBoolImage
  rw [List.length_map, boolVectors_length]

private theorem mem_boolVectors_of_isBoolVec :
    ∀ (n : Nat) (u : RawVec n), IsBoolVec u → u ∈ boolVectors n
  | 0, u, _ => by
    have hEq : u = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    rw [hEq]
    simp [boolVectors]
  | k + 1, u, hBool => by
    let tail : RawVec k := fun i => u ⟨i.val + 1, by omega⟩
    have hTailBool : IsBoolVec tail := fun i => hBool ⟨i.val + 1, by omega⟩
    have hTailMem : tail ∈ boolVectors k := mem_boolVectors_of_isBoolVec k tail hTailBool
    have hHead : u ⟨0, Nat.zero_lt_succ k⟩ = 0 ∨ u ⟨0, Nat.zero_lt_succ k⟩ = 1 :=
      hBool ⟨0, Nat.zero_lt_succ k⟩
    simp only [boolVectors, List.mem_append, List.mem_map]
    rcases hHead with h0 | h1
    · left
      refine ⟨tail, hTailMem, ?_⟩
      funext i
      rcases i with ⟨iv, hlt⟩
      unfold prependChannel
      cases iv with
      | zero =>
        simp only [↓reduceDIte]
        exact h0.symm
      | succ p =>
        simp only [Nat.add_one_ne_zero, ↓reduceDIte]
        rfl
    · right
      refine ⟨tail, hTailMem, ?_⟩
      funext i
      rcases i with ⟨iv, hlt⟩
      unfold prependChannel
      cases iv with
      | zero =>
        simp only [↓reduceDIte]
        exact h1.symm
      | succ p =>
        simp only [Nat.add_one_ne_zero, ↓reduceDIte]
        rfl

private theorem projectMask_mem_projectedBoolImage (r d : Nat) (u : RawVec (r + d))
    (hBool : IsBoolVec u) :
    projectMask (relevantPrefixMask r d) u ∈ projectedBoolImage r d := by
  let prefixVec : RawVec r := fun i => u ⟨i.val, by omega⟩
  have hPrefBool : IsBoolVec prefixVec := fun i => hBool ⟨i.val, by omega⟩
  have hPrefMem : prefixVec ∈ boolVectors r := mem_boolVectors_of_isBoolVec r prefixVec hPrefBool
  unfold projectedBoolImage
  refine List.mem_map.2 ⟨prefixVec, hPrefMem, ?_⟩
  funext j
  unfold padDistractorZeros projectMask relevantPrefixMask
  cases Nat.decLt j.val r with
  | isTrue hLt =>
    simp [hLt, prefixVec]
  | isFalse hGe =>
    simp [hGe]

/-- Concrete `(r + d)`-channel sequential unlock world with `r` relevant channels and
    `d` deterministically cycling distractor channels:
    - Action `a : Fin r` unlocks relevant channel `a` to `1` whenever all prior relevant
      channels `< a` are `1`, while every distractor channel `j ≥ r` toggles `(u j + 1) % 2`.
    - Goal holds iff all `r` relevant channels equal `1`. -/
def distractorUnlockGraph (r d : Nat) : DetGraph (RawVec (r + d)) (Fin r) where
  next u a :=
    some (fun j =>
      if hLt : j.val < r then
        if j.val = a.val && (List.finRange r).all (fun i => decide (a.val ≤ i.val) || decide (u ⟨i.val, by omega⟩ = 1)) then
          1
        else
          u j
      else
        (u j + 1) % 2)
  cost _ _ := 1

/-- Concrete `(r + d)`-channel raw-stream problem starting at the all-zero vector. -/
def distractorUnlockWorld (r d : Nat) : DetProblem (RawVec (r + d)) (Fin r) where
  graph := distractorUnlockGraph r d
  current := fun _ => 0
  desired u := (List.finRange r).all (fun i => decide (u ⟨i.val, by omega⟩ = 1))

/-- Raw vector with all `r` relevant channels set to `1` and all `d` distractors set to `0`. -/
def distractorAllOnes (r d : Nat) : RawVec (r + d) :=
  fun j => if j.val < r then 1 else 0

/-- Raw vector matching `distractorAllOnes r d` except relevant channel `i` is flipped to `0`. -/
def distractorFlipRelevant (r d : Nat) (i : Fin r) : RawVec (r + d) :=
  fun j => if j.val = i.val then 0 else distractorAllOnes r d j

/-- Data-driven goal-disagreeing contrast pairs for `distractorUnlockWorld r d`:
    each pair `(allOnes, flip_i)` disagrees on `desired` (`true` vs `false`) and differs
    only at channel `i`. -/
def distractorContrastPairs (r d : Nat) : List (RawVec (r + d) × RawVec (r + d)) :=
  (List.finRange r).map (fun i => (distractorAllOnes r d, distractorFlipRelevant r d i))

/-- Pure data-driven sample-consistency goal predicate for `featureMaskProblem (r + d)`:
    returns `true` iff `mask` separates every goal-disagreeing pair in
    `distractorContrastPairs r d` (mirroring `xorMaskGoal` with zero hardcoded prefix oracle). -/
def distractorMaskGoal (r d : Nat) (mask : Fin (r + d) → Bool) : Bool :=
  (distractorContrastPairs r d).all (fun p =>
    (List.finRange (r + d)).any (fun j => mask j && decide (p.1 j ≠ p.2 j)))

/-- Canonical `r`-step meta-action sequence adding channels `0, 1, ..., r - 1`. -/
def prefixMaskActions (r d : Nat) : List (Fin (r + d)) :=
  (List.finRange r).map (fun i => ⟨i.val, by omega⟩)

private theorem execActions_append_det {S A : Type} (G : DetGraph S A) :
    ∀ (l1 l2 : List A) (s sMid : S),
      execActions G s l1 = some sMid →
      execActions G s (l1 ++ l2) = execActions G sMid l2
  | [], _, _, _, h1 => by
    simp only [execActions] at h1
    have hEq := Option.some.inj h1
    subst hEq
    rfl
  | a :: rest, l2, s, sMid, h1 => by
    simp only [List.cons_append, execActions] at h1 ⊢
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at h1
      cases h1
    | some s' =>
      rw [hNext] at h1
      exact execActions_append_det G rest l2 s' sMid h1

private theorem detExecCost_append_det {S A : Type} (G : DetGraph S A) :
    ∀ (l1 l2 : List A) (s sMid : S),
      execActions G s l1 = some sMid →
      detExecCost G s (l1 ++ l2) = detExecCost G s l1 + detExecCost G sMid l2
  | [], _, _, _, h1 => by
    simp only [execActions] at h1
    have hEq := Option.some.inj h1
    subst hEq
    simp [detExecCost]
  | a :: rest, l2, s, sMid, h1 => by
    simp only [List.cons_append, execActions, detExecCost] at h1 ⊢
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at h1
      cases h1
    | some s' =>
      rw [hNext] at h1
      dsimp only
      rw [detExecCost_append_det G rest l2 s' sMid h1, Nat.add_assoc]

private theorem prefixMaskActions_exec_and_cost (r d : Nat) :
    execActions (featureMaskGraph (r + d)) (fun _ => false) (prefixMaskActions r d) =
      some (relevantPrefixMask r d) ∧
    detExecCost (featureMaskGraph (r + d)) (fun _ => false) (prefixMaskActions r d) = r := by
  have hAux : ∀ (k : Nat) (hk : k ≤ r),
      execActions (featureMaskGraph (r + d)) (fun _ => false)
        ((List.finRange k).map (fun i => (⟨i.val, by omega⟩ : Fin (r + d)))) =
        some (fun j : Fin (r + d) => decide (j.val < k)) ∧
      detExecCost (featureMaskGraph (r + d)) (fun _ => false)
        ((List.finRange k).map (fun i => (⟨i.val, by omega⟩ : Fin (r + d)))) = k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [List.finRange_zero, List.map_nil, execActions]
      apply congrArg some
      funext j
      exact (decide_eq_false (Nat.not_lt_zero j.val)).symm
    | succ n ih =>
      intro hNk
      have hFinSucc : List.finRange (n + 1) =
          (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 _
          simp only [List.length_finRange] at h1
          cases Nat.decLt idx n with
          | isTrue hLt =>
            rw [List.getElem_finRange, List.getElem_append_left (by simp; omega)]
            simp
          | isFalse hGe =>
            have hEq : idx = n := by omega
            subst hEq
            rw [List.getElem_finRange, List.getElem_append_right (by simp)]
            simp
      rw [hFinSucc, List.map_append]
      have hMapComp :
          ((List.finRange n).map Fin.castSucc).map (fun i => (⟨i.val, by omega⟩ : Fin (r + d))) =
          (List.finRange n).map (fun i => (⟨i.val, by omega⟩ : Fin (r + d))) := by
        rw [List.map_map]
        rfl
      rw [hMapComp]
      have hPrev := ih (by omega)
      have hStepNext :
          (featureMaskGraph (r + d)).next (fun j : Fin (r + d) => decide (j.val < n)) ⟨n, by omega⟩ =
            some (fun j : Fin (r + d) => decide (j.val < n + 1)) := by
        unfold featureMaskGraph
        have hNotLt : decide (n < n) = false := decide_eq_false (Nat.lt_irrefl n)
        simp only [hNotLt, Bool.false_eq_true, ↓reduceIte]
        apply congrArg some
        funext j
        unfold addMaskChannel
        cases Nat.decEq j.val n with
        | isTrue hEq =>
          have hFinEq : j = ⟨n, by omega⟩ := Fin.ext hEq
          simp only [hFinEq, ↓reduceIte]
          exact (decide_eq_true (Nat.lt_succ_self n)).symm
        | isFalse hNe =>
          have hFinNe : j ≠ ⟨n, by omega⟩ := fun h => hNe (congrArg Fin.val h)
          simp only [hFinNe, ↓reduceIte]
          cases Nat.decLt j.val n with
          | isTrue hLt =>
            have hLtS : j.val < n + 1 := Nat.lt_succ_of_lt hLt
            exact (decide_eq_true hLtS).symm
          | isFalse hGe =>
            have hNotLtS : ¬ j.val < n + 1 := by omega
            exact (decide_eq_false hNotLtS).symm
      refine ⟨?_, ?_⟩
      · rw [execActions_append_det (featureMaskGraph (r + d)) _ _ _ _ hPrev.1]
        simp only [List.map_singleton, execActions, hStepNext]
      · rw [detExecCost_append_det (featureMaskGraph (r + d)) _ _ _ _ hPrev.1, hPrev.2]
        simp only [List.map_singleton, detExecCost, hStepNext]
        rfl
  exact hAux r (Nat.le_refl r)

private theorem distractorUnlockWorld_sufficient_of_prefix_true (r d : Nat)
    (mask : Fin (r + d) → Bool)
    (hPref : ∀ i : Fin r, mask ⟨i.val, by omega⟩ = true) :
    SufficientFeatureMask (distractorUnlockWorld r d) mask := by
  intro u v hAgree
  have hRelEq : ∀ i : Fin r, u ⟨i.val, by omega⟩ = v ⟨i.val, by omega⟩ := by
    intro i
    exact hAgree ⟨i.val, by omega⟩ (hPref i)
  refine ⟨?_, ?_⟩
  · dsimp only [distractorUnlockWorld]
    have hPredEq :
        (fun i : Fin r => decide (u ⟨i.val, by omega⟩ = 1)) =
        (fun i : Fin r => decide (v ⟨i.val, by omega⟩ = 1)) := by
      funext i
      rw [hRelEq i]
    rw [hPredEq]
  · intro a
    refine ⟨rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩
    intro u' v' hU hV
    have hUEq := Option.some.inj hU
    have hVEq := Option.some.inj hV
    subst hUEq
    subst hVEq
    intro j hMask
    dsimp only
    cases Nat.decLt j.val r with
    | isTrue hLt =>
      simp only [hLt, ↓reduceDIte]
      have hPrereqEq :
          (List.finRange r).all (fun i => decide (a.val ≤ i.val) || decide (u ⟨i.val, by omega⟩ = 1)) =
          (List.finRange r).all (fun i => decide (a.val ≤ i.val) || decide (v ⟨i.val, by omega⟩ = 1)) := by
        have hFun :
            (fun i : Fin r => decide (a.val ≤ i.val) || decide (u ⟨i.val, by omega⟩ = 1)) =
            (fun i : Fin r => decide (a.val ≤ i.val) || decide (v ⟨i.val, by omega⟩ = 1)) := by
          funext i
          rw [hRelEq i]
        rw [hFun]
      rw [hPrereqEq, hAgree j hMask]
    | isFalse hGe =>
      simp only [hGe, ↓reduceDIte]
      rw [hAgree j hMask]

private theorem distractorUnlockWorld_sufficient (r d : Nat) :
    SufficientFeatureMask (distractorUnlockWorld r d) (relevantPrefixMask r d) :=
  distractorUnlockWorld_sufficient_of_prefix_true r d (relevantPrefixMask r d)
    (fun i => by unfold relevantPrefixMask; exact decide_eq_true i.isLt)

private theorem distractorUnlockWorld_relevant_sensitive (r d : Nat)
    (j : Fin (r + d)) (hLt : j.val < r) :
    HasSensitivityWitness (distractorUnlockWorld r d) j := by
  let u : RawVec (r + d) := distractorAllOnes r d
  let v : RawVec (r + d) := distractorFlipRelevant r d ⟨j.val, hLt⟩
  have hOnly : DiffersOnlyAt j u v := by
    intro i hNe
    have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
    unfold v distractorFlipRelevant
    simp only [hValNe, ↓reduceIte]
    rfl
  have hDesU : (distractorUnlockWorld r d).desired u = true := by
    dsimp only [distractorUnlockWorld]
    rw [List.all_eq_true]
    intro i _
    unfold u distractorAllOnes
    simp [i.isLt]
  have hDesV : (distractorUnlockWorld r d).desired v = false := by
    dsimp only [distractorUnlockWorld]
    cases hAll : (List.finRange r).all (fun i => decide (v ⟨i.val, by omega⟩ = 1)) with
    | false => rfl
    | true =>
      have hAtJ := List.all_eq_true.1 hAll ⟨j.val, hLt⟩ (List.mem_finRange ⟨j.val, hLt⟩)
      unfold v distractorFlipRelevant at hAtJ
      simp at hAtJ
  exact HasSensitivityWitness.goalDiff j u v hOnly (by rw [hDesU, hDesV]; decide)

private theorem distractorMaskGoal_iff_sufficient (r d : Nat) (mask : Fin (r + d) → Bool) :
    distractorMaskGoal r d mask = true ↔
      SufficientFeatureMask (distractorUnlockWorld r d) mask := by
  constructor
  · intro hGoal
    apply distractorUnlockWorld_sufficient_of_prefix_true r d mask
    intro i
    unfold distractorMaskGoal distractorContrastPairs at hGoal
    have hMemPair :
        (distractorAllOnes r d, distractorFlipRelevant r d i) ∈
          (List.finRange r).map (fun k => (distractorAllOnes r d, distractorFlipRelevant r d k)) :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hPairSep := List.all_eq_true.1 hGoal _ hMemPair
    rcases List.any_eq_true.1 hPairSep with ⟨j, _, hSep⟩
    rw [Bool.and_eq_true] at hSep
    have hNeVal : distractorAllOnes r d j ≠ distractorFlipRelevant r d i j :=
      of_decide_eq_true hSep.2
    cases Nat.decEq j.val i.val with
    | isTrue hEqVal =>
      have hFinEq : j = ⟨i.val, by omega⟩ := Fin.ext hEqVal
      rw [← hFinEq]
      exact hSep.1
    | isFalse hNeIdx =>
      unfold distractorFlipRelevant at hNeVal
      simp only [hNeIdx, ↓reduceIte] at hNeVal
      exact False.elim (hNeVal rfl)
  · intro hSuff
    unfold distractorMaskGoal distractorContrastPairs
    rw [List.all_eq_true]
    intro p hp
    rcases List.mem_map.1 hp with ⟨i, _, rfl⟩
    rw [List.any_eq_true]
    refine ⟨⟨i.val, by omega⟩, List.mem_finRange ⟨i.val, by omega⟩, ?_⟩
    have hMaskTrue : mask ⟨i.val, by omega⟩ = true :=
      sensitivity_necessity (distractorUnlockWorld r d) mask hSuff ⟨i.val, by omega⟩
        (distractorUnlockWorld_relevant_sensitive r d ⟨i.val, by omega⟩ i.isLt)
    have hDiff : distractorAllOnes r d ⟨i.val, by omega⟩ ≠
        distractorFlipRelevant r d i ⟨i.val, by omega⟩ := by
      unfold distractorAllOnes distractorFlipRelevant
      simp [i.isLt]
    rw [Bool.and_eq_true]
    exact ⟨hMaskTrue, decide_eq_true hDiff⟩

private theorem pow2_strict_collapse (r d : Nat) (hd : 1 ≤ d) :
    2 ^ r < 2 ^ (r + d) := by
  have hPow1 : 1 ≤ 2 ^ r := by
    induction r with
    | zero => exact Nat.le_refl 1
    | succ k ih => rw [Nat.pow_succ]; omega
  have hPowD : 2 ≤ 2 ^ d := by
    have h1 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    simpa using h1
  rw [Nat.pow_add]
  have hMul : 2 ^ r * 2 ≤ 2 ^ r * 2 ^ d := Nat.mul_le_mul_left (2 ^ r) hPowD
  omega

/-!
## 5. Negative-Control Parity/XOR Interaction Witness & Shortest Meta-Problem Solution
-/

/-- 3-channel raw integer vector constructor `(b0, b1, b2)`. -/
def vec3 (b0 b1 b2 : Nat) : RawVec 3
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

/-- 3-channel XOR parity world:
    - channels `0` (`b0`) and `1` (`b1`) jointly determine the goal `b0 % 2 ≠ b1 % 2`;
    - channel `2` (`b2`) cycles `(b2 + 1) % 2` as an irrelevant distractor. -/
def xorParityGraph : DetGraph (RawVec 3) Unit where
  next u _ := some (fun i => if i.val = 2 then (u i + 1) % 2 else u i)
  cost _ _ := 1

/-- Concrete 3-channel XOR parity problem starting at `(0, 0, 0)`. -/
def xorParityWorld : DetProblem (RawVec 3) Unit where
  graph := xorParityGraph
  current := vec3 0 0 0
  desired u := decide (u ⟨0, by decide⟩ % 2 ≠ u ⟨1, by decide⟩ % 2)

/-- The four `(b0, b1)` Boolean combinations (with `b2 = 0`) for exact marginal accounting. -/
def xorGridStates : List (RawVec 3) :=
  [vec3 0 0 0, vec3 0 1 0, vec3 1 0 0, vec3 1 1 0]

/-- Count of goal-satisfying states in `xorGridStates` where channel `j` equals `val`. -/
def xorMarginalGoalCount (j : Fin 3) (val : Nat) : Nat :=
  (xorGridStates.filter (fun u => decide (u j = val) && xorParityWorld.desired u)).length

/-- All goal-disagreeing ordered state pairs across all 8 Boolean 3-channel vectors
    (zero manual pair selection). -/
def xorContrastPairs : List (RawVec 3 × RawVec 3) :=
  let all8 := boolVectors 3
  (all8.flatMap (fun u => all8.map (fun v => (u, v)))).filter
    (fun p => decide (xorParityWorld.desired p.1 ≠ xorParityWorld.desired p.2))

/-- Pure sample-consistency goal predicate for `featureMaskProblem 3`:
    returns `true` iff `mask` separates every goal-disagreeing pair in `xorContrastPairs`. -/
def xorMaskGoal (mask : Fin 3 → Bool) : Bool :=
  xorContrastPairs.all (fun p =>
    (List.finRange 3).any (fun j => mask j && decide (p.1 j ≠ p.2 j)))

private theorem xorParity_discover_0 :
    discoverMaskFromPairs 3 xorContrastPairs ⟨0, by decide⟩ = true := by
  decide

private theorem xorParity_discover_1 :
    discoverMaskFromPairs 3 xorContrastPairs ⟨1, by decide⟩ = true := by
  decide

private theorem xorParity_discover_2 :
    discoverMaskFromPairs 3 xorContrastPairs ⟨2, by decide⟩ = false := by
  decide

private theorem xorMaskGoal_empty_false :
    xorMaskGoal (fun _ => false) = false := by
  decide

private theorem xorMaskGoal_singleton_false (a : Fin 3) :
    xorMaskGoal (addMaskChannel (fun _ => false) a) = false := by
  rcases a with ⟨av, hlt⟩
  match av with
  | 0 => exact (by decide : xorMaskGoal (addMaskChannel (fun _ => false) ⟨0, by decide⟩) = false)
  | 1 => exact (by decide : xorMaskGoal (addMaskChannel (fun _ => false) ⟨1, by decide⟩) = false)
  | 2 => exact (by decide : xorMaskGoal (addMaskChannel (fun _ => false) ⟨2, by decide⟩) = false)

private theorem xorMask_twoStep_exec :
    execActions (featureMaskGraph 3) (fun _ => false)
      ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 3)) =
      some (discoverMaskFromPairs 3 xorContrastPairs) := by
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  let m0 : Fin 3 → Bool := fun _ => false
  let m1 : Fin 3 → Bool := addMaskChannel m0 a0
  let m2 : Fin 3 → Bool := addMaskChannel m1 a1
  have hStep0 : (featureMaskGraph 3).next m0 a0 = some m1 := rfl
  have hStep1 : (featureMaskGraph 3).next m1 a1 = some m2 := by
    unfold featureMaskGraph
    have h1False : m1 a1 = false := by decide
    simp only [h1False, Bool.false_eq_true, ↓reduceIte]
    rfl
  show (match (featureMaskGraph 3).next m0 a0 with
        | none => none
        | some s' => execActions (featureMaskGraph 3) s' [a1]) =
      some (discoverMaskFromPairs 3 xorContrastPairs)
  rw [hStep0]
  show (match (featureMaskGraph 3).next m1 a1 with
        | none => none
        | some s' => some s') =
      some (discoverMaskFromPairs 3 xorContrastPairs)
  rw [hStep1]
  apply congrArg some
  funext j
  rcases j with ⟨jv, hlt⟩
  match jv with
  | 0 =>
    rw [xorParity_discover_0]
    exact (by decide : m2 a0 = true)
  | 1 =>
    rw [xorParity_discover_1]
    exact (by decide : m2 a1 = true)
  | 2 =>
    rw [xorParity_discover_2]
    exact (by decide : m2 a2 = false)

private theorem xorMaskGoal_discovered_true :
    xorMaskGoal (discoverMaskFromPairs 3 xorContrastPairs) = true := by
  decide

private theorem xorParity_discovered_sufficient :
    SufficientFeatureMask xorParityWorld (discoverMaskFromPairs 3 xorContrastPairs) := by
  intro u v hAgree
  have h0 : u ⟨0, by decide⟩ = v ⟨0, by decide⟩ := hAgree ⟨0, by decide⟩ xorParity_discover_0
  have h1 : u ⟨1, by decide⟩ = v ⟨1, by decide⟩ := hAgree ⟨1, by decide⟩ xorParity_discover_1
  refine ⟨?_, ?_⟩
  · dsimp only [xorParityWorld]
    rw [h0, h1]
  · intro _
    refine ⟨rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩
    intro u' v' hU hV
    have hUEq := Option.some.inj hU
    have hVEq := Option.some.inj hV
    subst hUEq
    subst hVEq
    intro j hMask
    rcases j with ⟨jv, hlt⟩
    match jv with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 =>
      rw [xorParity_discover_2] at hMask
      cases hMask

private theorem xorParity_drop_0_unsound (mask : Fin 3 → Bool)
    (hDrop0 : mask ⟨0, by decide⟩ = false) :
    ¬ SufficientFeatureMask xorParityWorld mask := by
  intro hSuff
  have hOnly : DiffersOnlyAt ⟨0, by decide⟩ (vec3 0 0 0) (vec3 1 0 0) := by
    intro i hNe
    rcases i with ⟨iv, hlt⟩
    match iv with
    | 0 => exact False.elim (hNe rfl)
    | 1 => rfl
    | 2 => rfl
  have hWit : HasSensitivityWitness xorParityWorld ⟨0, by decide⟩ :=
    HasSensitivityWitness.goalDiff ⟨0, by decide⟩ (vec3 0 0 0) (vec3 1 0 0) hOnly (by decide)
  have hTrue := sensitivity_necessity xorParityWorld mask hSuff ⟨0, by decide⟩ hWit
  rw [hDrop0] at hTrue
  cases hTrue

private theorem xorParity_drop_1_unsound (mask : Fin 3 → Bool)
    (hDrop1 : mask ⟨1, by decide⟩ = false) :
    ¬ SufficientFeatureMask xorParityWorld mask := by
  intro hSuff
  have hOnly : DiffersOnlyAt ⟨1, by decide⟩ (vec3 0 0 0) (vec3 0 1 0) := by
    intro i hNe
    rcases i with ⟨iv, hlt⟩
    match iv with
    | 0 => rfl
    | 1 => exact False.elim (hNe rfl)
    | 2 => rfl
  have hWit : HasSensitivityWitness xorParityWorld ⟨1, by decide⟩ :=
    HasSensitivityWitness.goalDiff ⟨1, by decide⟩ (vec3 0 0 0) (vec3 0 1 0) hOnly (by decide)
  have hTrue := sensitivity_necessity xorParityWorld mask hSuff ⟨1, by decide⟩ hWit
  rw [hDrop1] at hTrue
  cases hTrue

/-!
## 6. Headline Theorem (`relevant_feature_projection_is_exact_sound_quotient`)
-/

/-- **Theorem (`relevant_feature_projection_is_exact_sound_quotient`)**:
    Scale-invariant constructive closure of autonomous raw-stream feature discovery and
    exact quotient lifting:
    1. *Meta-to-Object Quotient Compression (`SpaceCompression` Bridge)*: Any
       `SufficientFeatureMask` on any `DetProblem (RawVec m) A` (including the terminal
       mask `solMeta.target` of any meta-level `Solution` to `featureMaskProblem`) induces
       a constructive `SpaceCompression` quotient whose lifted solutions
       (`liftAbstractSolution`) solve `W` with exact preserved action sequence, length,
       `ActionPath.execCost`, `detExecCost`, and `execActions` endpoint.
    2. *Sensitivity Necessity (Exact Minimal Lower Bound)*: Every channel `j` carrying an
       inductive `HasSensitivityWitness W j` (including every channel flagged by
       `discoverMaskFromPairs` on goal-contrast pairs) MUST satisfy `mask j = true` in
       EVERY `SufficientFeatureMask W mask`.
    3. *Exponential Distractor Collapse & Meta-Problem Solution*: On
       `distractorUnlockWorld r d` (`d ≥ 1`), `prefixMaskActions r d` executes on
       `featureMaskProblem (r + d) (distractorMaskGoal r d)` from `fun _ => false` to
       `relevantPrefixMask r d` in exact `r` steps (`detExecCost = r`) reaching
       `distractorMaskGoal = true`, `relevantPrefixMask r d` is sufficient and minimal on
       all `r` relevant channels, all `2 ^ (r + d)` Boolean raw states project into an
       image of size `2 ^ r`, and `2 ^ r < 2 ^ (r + d)`.
    4. *Negative-Control Parity/XOR Interaction & Shortest Meta-Solution*: On 3-channel
       `xorParityWorld`, all four single-bit marginals are exact 50/50 (`1` out of `2`),
       `featureMaskProblem 3 xorMaskGoal` has `HasGap` and zero 1-channel solutions,
       `[0, 1]` executes to `discoverMaskFromPairs 3 xorContrastPairs` (`[true, true, false]`)
       solving `featureMaskProblem 3 xorMaskGoal`, that mask satisfies
       `SufficientFeatureMask xorParityWorld`, and dropping either `b0` or `b1` strictly
       refutes `SufficientFeatureMask`. -/
theorem relevant_feature_projection_is_exact_sound_quotient :
    (∀ {m : Nat} {A : Type} (W : DetProblem (RawVec m) A) (mask : Fin m → Bool)
        (hSuff : SufficientFeatureMask W mask)
        (solAbs : Solution (projectedProblem W mask).toProblem),
      let C := featureSpaceCompression W mask hSuff
      let solConc := liftAbstractSolution C rfl solAbs
      solConc.path.actions = solAbs.path.actions ∧
      solConc.path.length = solAbs.path.length ∧
      solConc.path.execCost = solAbs.path.execCost ∧
      detExecCost W.graph W.current solConc.path.actions =
        detExecCost (projectedProblem W mask).graph (projectedProblem W mask).current solAbs.path.actions ∧
      execActions W.graph W.current solConc.path.actions = some solConc.target ∧
      W.desired solConc.target = true) ∧
    ((∀ {m : Nat} {A : Type} (W : DetProblem (RawVec m) A) (mask : Fin m → Bool),
        SufficientFeatureMask W mask →
        ∀ j : Fin m, HasSensitivityWitness W j → mask j = true) ∧
      (∀ {m : Nat} {A : Type} (W : DetProblem (RawVec m) A)
          (pairs : List (RawVec m × RawVec m)),
        (∀ p ∈ pairs, W.desired p.1 ≠ W.desired p.2) →
        ∀ j : Fin m, discoverMaskFromPairs m pairs j = true →
          HasSensitivityWitness W j)) ∧
    (∀ (r d : Nat), 1 ≤ d →
      (∀ mask : Fin (r + d) → Bool,
        distractorMaskGoal r d mask = true ↔
          SufficientFeatureMask (distractorUnlockWorld r d) mask) ∧
      execActions (featureMaskProblem (r + d) (distractorMaskGoal r d)).graph
        (featureMaskProblem (r + d) (distractorMaskGoal r d)).current
        (prefixMaskActions r d) = some (relevantPrefixMask r d) ∧
      detExecCost (featureMaskProblem (r + d) (distractorMaskGoal r d)).graph
        (featureMaskProblem (r + d) (distractorMaskGoal r d)).current
        (prefixMaskActions r d) = r ∧
      (featureMaskProblem (r + d) (distractorMaskGoal r d)).desired (relevantPrefixMask r d) = true ∧
      SufficientFeatureMask (distractorUnlockWorld r d) (relevantPrefixMask r d) ∧
      (∀ j : Fin (r + d), j.val < r → HasSensitivityWitness (distractorUnlockWorld r d) j) ∧
      (boolVectors (r + d)).Nodup ∧
      (boolVectors (r + d)).length = 2 ^ (r + d) ∧
      (projectedBoolImage r d).length = 2 ^ r ∧
      (∀ u : RawVec (r + d), IsBoolVec u →
        projectMask (relevantPrefixMask r d) u ∈ projectedBoolImage r d) ∧
      2 ^ r < 2 ^ (r + d)) ∧
    ((xorMarginalGoalCount ⟨0, by decide⟩ 0 = 1 ∧
      xorMarginalGoalCount ⟨0, by decide⟩ 1 = 1 ∧
      xorMarginalGoalCount ⟨1, by decide⟩ 0 = 1 ∧
      xorMarginalGoalCount ⟨1, by decide⟩ 1 = 1) ∧
      HasGap (featureMaskProblem 3 xorMaskGoal).toProblem ∧
      (∀ a : Fin 3, xorMaskGoal (addMaskChannel (fun _ => false) a) = false) ∧
      execActions (featureMaskProblem 3 xorMaskGoal).graph
        (featureMaskProblem 3 xorMaskGoal).current
        [⟨0, by decide⟩, ⟨1, by decide⟩] = some (discoverMaskFromPairs 3 xorContrastPairs) ∧
      (featureMaskProblem 3 xorMaskGoal).desired (discoverMaskFromPairs 3 xorContrastPairs) = true ∧
      discoverMaskFromPairs 3 xorContrastPairs ⟨0, by decide⟩ = true ∧
      discoverMaskFromPairs 3 xorContrastPairs ⟨1, by decide⟩ = true ∧
      discoverMaskFromPairs 3 xorContrastPairs ⟨2, by decide⟩ = false ∧
      SufficientFeatureMask xorParityWorld (discoverMaskFromPairs 3 xorContrastPairs) ∧
      (∀ mask : Fin 3 → Bool, mask ⟨0, by decide⟩ = false → ¬ SufficientFeatureMask xorParityWorld mask) ∧
      (∀ mask : Fin 3 → Bool, mask ⟨1, by decide⟩ = false → ¬ SufficientFeatureMask xorParityWorld mask)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro m A W mask hSuff solAbs
    dsimp only [liftAbstractSolution, DetProblem.toProblem]
    have hPres := liftFeaturePath_preserves W mask hSuff solAbs.path W.current rfl
    have hCostConc :
        detExecCost W.graph W.current
          (liftAbstractPath (featureSpaceCompression W mask hSuff) solAbs.path W.current rfl).2.1.actions =
        (liftAbstractPath (featureSpaceCompression W mask hSuff) solAbs.path W.current rfl).2.1.execCost :=
      detExecCost_of_actionPath W.graph
        (liftAbstractPath (featureSpaceCompression W mask hSuff) solAbs.path W.current rfl).2.1
    have hCostAbs :
        detExecCost (projectedProblem W mask).graph (projectedProblem W mask).current solAbs.path.actions =
        solAbs.path.execCost :=
      detExecCost_of_actionPath (projectedProblem W mask).graph solAbs.path
    refine ⟨hPres.1, hPres.2.1, hPres.2.2, ?_, ?_, ?_⟩
    · exact hCostConc.trans (hPres.2.2.trans hCostAbs.symm)
    · exact execActions_of_actionPath W.graph
        (liftAbstractPath (featureSpaceCompression W mask hSuff) solAbs.path W.current rfl).2.1
    · exact (featureSpaceCompression W mask hSuff).goalSound _
        ((liftAbstractPath (featureSpaceCompression W mask hSuff) solAbs.path W.current rfl).2.2.down.symm ▸
          solAbs.reachesDesired)
  · intro m A W mask hSuff j hWit
    exact sensitivity_necessity W mask hSuff j hWit
  · intro m A W pairs hPairsGoal j hFlag
    exact discoverMaskFromPairs_goal_sound W pairs hPairsGoal j hFlag
  · intro r d hd
    have hMeta := prefixMaskActions_exec_and_cost r d
    have hGoal : distractorMaskGoal r d (relevantPrefixMask r d) = true :=
      (distractorMaskGoal_iff_sufficient r d (relevantPrefixMask r d)).2
        (distractorUnlockWorld_sufficient r d)
    exact ⟨distractorMaskGoal_iff_sufficient r d,
      hMeta.1,
      hMeta.2,
      hGoal,
      distractorUnlockWorld_sufficient r d,
      distractorUnlockWorld_relevant_sensitive r d,
      boolVectors_nodup (r + d),
      boolVectors_length (r + d),
      projectedBoolImage_length r d,
      projectMask_mem_projectedBoolImage r d,
      pow2_strict_collapse r d hd⟩
  · exact ⟨⟨by decide, by decide, by decide, by decide⟩,
      xorMaskGoal_empty_false,
      xorMaskGoal_singleton_false,
      xorMask_twoStep_exec,
      xorMaskGoal_discovered_true,
      xorParity_discover_0,
      xorParity_discover_1,
      xorParity_discover_2,
      xorParity_discovered_sufficient,
      xorParity_drop_0_unsound,
      xorParity_drop_1_unsound⟩

end Link
