import Link.RawStreamFactDiscovery
import Link.NoisySensorRecovery
import Link.LawvereQuasimetric

/-!
# Link.NoisyJointRepresentationStability: Non-Axis-Aligned Relational Concept Discovery & Joint Noisy-Stream Quotient Stability

This module proves Theorem 38 (`Link.noisy_joint_representation_and_relational_quotient_sound`),
uniting two structural extensions of Link Theory (Open Problems 1 and 5):

1. **Non-Axis-Aligned Relational / `GF(2)` Parity Concept Discovery & Concrete-Graph `1`-Lipschitz
   Quasimetric Lifting (Open Problem 1)**:
   - Formalizes `GF(2)` linear parity projection maps `LinearParityProj m r := Fin r → Fin m → Bool`
     evaluating `r` linear parity features `∑_{j ∈ S_i} x_j mod 2` over raw `m`-channel vectors
     `RawVec m`, strictly generalizing axis-aligned single-coordinate channel masks
     (`RawStreamFactDiscovery`).
   - Proves that every `SufficientRelationalQuotient W P rep` induces a constructive
     `Link.SpaceCompression` quotient `relationalQuotientProblem W P rep` whose lifted solutions
     (`liftAbstractSolution`) solve `W` with exact preserved `actions`, `length`, `execCost`,
     `detExecCost`, `execActions`, and verified goal satisfaction.
   - Proves that any quotient potential `Φ : RawBoolVec r → Nat` verified to be `1`-Lipschitz
     across quotient transitions and zero on goal classes satisfies genuine concrete-graph
     `1`-Lipschitz inequalities on `W` (for every concrete single step `W.graph.next u a = some v`,
     `(potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v) ≤ W.graph.cost u a`,
     and for every concrete `ActionPath W.toProblem.graph u v`,
     `(potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v) ≤ p.execCost`),
     implying admissibility `Φ (projectLinearParity P s) ≤ p.execCost` on every concrete path to a goal.
   - Constructs the parameterized `m`-channel entangled relational world
     `entangledParityWorld m hm` (`m ≥ 3`) whose true causal state is the 3-channel parity
     invariant `x_0 ⊕ x_1 ⊕ x_2` hidden among `m - 3` cycling distractor channels:
     - *Axis-Aligned Mask Impossibility & Explicit `≥ 8` Lower Bound*: EVERY axis-aligned
       coordinate mask missing any of the 3 entangled channels `{0, 1, 2}` fails
       `SufficientFeatureMask`, and EVERY sufficient axis-aligned mask preserves an explicit
       8-element duplicate-free projected Boolean cube `(entangledCube8 m hm).map (projectMask mask)`.
     - *Exact Relational Collapse & Concrete-Graph Quasimetric Lifting*: the single-row `GF(2)`
       parity projection `entangledParityProj m hm` collapses all `2 ^ m` raw Boolean states to `2`
       relational classes (`allBoolVec1`, with `2 < 8 ≤ 2 ^ m`), satisfies
       `SufficientRelationalQuotient`, lifts the 1-step quotient solution `[true]` to an exact
       concrete solution on `entangledParityWorld`, and supports the exact `1`-Lipschitz admissible
       Lawvere quasimetric potential `entangledQuotientPotential`.

2. **Joint Noisy-Stream Quotient & Minimax Planning Stability (Open Problem 5)**:
   - Formalizes online quotient observation streams over a finite `M`-class deterministic
     quotient system `QuotientSystem M A` whose true classes `z : Fin M` are transmitted through
     a redundant observation channel with `CodebookWellSeparated e n codebook` (`d_H ≥ 2 * e + 1`)
     and corrupted by up to `e` arbitrary (including bursty or correlated adversarial) bit flips
     per step across ANY finite horizon `H`.
   - Proves that the Hamming-margin + Spohn glitch-ranked shielded online learner
     (`runShieldedLearner`) produces across ANY horizon `H`:
     - `0` false CEGAR quotient splits (`falseSplits = 0`) and `0` false Spohn shift resets,
     - strictly bounded learned quotient cardinality (`learnedClasses.Nodup` and
       `learnedClasses.length ≤ M`, zero blowup in `H`),
     - exact transition fidelity (`∀ (z, a, z') ∈ learnedTable, z' = sys.trans z a`),
     - exact execution-cost fidelity on every trace (every solution verified on the shielded
       learned subgraph lifts to a true `Solution` on `sys` with identical actions, length,
       execution cost, and `executionCostDiscrepancy = 0`), AND
     - under coverage-complete traces (`TraceCoversAllEdges trace`), exact transition-graph
       equality `(learnedQuotientGraph sys stEnd).next = sys.toDetGraph.next`, bidirectional
       solution preservation, and true `0` minimax optimality gap (every cost-minimal solution on
       the learned quotient is cost-minimal across all solutions on `sys`).
   - Proves the sharp `e + 1` breakdown converse on the 2-class 3-bit repetition channel
     (`e = 1`, `d_H = 3`): an `e + 1 = 2`-bit corruption causes an exceeded-margin / unshielded
     CEGAR learner to trigger a spurious split (`falseSplits = 1 > 0`), expand its quotient size
     strictly past `M` (`3 > 2`), and incur strictly positive planning error (`1 > 0`) by
     accepting an invalid empty plan from non-goal true state `0`.

3. **Fail-Closed Negative Controls**:
   - Under-separated 2-bit codebook (`d_H = 2 < 2 * 1 + 1`) strictly refutes
     `CodebookWellSeparated 1 2` and fails closed to `none` on single-bit midpoint corruption.
   - Insufficient relational parity projection omitting entangled channel `2` strictly refutes
     `SufficientRelationalQuotient` on `entangledParityWorld m hm` for every `m ≥ 3`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Proves exact constructive quotient lifting (`SpaceCompression` + `liftAbstractSolution`) and
  genuine concrete-graph `1`-Lipschitz Lawvere quasimetric step, path, and goal-admissibility
  bounds for `GF(2)` linear parity projections over finite raw discrete channel streams `RawVec m`.
- Proves parameterized axis-aligned mask impossibility, an explicit `8`-element duplicate-free
  axis-aligned projected Boolean image lower bound, and `2 ^ m → 2` relational collapse on
  `entangledParityWorld m hm` for all `m ≥ 3`.
- Proves horizon-independent `0`-false-split, `≤ M` quotient cardinality, exact transition
  soundness, subgraph execution-cost fidelity on arbitrary traces, and coverage-complete
  bidirectional exact optimality (`0` minimax optimality gap) for shielded online quotient
  learning under arbitrary adversarial `≤ e`-bit per-step channel corruptions on any
  `CodebookWellSeparated e n codebook`, together with a sharp `e + 1` breakdown witness and
  fail-closed negative controls.

Does not prove:
- Autonomous `GF(2)` nullspace discovery, Bellman-Ford potential induction, and exact active
  query metering (`O(|Z| * |A|)` per relaxation sweep, `≤ |Z| ^ 2 * |A|` total) are verified in
  the pure-discrete TypeScript verification lab (`code/base/noisy-joint-representation.ts` and
  `test/verify/noisy-joint-representation.ts`) rather than formalized as Lean discovery algorithms.
- `learnedQuotientProblem` uses known `sys.cost` and `sys.desired` on decoded classes while
  learning the deterministic transition table from the noisy observation stream.
- Per-step bounded adversarial `≤ e` bit flips differ from unbounded stochastic error-rate `eta`
  channels where `> e` simultaneous flips occur with positive probability; probabilistic i.i.d.
  channel capacity, soft-decision continuous decoding, and stochastic regret bounds lie outside
  Link Theory's strictly discrete deterministic model.
- General nonlinear algebraic, polynomial, or continuous coordinate transformations beyond
  finite `GF(2)` linear parity projections over discrete vectors.
- Recovery from uncoded sensors lacking `d_H ≥ 2 * e + 1` separation or sustained per-step
  corruptions exceeding `e` bits (which the sharp `e + 1` converse proves break stability).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Non-Axis-Aligned `GF(2)` Linear Parity Projections & Constructive `SpaceCompression`
-/

/-- Finite `r`-dimensional Boolean vector carrier for discovered relational quotient states. -/
abbrev RawBoolVec (r : Nat) : Type := Fin r → Bool

/-- Linear `GF(2)` parity projection matrix mapping `m` raw channels into `r` parity features:
    row `i : Fin r` selects the subset `{ j : Fin m | P i j = true }` summed modulo `2`. -/
abbrev LinearParityProj (m r : Nat) : Type := Fin r → Fin m → Bool

/-- Exact `GF(2)` parity inner product of a Boolean row support with a raw channel vector
    (reducing each channel value modulo `2`). -/
def evalParityRow {m : Nat} (row : Fin m → Bool) (u : RawVec m) : Bool :=
  (List.finRange m).foldl
    (fun acc j => if row j then xor acc (decide (u j % 2 = 1)) else acc)
    false

/-- Project an `m`-channel raw vector through an `r × m` `GF(2)` linear parity projection. -/
def projectLinearParity {m r : Nat} (P : LinearParityProj m r) (u : RawVec m) : RawBoolVec r :=
  fun i => evalParityRow (P i) u

/-- A `GF(2)` linear parity projection `P` together with a right-inverse canonical representative
    section `rep` forms a sufficient relational quotient of `W` iff:
    1. `projectLinearParity P (rep z) = z` for every quotient class `z`, and
    2. raw states sharing the same parity projection share identical goal labels, action costs,
       transition availability, and projected successor classes. -/
def SufficientRelationalQuotient {m r : Nat} {A : Type}
    (W : DetProblem (RawVec m) A)
    (P : LinearParityProj m r)
    (rep : RawBoolVec r → RawVec m) : Prop :=
  (∀ z : RawBoolVec r, projectLinearParity P (rep z) = z) ∧
  (∀ u v : RawVec m, projectLinearParity P u = projectLinearParity P v →
    W.desired u = W.desired v ∧
    ∀ a : A,
      W.graph.cost u a = W.graph.cost v a ∧
      (W.graph.next u a = none ↔ W.graph.next v a = none) ∧
      (∀ u' v' : RawVec m,
        W.graph.next u a = some u' →
        W.graph.next v a = some v' →
        projectLinearParity P u' = projectLinearParity P v'))

/-- Deterministic action graph on the discovered relational parity quotient `RawBoolVec r`. -/
def relationalQuotientGraph {m r : Nat} {A : Type}
    (G : DetGraph (RawVec m) A)
    (P : LinearParityProj m r)
    (rep : RawBoolVec r → RawVec m) : DetGraph (RawBoolVec r) A where
  next z a :=
    match G.next (rep z) a with
    | none => none
    | some s' => some (projectLinearParity P s')
  cost z a := G.cost (rep z) a

/-- Deterministic problem on the discovered relational parity quotient `RawBoolVec r`. -/
def relationalQuotientProblem {m r : Nat} {A : Type}
    (W : DetProblem (RawVec m) A)
    (P : LinearParityProj m r)
    (rep : RawBoolVec r → RawVec m) : DetProblem (RawBoolVec r) A where
  graph := relationalQuotientGraph W.graph P rep
  current := projectLinearParity P W.current
  desired z := W.desired (rep z)

/-- Constructive `Link.SpaceCompression` induced by any `SufficientRelationalQuotient`. -/
def relationalSpaceCompression {m r : Nat} {A : Type}
    (W : DetProblem (RawVec m) A)
    (P : LinearParityProj m r)
    (rep : RawBoolVec r → RawVec m)
    (hSuff : SufficientRelationalQuotient W P rep) :
    SpaceCompression W.toProblem.graph (relationalQuotientProblem W P rep).toProblem.graph
      W.toProblem.desired (relationalQuotientProblem W P rep).toProblem.desired where
  project := projectLinearParity P
  goalSound s hDesAbs := by
    have hProjRep : projectLinearParity P (rep (projectLinearParity P s)) = projectLinearParity P s :=
      hSuff.1 (projectLinearParity P s)
    have hEq := (hSuff.2 (rep (projectLinearParity P s)) s hProjRep).1
    exact hEq.symm.trans hDesAbs
  liftStep s a zMid hStep :=
    match hNextS : W.graph.next s a with
    | none =>
      False.elim (by
        have hProjRep : projectLinearParity P s = projectLinearParity P (rep (projectLinearParity P s)) :=
          (hSuff.1 (projectLinearParity P s)).symm
        have hRel := (hSuff.2 s (rep (projectLinearParity P s)) hProjRep).2 a
        have hRepNone : W.graph.next (rep (projectLinearParity P s)) a = none := hRel.2.1.1 hNextS
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, relationalQuotientProblem,
          relationalQuotientGraph] at hStep
        rw [hRepNone] at hStep
        cases hStep)
    | some s' =>
      ⟨s', .cons a hNextS (.nil s'), ⟨by
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, relationalQuotientProblem,
          relationalQuotientGraph] at hStep
        cases hNextRep : W.graph.next (rep (projectLinearParity P s)) a with
        | none =>
          rw [hNextRep] at hStep
          cases hStep
        | some r' =>
          rw [hNextRep] at hStep
          have hMidEq : projectLinearParity P r' = zMid := Option.some.inj hStep
          have hProjRep : projectLinearParity P s = projectLinearParity P (rep (projectLinearParity P s)) :=
            (hSuff.1 (projectLinearParity P s)).symm
          have hRel := (hSuff.2 s (rep (projectLinearParity P s)) hProjRep).2 a
          exact (hRel.2.2 s' r' hNextS hNextRep).trans hMidEq⟩⟩

private theorem detExecCost_of_actionPath_local {S A : Type} (G : DetGraph S A) :
    ∀ {u v : S} (p : ActionPath G.toActionGraph u v),
      detExecCost G u p.actions = p.execCost
  | _, _, .nil _ => rfl
  | u, _, .cons a hStep rest => by
    show (match G.next u a with | none => 0 | some s' => G.cost u a + detExecCost G s' rest.actions) =
      G.cost u a + rest.execCost
    have hNext : G.next u a = some _ := hStep
    rw [hNext]
    dsimp only
    rw [detExecCost_of_actionPath_local G rest]

private theorem execActions_of_actionPath_local {S A : Type} (G : DetGraph S A) :
    ∀ {u v : S} (p : ActionPath G.toActionGraph u v),
      execActions G u p.actions = some v
  | _, _, .nil _ => rfl
  | u, _, .cons a hStep rest => by
    show (match G.next u a with | none => none | some s' => execActions G s' rest.actions) = some _
    have hNext : G.next u a = some _ := hStep
    rw [hNext]
    exact execActions_of_actionPath_local G rest

private theorem liftRelationalPath_preserves {m r : Nat} {A : Type}
    (W : DetProblem (RawVec m) A)
    (P : LinearParityProj m r)
    (rep : RawBoolVec r → RawVec m)
    (hSuff : SufficientRelationalQuotient W P rep) :
    ∀ {z1 z2 : RawBoolVec r}
      (p : ActionPath (relationalQuotientProblem W P rep).toProblem.graph z1 z2)
      (s : RawVec m) (hProj : projectLinearParity P s = z1),
      let lifted := liftAbstractPath (relationalSpaceCompression W P rep hSuff) p s hProj
      lifted.2.1.actions = p.actions ∧
      lifted.2.1.length = p.length ∧
      lifted.2.1.execCost = p.execCost
  | _, _, .nil _, _, _ => ⟨rfl, rfl, rfl⟩
  | z1, z2, .cons (v := zMid) a hStep rest, s, hProj => by
    dsimp only [liftAbstractPath]
    let hStep' : (relationalQuotientProblem W P rep).toProblem.graph.step
        (projectLinearParity P s) a zMid := hProj.symm ▸ hStep
    cases hNextS : W.graph.next s a with
    | none =>
      exfalso
      have hStepCopy := hStep'
      dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, relationalQuotientProblem,
        relationalQuotientGraph] at hStepCopy
      have hProjRep : projectLinearParity P s = projectLinearParity P (rep (projectLinearParity P s)) :=
        (hSuff.1 (projectLinearParity P s)).symm
      have hRel := (hSuff.2 s (rep (projectLinearParity P s)) hProjRep).2 a
      have hRepNone : W.graph.next (rep (projectLinearParity P s)) a = none := hRel.2.1.1 hNextS
      rw [hRepNone] at hStepCopy
      cases hStepCopy
    | some sMid =>
      have hMid : projectLinearParity P sMid = zMid := by
        have hStepCopy := hStep'
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, relationalQuotientProblem,
          relationalQuotientGraph] at hStepCopy
        cases hNextRep : W.graph.next (rep (projectLinearParity P s)) a with
        | none =>
          rw [hNextRep] at hStepCopy
          cases hStepCopy
        | some r' =>
          rw [hNextRep] at hStepCopy
          have hMidEq : projectLinearParity P r' = zMid := Option.some.inj hStepCopy
          have hProjRep : projectLinearParity P s = projectLinearParity P (rep (projectLinearParity P s)) :=
            (hSuff.1 (projectLinearParity P s)).symm
          have hRel := (hSuff.2 s (rep (projectLinearParity P s)) hProjRep).2 a
          exact (hRel.2.2 sMid r' hNextS hNextRep).trans hMidEq
      have hLiftEq :
          (relationalSpaceCompression W P rep hSuff).liftStep s a zMid hStep' =
            ⟨sMid, .cons a hNextS (.nil sMid), ⟨hMid⟩⟩ := by
        dsimp only [relationalSpaceCompression]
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
        (let x := (relationalSpaceCompression W P rep hSuff).liftStep s a zMid hStep'
         let y := liftAbstractPath (relationalSpaceCompression W P rep hSuff) rest x.1 x.2.2.down
         (x.2.1.append y.2.1).actions = a :: rest.actions ∧
         (x.2.1.append y.2.1).length = rest.length + 1 ∧
         (x.2.1.append y.2.1).execCost =
           (relationalQuotientGraph W.graph P rep).cost z1 a + rest.execCost)
      rw [hLiftEq]
      dsimp only [ActionPath.append, ActionPath.actions, ActionPath.length, ActionPath.execCost]
      have ih := liftRelationalPath_preserves W P rep hSuff rest sMid hMid
      have hCostEq : W.toProblem.graph.cost s a = (relationalQuotientGraph W.graph P rep).cost z1 a := by
        dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, relationalQuotientGraph]
        rw [← hProj]
        have hProjRep : projectLinearParity P s = projectLinearParity P (rep (projectLinearParity P s)) :=
          (hSuff.1 (projectLinearParity P s)).symm
        exact ((hSuff.2 s (rep (projectLinearParity P s)) hProjRep).2 a).1
      exact ⟨congrArg (a :: ·) ih.1, congrArg (· + 1) ih.2.1,
        (congrArg (· + _) hCostEq).trans (congrArg (_ + ·) ih.2.2)⟩

/-!
## 2. Joint `1`-Lipschitz Lawvere Quasimetric Induction on Discovered Quotients
-/

/-- A quotient potential `Φ : Z → Nat` is `1`-Lipschitz and goal-anchored on a deterministic
    quotient problem `Q` iff `Φ z = 0` on every desired class and `Φ z ≤ Q.graph.cost z a + Φ z'`
    across every valid quotient transition `Q.graph.next z a = some z'`. -/
def IsOneLipschitzQuotientPotential {Z A : Type} (Q : DetProblem Z A) (Φ : Z → Nat) : Prop :=
  (∀ z : Z, Q.desired z = true → Φ z = 0) ∧
  (∀ z z' : Z, ∀ a : A, Q.graph.next z a = some z' → Φ z ≤ Q.graph.cost z a + Φ z')

/-- Lawvere directed quasimetric space induced by a backward-to-goal potential `Φ : S → Nat`:
    `dist u v = Cost.finite (Φ u - Φ v)`. -/
def potentialLawvereSpace {S : Type} (Φ : S → Nat) : LawvereSpace S where
  dist u v := Cost.finite (Φ u - Φ v)
  zero_self x := by
    rw [Nat.sub_self]
  triangle x y z := by
    show Φ x - Φ z ≤ (Φ x - Φ y) + (Φ y - Φ z)
    omega

private theorem relational_potential_concrete_lipschitz_and_admissible {m r : Nat} {A : Type}
    (W : DetProblem (RawVec m) A)
    (P : LinearParityProj m r)
    (rep : RawBoolVec r → RawVec m)
    (hSuff : SufficientRelationalQuotient W P rep)
    (Φ : RawBoolVec r → Nat)
    (hPot : IsOneLipschitzQuotientPotential (relationalQuotientProblem W P rep) Φ) :
    (∀ (u v : RawVec m) (a : A),
      W.graph.next u a = some v →
      Cost.le
        ((potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v))
        (Cost.finite (W.graph.cost u a))) ∧
    (∀ {u v : RawVec m} (p : ActionPath W.toProblem.graph u v),
      Cost.le
        ((potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v))
        (Cost.finite p.execCost)) ∧
    (∀ {s t : RawVec m} (p : ActionPath W.toProblem.graph s t),
      W.desired t = true →
      Φ (projectLinearParity P s) ≤ p.execCost) := by
  have hStepBound :
      ∀ (u v : RawVec m) (a : A),
        W.graph.next u a = some v →
        Φ (projectLinearParity P u) ≤ W.graph.cost u a + Φ (projectLinearParity P v) := by
    intro u v a hStepEq
    have hProjRep :
        projectLinearParity P u = projectLinearParity P (rep (projectLinearParity P u)) :=
      (hSuff.1 (projectLinearParity P u)).symm
    have hRel := (hSuff.2 u (rep (projectLinearParity P u)) hProjRep).2 a
    cases hRepNext : W.graph.next (rep (projectLinearParity P u)) a with
    | none =>
      have hUNone : W.graph.next u a = none := hRel.2.1.2 hRepNext
      rw [hUNone] at hStepEq
      cases hStepEq
    | some r' =>
      have hProjNext : projectLinearParity P v = projectLinearParity P r' :=
        hRel.2.2 v r' hStepEq hRepNext
      have hQNext :
          (relationalQuotientProblem W P rep).graph.next (projectLinearParity P u) a =
            some (projectLinearParity P v) := by
        dsimp only [relationalQuotientProblem, relationalQuotientGraph]
        rw [hRepNext, hProjNext]
      have hLipStep := hPot.2 (projectLinearParity P u) (projectLinearParity P v) a hQNext
      have hCostEq :
          W.graph.cost u a =
            (relationalQuotientProblem W P rep).graph.cost (projectLinearParity P u) a := by
        dsimp only [relationalQuotientProblem, relationalQuotientGraph]
        exact hRel.1
      rw [hCostEq]
      exact hLipStep
  have hPathBound :
      ∀ {u v : RawVec m} (p : ActionPath W.toProblem.graph u v),
        Φ (projectLinearParity P u) ≤ p.execCost + Φ (projectLinearParity P v) := by
    intro u v p
    induction p with
    | nil x =>
      dsimp only [ActionPath.execCost]
      omega
    | @cons x y w a hStep rest ih =>
      have hS := hStepBound x y a hStep
      have hEqCost : (ActionPath.cons a hStep rest).execCost = W.graph.cost x a + rest.execCost := rfl
      rw [hEqCost]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro u v a hNext
    show Φ (projectLinearParity P u) - Φ (projectLinearParity P v) ≤ W.graph.cost u a
    have hS := hStepBound u v a hNext
    omega
  · intro u v p
    show Φ (projectLinearParity P u) - Φ (projectLinearParity P v) ≤ p.execCost
    have hP := hPathBound p
    omega
  · intro s t p hGoal
    have hGoalZ : (relationalQuotientProblem W P rep).desired (projectLinearParity P t) = true := by
      dsimp only [relationalQuotientProblem]
      have hProjRep :
          projectLinearParity P (rep (projectLinearParity P t)) = projectLinearParity P t :=
        hSuff.1 (projectLinearParity P t)
      have hDesEq := (hSuff.2 (rep (projectLinearParity P t)) t hProjRep).1
      exact hDesEq.trans hGoal
    have hZero := hPot.1 (projectLinearParity P t) hGoalZ
    have hBound := hPathBound p
    omega

/-!
## 3. Parameterized Entangled Relational World (`m ≥ 3`): Axis-Aligned Impossibility & Exact Collapse
-/

/-- Exact 3-channel parity invariant `x_0 ⊕ x_1 ⊕ x_2` over an `m`-channel raw vector (`m ≥ 3`). -/
def entangledParity3 (m : Nat) (hm : 3 ≤ m) (u : RawVec m) : Bool :=
  xor (xor (decide (u ⟨0, by omega⟩ % 2 = 1))
           (decide (u ⟨1, by omega⟩ % 2 = 1)))
      (decide (u ⟨2, by omega⟩ % 2 = 1))

/-- Single-row `GF(2)` linear parity projection selecting entangled channels `{0, 1, 2}`. -/
def entangledParityProj (m : Nat) (_hm : 3 ≤ m) : LinearParityProj m 1 :=
  fun _ j => decide (j.val < 3)

/-- Canonical representative section for `entangledParityProj m hm`:
    maps quotient bit `b` to `(if b then 1 else 0, 0, ..., 0)`. -/
def entangledParityRep (m : Nat) (_hm : 3 ≤ m) (z : RawBoolVec 1) : RawVec m :=
  fun j => if j.val = 0 then (if z ⟨0, by decide⟩ then 1 else 0) else 0

/-- Deterministic action graph of the `m`-channel entangled parity world (`m ≥ 3`):
    - action `false` (`mix`): flips channels `0` and `1` simultaneously (preserving `x_0 ⊕ x_1 ⊕ x_2`)
      and cycles all distractor channels `j ≥ 3`;
    - action `true` (`toggle`): flips channels `0`, `1`, and `2` simultaneously (inverting
      `x_0 ⊕ x_1 ⊕ x_2`) and cycles all distractor channels `j ≥ 3`. -/
def entangledParityGraph (m : Nat) (_hm : 3 ≤ m) : DetGraph (RawVec m) Bool where
  next u act :=
    some (fun j =>
      if act then
        (u j + 1) % 2
      else if j.val = 0 || j.val = 1 || 3 ≤ j.val then
        (u j + 1) % 2
      else
        u j)
  cost _ _ := 1

/-- Parameterized `m`-channel entangled relational problem (`m ≥ 3`):
    starts at all-zero vector (parity `false`), desired region is `x_0 ⊕ x_1 ⊕ x_2 = true`. -/
def entangledParityWorld (m : Nat) (hm : 3 ≤ m) : DetProblem (RawVec m) Bool where
  graph := entangledParityGraph m hm
  current := fun _ => 0
  desired u := entangledParity3 m hm u

/-- Exact `1`-Lipschitz quotient potential induced on the 2-class parity quotient. -/
def entangledQuotientPotential (z : RawBoolVec 1) : Nat :=
  if z ⟨0, by decide⟩ then 0 else 1

/-- Complete 2-element list of all quotient classes in `RawBoolVec 1`. -/
def allBoolVec1 : List (RawBoolVec 1) :=
  [fun _ => false, fun _ => true]

private theorem foldl_xor_noop {m : Nat} (row : Fin m → Bool) (u : RawVec m) :
    ∀ (l : List (Fin m)) (init : Bool),
      (∀ j ∈ l, row j = false) →
      l.foldl (fun acc j => if row j then xor acc (decide (u j % 2 = 1)) else acc) init = init
  | [], init, _ => rfl
  | j :: rest, init, hAll => by
    have hHead : row j = false := hAll j (by simp)
    simp only [List.foldl_cons, hHead, Bool.false_eq_true, ↓reduceIte]
    exact foldl_xor_noop row u rest init (fun k hk => hAll k (by simp [hk]))

private theorem finRange_ge3_split (m : Nat) (hm : 3 ≤ m) :
    ∃ tail : List (Fin m),
      List.finRange m = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: ⟨2, by omega⟩ :: tail ∧
      ∀ j ∈ tail, 3 ≤ j.val := by
  have hLen : 3 ≤ (List.finRange m).length := by
    rw [List.length_finRange]
    exact hm
  cases h0 : List.finRange m with
  | nil =>
    rw [h0] at hLen
    cases hLen
  | cons a0 r0 =>
    cases r0 with
    | nil =>
      rw [h0] at hLen
      simp at hLen
    | cons a1 r1 =>
      cases r1 with
      | nil =>
        rw [h0] at hLen
        simp at hLen
      | cons a2 tail =>
        have hGet : ∀ (k : Nat) (hk : k < m), (List.finRange m)[k]'(by rw [List.length_finRange]; exact hk) = ⟨k, hk⟩ := by
          intro k hk
          exact List.getElem_finRange (i := k) (h := by rw [List.length_finRange]; exact hk)
        have ha0 : a0 = ⟨0, by omega⟩ := by
          have h := hGet 0 (by omega)
          simp only [h0, List.getElem_cons_zero] at h
          exact h
        have ha1 : a1 = ⟨1, by omega⟩ := by
          have h := hGet 1 (by omega)
          simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at h
          exact h
        have ha2 : a2 = ⟨2, by omega⟩ := by
          have h := hGet 2 (by omega)
          simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at h
          exact h
        subst ha0; subst ha1; subst ha2
        refine ⟨tail, rfl, ?_⟩
        intro j hj
        rcases List.getElem_of_mem hj with ⟨idx, hIdx, hEq⟩
        have hFullIdx : idx + 3 < m := by
          have hL : (List.finRange m).length = m := List.length_finRange
          rw [h0] at hL
          simp only [List.length_cons] at hL
          omega
        have hElem := hGet (idx + 3) hFullIdx
        simp only [h0, List.getElem_cons_succ] at hElem
        rw [hEq] at hElem
        have hVal := congrArg Fin.val hElem
        dsimp only at hVal
        omega

private theorem evalParityRow_entangled_eq (m : Nat) (hm : 3 ≤ m) (u : RawVec m) :
    evalParityRow (entangledParityProj m hm ⟨0, by decide⟩) u = entangledParity3 m hm u := by
  unfold evalParityRow entangledParity3
  rcases finRange_ge3_split m hm with ⟨tail, hSplit, hTailGe⟩
  rw [hSplit]
  have h0 : entangledParityProj m hm ⟨0, by decide⟩ ⟨0, by omega⟩ = true := rfl
  have h1 : entangledParityProj m hm ⟨0, by decide⟩ ⟨1, by omega⟩ = true := rfl
  have h2 : entangledParityProj m hm ⟨0, by decide⟩ ⟨2, by omega⟩ = true := rfl
  simp only [List.foldl_cons, h0, h1, h2, ↓reduceIte, Bool.false_xor]
  exact foldl_xor_noop (entangledParityProj m hm ⟨0, by decide⟩) u tail _ (fun j hj => by
    unfold entangledParityProj
    have hGe := hTailGe j hj
    exact decide_eq_false (by omega))

private theorem mod2_succ_flip (n : Nat) :
    decide (((n + 1) % 2) % 2 = 1) = !(decide (n % 2 = 1)) := by
  have hMod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hMod with h0 | h1
  · have h1' : ((n + 1) % 2) % 2 = 1 := by omega
    rw [h0, h1']
    decide
  · have h0' : ((n + 1) % 2) % 2 = 0 := by omega
    rw [h1, h0']
    decide

private theorem entangledParity_sufficient (m : Nat) (hm : 3 ≤ m) :
    SufficientRelationalQuotient (entangledParityWorld m hm)
      (entangledParityProj m hm) (entangledParityRep m hm) := by
  constructor
  · intro z
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [projectLinearParity]
    rw [evalParityRow_entangled_eq m hm]
    unfold entangledParity3 entangledParityRep
    cases hz : z ⟨0, by decide⟩ <;> simp
  · intro u v hProj
    have hParEq : entangledParity3 m hm u = entangledParity3 m hm v := by
      have hAt0 := congrFun hProj ⟨0, by decide⟩
      dsimp only [projectLinearParity] at hAt0
      rw [evalParityRow_entangled_eq m hm u, evalParityRow_entangled_eq m hm v] at hAt0
      exact hAt0
    refine ⟨hParEq, ?_⟩
    intro act
    refine ⟨rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩
    intro u' v' hU hV
    have hUEq := Option.some.inj hU
    have hVEq := Option.some.inj hV
    subst hUEq
    subst hVEq
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [projectLinearParity]
    rw [evalParityRow_entangled_eq m hm, evalParityRow_entangled_eq m hm]
    unfold entangledParity3
    cases act with
    | true =>
      simp only [↓reduceIte, mod2_succ_flip]
      have hInv : ∀ a b c : Bool, xor (xor (!a) (!b)) (!c) = !(xor (xor a b) c) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [hInv, hInv]
      exact congrArg (! ·) hParEq
    | false =>
      have hStepVec : ∀ w : RawVec m,
          xor (xor
            (decide ((if false = true then (w ⟨0, by omega⟩ + 1) % 2
                      else if (decide (0 = 0) || decide (0 = 1) || decide (3 ≤ 0)) = true
                           then (w ⟨0, by omega⟩ + 1) % 2 else w ⟨0, by omega⟩) % 2 = 1))
            (decide ((if false = true then (w ⟨1, by omega⟩ + 1) % 2
                      else if (decide (1 = 0) || decide (1 = 1) || decide (3 ≤ 1)) = true
                           then (w ⟨1, by omega⟩ + 1) % 2 else w ⟨1, by omega⟩) % 2 = 1)))
            (decide ((if false = true then (w ⟨2, by omega⟩ + 1) % 2
                      else if (decide (2 = 0) || decide (2 = 1) || decide (3 ≤ 2)) = true
                           then (w ⟨2, by omega⟩ + 1) % 2 else w ⟨2, by omega⟩) % 2 = 1)) =
          entangledParity3 m hm w := by
        intro w
        have h0 : (decide (0 = 0) || decide (0 = 1) || decide (3 ≤ 0)) = true := rfl
        have h1 : (decide (1 = 0) || decide (1 = 1) || decide (3 ≤ 1)) = true := rfl
        have h2 : (decide (2 = 0) || decide (2 = 1) || decide (3 ≤ 2)) = false := rfl
        rw [h0, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, mod2_succ_flip]
        unfold entangledParity3
        cases decide (w ⟨0, by omega⟩ % 2 = 1) <;>
          cases decide (w ⟨1, by omega⟩ % 2 = 1) <;>
          cases decide (w ⟨2, by omega⟩ % 2 = 1) <;> rfl
      exact (hStepVec u).trans (hParEq.trans (hStepVec v).symm)

private theorem entangledParity_axis_aligned_impossibility (m : Nat) (hm : 3 ≤ m)
    (mask : Fin m → Bool) (k : Fin m) (hk : k.val < 3) (hDrop : mask k = false) :
    ¬ SufficientFeatureMask (entangledParityWorld m hm) mask := by
  intro hSuff
  let u : RawVec m := fun _ => 0
  let v : RawVec m := fun j => if j = k then 1 else 0
  have hAgree : MaskAgree mask u v := by
    intro j hMj
    have hNe : j ≠ k := by
      intro hEq
      subst hEq
      rw [hDrop] at hMj
      cases hMj
    show 0 = (if j = k then 1 else 0)
    simp [hNe]
  have hDesEq := (hSuff u v hAgree).1
  have hDesU : (entangledParityWorld m hm).desired u = false := rfl
  have hDesV : (entangledParityWorld m hm).desired v = true := by
    dsimp only [entangledParityWorld, entangledParity3, v]
    have hCases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hCases with hk0 | hk1 | hk2
    · have h0 : (⟨0, by omega⟩ : Fin m) = k := Fin.ext hk0.symm
      have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := fun h => by
        have hv : (1 : Nat) = k.val := congrArg Fin.val h
        omega
      have h2 : (⟨2, by omega⟩ : Fin m) ≠ k := fun h => by
        have hv : (2 : Nat) = k.val := congrArg Fin.val h
        omega
      simp only [h0, h1, h2, ↓reduceIte]
      rfl
    · have h0 : (⟨0, by omega⟩ : Fin m) ≠ k := fun h => by
        have hv : (0 : Nat) = k.val := congrArg Fin.val h
        omega
      have h1 : (⟨1, by omega⟩ : Fin m) = k := Fin.ext hk1.symm
      have h2 : (⟨2, by omega⟩ : Fin m) ≠ k := fun h => by
        have hv : (2 : Nat) = k.val := congrArg Fin.val h
        omega
      simp only [h0, h1, h2, ↓reduceIte]
      rfl
    · have h0 : (⟨0, by omega⟩ : Fin m) ≠ k := fun h => by
        have hv : (0 : Nat) = k.val := congrArg Fin.val h
        omega
      have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := fun h => by
        have hv : (1 : Nat) = k.val := congrArg Fin.val h
        omega
      have h2 : (⟨2, by omega⟩ : Fin m) = k := Fin.ext hk2.symm
      simp only [h0, h1, h2, ↓reduceIte]
      rfl
  rw [hDesU, hDesV] at hDesEq
  cases hDesEq

private theorem entangled_quotient_potential_valid (m : Nat) (hm : 3 ≤ m) :
    IsOneLipschitzQuotientPotential
      (relationalQuotientProblem (entangledParityWorld m hm)
        (entangledParityProj m hm) (entangledParityRep m hm))
      entangledQuotientPotential := by
  constructor
  · intro z hDes
    have hEqZ : z = (fun _ => z ⟨0, by decide⟩) := by
      funext i
      exact congrArg z (Fin.ext (by omega))
    unfold entangledQuotientPotential
    cases hz : z ⟨0, by decide⟩ with
    | true => rfl
    | false =>
      have hZFalse : z = (fun _ => false) := by
        rw [hEqZ, hz]
      rw [hZFalse] at hDes
      cases hDes
  · intro z z' _ _
    show entangledQuotientPotential z ≤ 1 + entangledQuotientPotential z'
    unfold entangledQuotientPotential
    cases hz : z ⟨0, by decide⟩ <;> cases hz' : z' ⟨0, by decide⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem allBoolVec1_complete_and_nodup :
    allBoolVec1.Nodup ∧ allBoolVec1.length = 2 ∧ ∀ z : RawBoolVec 1, z ∈ allBoolVec1 := by
  refine ⟨?_, rfl, ?_⟩
  · unfold allBoolVec1
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩⟩
    intro hMem
    rcases List.mem_singleton.1 hMem with hEq
    have hAt0 := congrFun hEq ⟨0, by decide⟩
    cases hAt0
  · intro z
    unfold allBoolVec1
    cases hz : z ⟨0, by decide⟩ with
    | false =>
      apply List.mem_cons.2
      left
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      exact hz
    | true =>
      apply List.mem_cons.2
      right
      apply List.mem_singleton.2
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      exact hz

private theorem entangled_quotient_one_step_solution (m : Nat) (hm : 3 ≤ m) :
    ∃ solAbs : Solution (relationalQuotientProblem (entangledParityWorld m hm)
        (entangledParityProj m hm) (entangledParityRep m hm)).toProblem,
      solAbs.path.actions = [true] ∧
      solAbs.path.length = 1 ∧
      solAbs.path.execCost = 1 := by
  let Q := relationalQuotientProblem (entangledParityWorld m hm)
    (entangledParityProj m hm) (entangledParityRep m hm)
  have hCurr : Q.current = (fun _ : Fin 1 => false) := by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [Q, relationalQuotientProblem, projectLinearParity, entangledParityWorld]
    rw [evalParityRow_entangled_eq m hm]
    rfl
  have hStep : Q.graph.next Q.current true = some (fun _ : Fin 1 => true) := by
    rw [hCurr]
    dsimp only [Q, relationalQuotientProblem, relationalQuotientGraph, entangledParityWorld,
      entangledParityGraph]
    apply congrArg some
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [projectLinearParity]
    rw [evalParityRow_entangled_eq m hm]
    rfl
  have hDes : Q.desired (fun _ : Fin 1 => true) = true := rfl
  refine ⟨⟨fun _ => true, .cons true hStep (.nil _), hDes⟩, rfl, rfl, rfl⟩

private theorem pow2_ge_eight (m : Nat) (hm : 3 ≤ m) : 8 ≤ 2 ^ m := by
  have h : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  exact h

/-- Raw `m`-channel Boolean vector placing `(b0, b1, b2)` on the three entangled channels
    `{0, 1, 2}` and `0` on all remaining distractor channels. -/
def entangledTripleVec (m : Nat) (_hm : 3 ≤ m) (b0 b1 b2 : Nat) : RawVec m :=
  fun j => if j.val = 0 then b0 else if j.val = 1 then b1 else if j.val = 2 then b2 else 0

/-- Complete 8-element Boolean cube over the three entangled channels `{0, 1, 2}`. -/
def entangledCube8 (m : Nat) (hm : 3 ≤ m) : List (RawVec m) :=
  [ entangledTripleVec m hm 0 0 0
  , entangledTripleVec m hm 0 0 1
  , entangledTripleVec m hm 0 1 0
  , entangledTripleVec m hm 0 1 1
  , entangledTripleVec m hm 1 0 0
  , entangledTripleVec m hm 1 0 1
  , entangledTripleVec m hm 1 1 0
  , entangledTripleVec m hm 1 1 1 ]

private theorem entangledTripleVec_isBoolVec (m : Nat) (hm : 3 ≤ m) (b0 b1 b2 : Nat)
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1) :
    IsBoolVec (entangledTripleVec m hm b0 b1 b2) := by
  intro j
  unfold entangledTripleVec
  cases Nat.decEq j.val 0 with
  | isTrue hEq0 => simp [hEq0, h0]
  | isFalse hNe0 =>
    cases Nat.decEq j.val 1 with
    | isTrue hEq1 => simp [hEq1, h1]
    | isFalse hNe1 =>
      cases Nat.decEq j.val 2 with
      | isTrue hEq2 => simp [hEq2, h2]
      | isFalse hNe2 => simp [hNe0, hNe1, hNe2]

private theorem projectMask_entangledTripleVec_ne (m : Nat) (hm : 3 ≤ m)
    (mask : Fin m → Bool)
    (hM0 : mask ⟨0, by omega⟩ = true)
    (hM1 : mask ⟨1, by omega⟩ = true)
    (hM2 : mask ⟨2, by omega⟩ = true)
    (a0 a1 a2 b0 b1 b2 : Nat)
    (hDiff : a0 ≠ b0 ∨ a1 ≠ b1 ∨ a2 ≠ b2) :
    projectMask mask (entangledTripleVec m hm a0 a1 a2) ≠
      projectMask mask (entangledTripleVec m hm b0 b1 b2) := by
  intro hEq
  rcases hDiff with h0 | h1 | h2
  · have hAt0 := congrFun hEq ⟨0, by omega⟩
    unfold projectMask entangledTripleVec at hAt0
    simp only [hM0, ↓reduceIte] at hAt0
    exact h0 hAt0
  · have hAt1 := congrFun hEq ⟨1, by omega⟩
    unfold projectMask entangledTripleVec at hAt1
    simp only [hM1, ↓reduceIte] at hAt1
    exact h1 hAt1
  · have hAt2 := congrFun hEq ⟨2, by omega⟩
    unfold projectMask entangledTripleVec at hAt2
    simp only [hM2, ↓reduceIte] at hAt2
    exact h2 hAt2

private theorem entangledParity_axis_aligned_eight_distinct (m : Nat) (hm : 3 ≤ m)
    (mask : Fin m → Bool) (hSuff : SufficientFeatureMask (entangledParityWorld m hm) mask) :
    (∀ u ∈ entangledCube8 m hm, IsBoolVec u) ∧
    ((entangledCube8 m hm).map (projectMask mask)).Nodup ∧
    ((entangledCube8 m hm).map (projectMask mask)).length = 8 := by
  have hM0 : mask ⟨0, by omega⟩ = true := by
    cases h : mask ⟨0, by omega⟩ with
    | true => rfl
    | false => exact False.elim (entangledParity_axis_aligned_impossibility m hm mask ⟨0, by omega⟩ (Nat.zero_lt_succ 2) h hSuff)
  have hM1 : mask ⟨1, by omega⟩ = true := by
    cases h : mask ⟨1, by omega⟩ with
    | true => rfl
    | false => exact False.elim (entangledParity_axis_aligned_impossibility m hm mask ⟨1, by omega⟩ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) h hSuff)
  have hM2 : mask ⟨2, by omega⟩ = true := by
    cases h : mask ⟨2, by omega⟩ with
    | true => rfl
    | false => exact False.elim (entangledParity_axis_aligned_impossibility m hm mask ⟨2, by omega⟩ (Nat.lt_succ_self 2) h hSuff)
  have hNe := fun a0 a1 a2 b0 b1 b2 hd =>
    projectMask_entangledTripleVec_ne m hm mask hM0 hM1 hM2 a0 a1 a2 b0 b1 b2 hd
  refine ⟨?_, ?_, rfl⟩
  · intro u hu
    unfold entangledCube8 at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact entangledTripleVec_isBoolVec m hm 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · exact entangledTripleVec_isBoolVec m hm 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    · exact entangledTripleVec_isBoolVec m hm 0 1 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    · exact entangledTripleVec_isBoolVec m hm 0 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    · exact entangledTripleVec_isBoolVec m hm 1 0 0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    · exact entangledTripleVec_isBoolVec m hm 1 0 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    · exact entangledTripleVec_isBoolVec m hm 1 1 0 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    · exact entangledTripleVec_isBoolVec m hm 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  · unfold entangledCube8
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hNe 0 0 0 0 0 1 (by decide), hNe 0 0 0 0 1 0 (by decide), hNe 0 0 0 0 1 1 (by decide),
             hNe 0 0 0 1 0 0 (by decide), hNe 0 0 0 1 0 1 (by decide), hNe 0 0 0 1 1 0 (by decide),
             hNe 0 0 0 1 1 1 (by decide)⟩,
            ⟨hNe 0 0 1 0 1 0 (by decide), hNe 0 0 1 0 1 1 (by decide), hNe 0 0 1 1 0 0 (by decide),
             hNe 0 0 1 1 0 1 (by decide), hNe 0 0 1 1 1 0 (by decide), hNe 0 0 1 1 1 1 (by decide)⟩,
            ⟨hNe 0 1 0 0 1 1 (by decide), hNe 0 1 0 1 0 0 (by decide), hNe 0 1 0 1 0 1 (by decide),
             hNe 0 1 0 1 1 0 (by decide), hNe 0 1 0 1 1 1 (by decide)⟩,
            ⟨hNe 0 1 1 1 0 0 (by decide), hNe 0 1 1 1 0 1 (by decide), hNe 0 1 1 1 1 0 (by decide),
             hNe 0 1 1 1 1 1 (by decide)⟩,
            ⟨hNe 1 0 0 1 0 1 (by decide), hNe 1 0 0 1 1 0 (by decide), hNe 1 0 0 1 1 1 (by decide)⟩,
            ⟨hNe 1 0 1 1 1 0 (by decide), hNe 1 0 1 1 1 1 (by decide)⟩,
            hNe 1 1 0 1 1 1 (by decide)⟩

/-!
## 4. Joint Noisy-Stream Quotient Learning & Horizon-Independent Minimax Planning Stability
-/

/-- Finite deterministic `M`-class quotient dynamical system. -/
structure QuotientSystem (M : Nat) (A : Type) where
  trans : Fin M → A → Fin M
  cost : Fin M → A → Nat
  desired : Fin M → Bool

/-- View a `QuotientSystem M A` as a total `DetGraph (Fin M) A`. -/
def QuotientSystem.toDetGraph {M : Nat} {A : Type} (sys : QuotientSystem M A) :
    DetGraph (Fin M) A where
  next z a := some (sys.trans z a)
  cost z a := sys.cost z a

/-- View a `QuotientSystem M A` starting at `z0` as a `DetProblem (Fin M) A`. -/
def QuotientSystem.toDetProblem {M : Nat} {A : Type} (sys : QuotientSystem M A) (z0 : Fin M) :
    DetProblem (Fin M) A where
  graph := sys.toDetGraph
  current := z0
  desired := sys.desired

/-- One step of an online noisy observation stream emitted from a `QuotientSystem M A`:
    records true underlying `(z, a, z')` together with the corrupted received bit-vectors
    `rxBefore` and `rxAfter`. -/
structure NoisyStreamStep (M : Nat) (A : Type) where
  trueClass : Fin M
  action : A
  nextTrueClass : Fin M
  rxBefore : List Bool
  rxAfter : List Bool

/-- Adversarial bounded-fault stream invariant (zero i.i.d. assumption): at every step of the
    stream, `nextTrueClass = sys.trans trueClass action`, and both received bit-vectors lie
    within Hamming distance `≤ e` of the true classes' codewords in `codebook`. -/
def ValidAdversarialStep {M : Nat} {A : Type} (e n : Nat)
    (codebook : List (Fin M × List Bool)) (sys : QuotientSystem M A)
    (step : NoisyStreamStep M A) : Prop :=
  step.nextTrueClass = sys.trans step.trueClass step.action ∧
  (∃ cwB : List Bool, (step.trueClass, cwB) ∈ codebook ∧
    step.rxBefore.length = n ∧ hammingDist cwB step.rxBefore ≤ e) ∧
  (∃ cwA : List Bool, (step.nextTrueClass, cwA) ∈ codebook ∧
    step.rxAfter.length = n ∧ hammingDist cwA step.rxAfter ≤ e)

/-- Adversarial bounded-fault trace invariant across an arbitrary finite horizon `H = trace.length`. -/
def ValidAdversarialTrace {M : Nat} {A : Type} (e n : Nat)
    (codebook : List (Fin M × List Bool)) (sys : QuotientSystem M A)
    (trace : List (NoisyStreamStep M A)) : Prop :=
  ∀ step ∈ trace, ValidAdversarialStep e n codebook sys step

/-- Spohn `e`-plausible belief set: all codebook entries within Hamming glitch rank `≤ e`. -/
def spohnPlausibleSet {S : Type} (codebook : List (S × List Bool))
    (rx : List Bool) (e : Nat) : List (S × List Bool) :=
  codebook.filter (fun entry =>
    decide (entry.2.length = rx.length ∧ hammingDist entry.2 rx ≤ e))

/-- Lookup a learned deterministic successor `(z, a) ↦ z'` in an association list. -/
def lookupLearnedTrans {M : Nat} {A : Type} [DecidableEq A] :
    List (Fin M × A × Fin M) → Fin M → A → Option (Fin M)
  | [], _, _ => none
  | (z0, a0, z1) :: rest, z, a =>
    if z0 = z ∧ a0 = a then some z1 else lookupLearnedTrans rest z a

/-- Constructive membership test on `List (Fin M)` using `Nat` value equality. -/
def memFinList {M : Nat} (z : Fin M) : List (Fin M) → Bool
  | [] => false
  | y :: ys => decide (y.val = z.val) || memFinList z ys

/-- Insert a class into a duplicate-free list of discovered quotient classes. -/
def insertClassUnique {M : Nat} (z : Fin M) (l : List (Fin M)) : List (Fin M) :=
  if memFinList z l then l else z :: l

/-- State of the Hamming-margin + Spohn-shielded online quotient CEGAR learner. -/
structure ShieldedLearnerState (M : Nat) (A : Type) where
  learnedClasses : List (Fin M)
  learnedTable : List (Fin M × A × Fin M)
  falseSplits : Nat
  spohnShield : SpohnShieldState

/-- Initial empty state of the shielded online quotient learner. -/
def initShieldedLearner (M : Nat) (A : Type) : ShieldedLearnerState M A where
  learnedClasses := []
  learnedTable := []
  falseSplits := 0
  spohnShield := ⟨0, 0⟩

/-- One shielded online quotient update step combining Hamming-margin decoding,
    contradiction/split detection, and the Spohn consecutive-mismatch shield. -/
def shieldedLearnerStep {M : Nat} {A : Type} [DecidableEq A] (e : Nat)
    (codebook : List (Fin M × List Bool))
    (st : ShieldedLearnerState M A)
    (step : NoisyStreamStep M A) : ShieldedLearnerState M A :=
  match decodeBoundedGlitch codebook step.rxBefore e,
        decodeBoundedGlitch codebook step.rxAfter e with
  | some zB, some zA =>
    let classes1 := insertClassUnique zA (insertClassUnique zB st.learnedClasses)
    match lookupLearnedTrans st.learnedTable zB step.action with
    | none =>
      { learnedClasses := classes1
        learnedTable := (zB, step.action, zA) :: st.learnedTable
        falseSplits := st.falseSplits
        spohnShield := spohnShieldStep e st.spohnShield false }
    | some zOld =>
      if zOld = zA then
        { learnedClasses := classes1
          learnedTable := st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      else
        { learnedClasses := classes1
          learnedTable := st.learnedTable
          falseSplits := st.falseSplits + 1
          spohnShield := spohnShieldStep e st.spohnShield true }
  | _, _ =>
    { learnedClasses := st.learnedClasses
      learnedTable := st.learnedTable
      falseSplits := st.falseSplits
      spohnShield := spohnShieldStep e st.spohnShield true }

/-- Fold a finite noisy observation trace of arbitrary horizon `H` through `shieldedLearnerStep`. -/
def runShieldedLearner {M : Nat} {A : Type} [DecidableEq A] (e : Nat)
    (codebook : List (Fin M × List Bool)) :
    ShieldedLearnerState M A → List (NoisyStreamStep M A) → ShieldedLearnerState M A
  | st, [] => st
  | st, step :: rest => runShieldedLearner e codebook (shieldedLearnerStep e codebook st step) rest

/-- Deterministic action graph formed strictly from the shielded learner's transition table. -/
def learnedQuotientGraph {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A)
    (st : ShieldedLearnerState M A) : DetGraph (Fin M) A where
  next z a := lookupLearnedTrans st.learnedTable z a
  cost z a := sys.cost z a

/-- Deterministic problem formed strictly from the shielded learner's discovered transition table. -/
def learnedQuotientProblem {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A)
    (st : ShieldedLearnerState M A)
    (z0 : Fin M) : DetProblem (Fin M) A where
  graph := learnedQuotientGraph sys st
  current := z0
  desired := sys.desired

/-- Constructive first-occurrence erasure on `List (Fin M)` for duplicate-free cardinality bounds. -/
private def eraseFinFirst {M : Nat} (x : Fin M) : List (Fin M) → List (Fin M)
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseFinFirst x ys

private theorem mem_eraseFinFirst_of_ne {M : Nat} {x y : Fin M} :
    ∀ {u : List (Fin M)}, y ≠ x → y ∈ u → y ∈ eraseFinFirst x u
  | [], _, hIn => by cases hIn
  | a :: rest, hNe, hIn => by
    unfold eraseFinFirst
    cases (inferInstance : Decidable (a = x)) with
    | isTrue hAx =>
      subst hAx
      simp only [↓reduceIte]
      rcases List.mem_cons.1 hIn with rfl | hRest
      · exact False.elim (hNe rfl)
      · exact hRest
    | isFalse hAx =>
      simp only [hAx, ↓reduceIte]
      rcases List.mem_cons.1 hIn with rfl | hRest
      · exact List.Mem.head _
      · exact List.Mem.tail a (mem_eraseFinFirst_of_ne hNe hRest)

private theorem eraseFinFirst_length_succ {M : Nat} {x : Fin M} :
    ∀ {u : List (Fin M)}, x ∈ u → (eraseFinFirst x u).length + 1 = u.length
  | [], hIn => by cases hIn
  | a :: rest, hIn => by
    unfold eraseFinFirst
    cases (inferInstance : Decidable (a = x)) with
    | isTrue hAx =>
      simp [hAx]
    | isFalse hAx =>
      simp only [hAx, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.1 hIn with rfl | hRest
      · exact False.elim (hAx rfl)
      · exact congrArg (· + 1) (eraseFinFirst_length_succ hRest)

private theorem nodup_subset_length_le {M : Nat} :
    ∀ (l u : List (Fin M)), l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hNd, hSub => by
    rw [List.nodup_cons] at hNd
    have hXIn : x ∈ u := hSub x (by simp)
    have hLenU : (eraseFinFirst x u).length + 1 = u.length := eraseFinFirst_length_succ hXIn
    have hSubRest : ∀ y ∈ xs, y ∈ eraseFinFirst x u := by
      intro y hy
      have hNe : y ≠ x := by
        intro hEq
        subst hEq
        exact hNd.1 hy
      exact mem_eraseFinFirst_of_ne hNe (hSub y (by simp [hy]))
    have ih := nodup_subset_length_le xs (eraseFinFirst x u) hNd.2 hSubRest
    simp only [List.length_cons]
    omega

private theorem nodup_fin_length_le {M : Nat} (l : List (Fin M)) (hNd : l.Nodup) :
    l.length ≤ M := by
  have hLe := nodup_subset_length_le l (List.finRange M) hNd (fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at hLe
  exact hLe

private theorem memFinList_eq_true_iff {M : Nat} (z : Fin M) :
    ∀ (l : List (Fin M)), memFinList z l = true ↔ z ∈ l
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | y :: ys => by
    unfold memFinList
    rw [Bool.or_eq_true, List.mem_cons]
    constructor
    · intro h
      rcases h with hEq | hTail
      · left
        exact Fin.ext (of_decide_eq_true hEq).symm
      · right
        exact (memFinList_eq_true_iff z ys).1 hTail
    · intro h
      rcases h with rfl | hTail
      · left
        exact decide_eq_true rfl
      · right
        exact (memFinList_eq_true_iff z ys).2 hTail

private theorem insertClassUnique_nodup {M : Nat} (z : Fin M) (l : List (Fin M)) (hNd : l.Nodup) :
    (insertClassUnique z l).Nodup := by
  unfold insertClassUnique
  cases hMem : memFinList z l with
  | true =>
    simp only [↓reduceIte]
    exact hNd
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotIn : z ∉ l := by
      intro hIn
      have hTrue := (memFinList_eq_true_iff z l).2 hIn
      rw [hMem] at hTrue
      cases hTrue
    exact List.nodup_cons.2 ⟨hNotIn, hNd⟩

private theorem lookupLearnedTrans_sound {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A) :
    ∀ (tbl : List (Fin M × A × Fin M)),
      (∀ entry ∈ tbl, entry.2.2 = sys.trans entry.1 entry.2.1) →
      ∀ (z : Fin M) (a : A) (z' : Fin M),
        lookupLearnedTrans tbl z a = some z' → z' = sys.trans z a
  | [], _, _, _, _, h => by cases h
  | (z0, a0, z1) :: rest, hTbl, z, a, z', hLook => by
    unfold lookupLearnedTrans at hLook
    cases (inferInstance : Decidable (z0 = z ∧ a0 = a)) with
    | isTrue hEq =>
      simp only [hEq, and_self, ↓reduceIte] at hLook
      have hZ1 : z1 = z' := Option.some.inj hLook
      have hEnt := hTbl (z0, a0, z1) (by simp)
      rcases hEq with ⟨rfl, rfl⟩
      exact hZ1.symm.trans hEnt
    | isFalse hEq =>
      simp only [hEq, ↓reduceIte] at hLook
      exact lookupLearnedTrans_sound sys rest (fun e he => hTbl e (by simp [he])) z a z' hLook

private theorem decode_via_theorem {S : Type} (e n : Nat)
    (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool)
    (hSep : CodebookWellSeparated e n codebook)
    (hMem : (s, cw) ∈ codebook)
    (hRxLen : rx.length = n)
    (hNear : hammingDist cw rx ≤ e) :
    decodeBoundedGlitch codebook rx e = some s :=
  (bounded_glitch_majority_sensor_recovery.2.1 S e n codebook s cw rx hSep hMem hRxLen hNear).1

private theorem spohnPlausibleSet_singleton {S : Type} (e n : Nat)
    (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool)
    (hSep : CodebookWellSeparated e n codebook)
    (hMem : (s, cw) ∈ codebook)
    (hRxLen : rx.length = n)
    (hNear : hammingDist cw rx ≤ e) :
    spohnPlausibleSet codebook rx e = [(s, cw)] := by
  have hDec := decode_via_theorem e n codebook s cw rx hSep hMem hRxLen hNear
  unfold decodeBoundedGlitch at hDec
  unfold spohnPlausibleSet
  cases hFilt : codebook.filter (fun entry =>
      decide (entry.2.length = rx.length ∧ hammingDist entry.2 rx ≤ e)) with
  | nil =>
    rw [hFilt] at hDec
    cases hDec
  | cons p rest =>
    cases rest with
    | nil =>
      have hInMem : (s, cw) ∈ codebook.filter (fun entry =>
          decide (entry.2.length = rx.length ∧ hammingDist entry.2 rx ≤ e)) := by
        rw [List.mem_filter]
        exact ⟨hMem, decide_eq_true ⟨(hSep.1 (s, cw) hMem).trans hRxLen.symm, hNear⟩⟩
      rw [hFilt, List.mem_singleton] at hInMem
      rw [hInMem]
    | cons _ _ =>
      rw [hFilt] at hDec
      cases hDec

private theorem runShieldedLearner_invariant {M : Nat} {A : Type} [DecidableEq A]
    (e n : Nat) (codebook : List (Fin M × List Bool)) (sys : QuotientSystem M A)
    (hSep : CodebookWellSeparated e n codebook) :
    ∀ (trace : List (NoisyStreamStep M A)) (st : ShieldedLearnerState M A),
      ValidAdversarialTrace e n codebook sys trace →
      st.learnedClasses.Nodup →
      st.falseSplits = 0 →
      st.spohnShield.shiftsTriggered = 0 →
      (∀ entry ∈ st.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1) →
      let stEnd := runShieldedLearner e codebook st trace
      stEnd.learnedClasses.Nodup ∧
      stEnd.learnedClasses.length ≤ M ∧
      stEnd.falseSplits = 0 ∧
      stEnd.spohnShield.shiftsTriggered = 0 ∧
      (∀ entry ∈ stEnd.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1)
  | [], st, _, hNd, hSplits, hShifts, hTbl =>
    ⟨hNd, nodup_fin_length_le st.learnedClasses hNd, hSplits, hShifts, hTbl⟩
  | step :: rest, st, hTrace, hNd, hSplits, hShifts, hTbl => by
    have hStepValid : ValidAdversarialStep e n codebook sys step := hTrace step (by simp)
    have hRestValid : ValidAdversarialTrace e n codebook sys rest :=
      fun s hs => hTrace s (by simp [hs])
    rcases hStepValid with ⟨hNextEq, ⟨cwB, hMemB, hLenB, hNearB⟩, ⟨cwA, hMemA, hLenA, hNearA⟩⟩
    have hDecB : decodeBoundedGlitch codebook step.rxBefore e = some step.trueClass :=
      decode_via_theorem e n codebook step.trueClass cwB step.rxBefore hSep hMemB hLenB hNearB
    have hDecA : decodeBoundedGlitch codebook step.rxAfter e = some step.nextTrueClass :=
      decode_via_theorem e n codebook step.nextTrueClass cwA step.rxAfter hSep hMemA hLenA hNearA
    have hNd1 : (insertClassUnique step.nextTrueClass
        (insertClassUnique step.trueClass st.learnedClasses)).Nodup :=
      insertClassUnique_nodup _ _ (insertClassUnique_nodup _ _ hNd)
    unfold runShieldedLearner shieldedLearnerStep
    rw [hDecB, hDecA]
    dsimp only
    cases hLook : lookupLearnedTrans st.learnedTable step.trueClass step.action with
    | none =>
      let stNext : ShieldedLearnerState M A :=
        { learnedClasses := insertClassUnique step.nextTrueClass
            (insertClassUnique step.trueClass st.learnedClasses)
          learnedTable := (step.trueClass, step.action, step.nextTrueClass) :: st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      have hTblNext : ∀ entry ∈ stNext.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1 := by
        intro entry hIn
        rcases List.mem_cons.1 hIn with rfl | hOld
        · exact hNextEq
        · exact hTbl entry hOld
      exact runShieldedLearner_invariant e n codebook sys hSep rest stNext hRestValid hNd1 hSplits hShifts hTblNext
    | some zOld =>
      have hOldEq : zOld = step.nextTrueClass := by
        have h1 := lookupLearnedTrans_sound sys st.learnedTable hTbl step.trueClass step.action zOld hLook
        exact h1.trans hNextEq.symm
      dsimp only
      simp only [hOldEq, ↓reduceIte]
      let stNext : ShieldedLearnerState M A :=
        { learnedClasses := insertClassUnique step.nextTrueClass
            (insertClassUnique step.trueClass st.learnedClasses)
          learnedTable := st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      exact runShieldedLearner_invariant e n codebook sys hSep rest stNext hRestValid hNd1 hSplits hShifts hTbl

private theorem liftLearnedPath_zero_gap {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A) (st : ShieldedLearnerState M A)
    (hTbl : ∀ entry ∈ st.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1) :
    ∀ {u v : Fin M}
      (p : ActionPath (learnedQuotientGraph sys st).toActionGraph u v),
      ∃ pTrue : ActionPath sys.toDetGraph.toActionGraph u v,
        pTrue.actions = p.actions ∧
        pTrue.length = p.length ∧
        pTrue.execCost = p.execCost
  | u, _, .nil _ => ⟨.nil u, rfl, rfl, rfl⟩
  | u, _, .cons (v := mid) a hStep rest => by
    have hLook : lookupLearnedTrans st.learnedTable u a = some mid := hStep
    have hMidEq : mid = sys.trans u a :=
      lookupLearnedTrans_sound sys st.learnedTable hTbl u a mid hLook
    have hTrueStep : sys.toDetGraph.toActionGraph.step u a mid := by
      show sys.toDetGraph.next u a = some mid
      dsimp only [QuotientSystem.toDetGraph]
      rw [hMidEq]
    rcases liftLearnedPath_zero_gap sys st hTbl rest with ⟨pRest, hAct, hLen, hCost⟩
    refine ⟨.cons a hTrueStep pRest, ?_, ?_, ?_⟩
    · exact congrArg (a :: ·) hAct
    · exact congrArg (· + 1) hLen
    · show sys.cost u a + pRest.execCost = sys.cost u a + rest.execCost
      exact congrArg (sys.cost u a + ·) hCost

/-- Coverage predicate stating that a noisy observation trace visits every `(class, action)`
    transition pair of the finite quotient system at least once. -/
def TraceCoversAllEdges {M : Nat} {A : Type} (trace : List (NoisyStreamStep M A)) : Prop :=
  ∀ (z : Fin M) (a : A), ∃ step ∈ trace, step.trueClass = z ∧ step.action = a

/-- Symmetric absolute integer discrepancy between two natural-number plan execution costs. -/
def executionCostDiscrepancy (c1 c2 : Nat) : Nat :=
  (c1 - c2) + (c2 - c1)

private theorem liftLearnedSolution_execution_fidelity {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A) (st : ShieldedLearnerState M A) (z0 : Fin M)
    (hTbl : ∀ entry ∈ st.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1)
    (solLearned : Solution (learnedQuotientProblem sys st z0).toProblem) :
    ∃ solTrue : Solution (sys.toDetProblem z0).toProblem,
      solTrue.target = solLearned.target ∧
      solTrue.path.actions = solLearned.path.actions ∧
      solTrue.path.length = solLearned.path.length ∧
      solTrue.path.execCost = solLearned.path.execCost ∧
      executionCostDiscrepancy (detExecCost sys.toDetGraph z0 solLearned.path.actions)
        solLearned.path.execCost = 0 ∧
      execActions sys.toDetGraph z0 solLearned.path.actions = some solLearned.target ∧
      sys.desired solLearned.target = true := by
  rcases liftLearnedPath_zero_gap sys st hTbl solLearned.path with ⟨pTrue, hAct, hLen, hCost⟩
  have hDetCost : detExecCost sys.toDetGraph z0 solLearned.path.actions = solLearned.path.execCost := by
    have h1 := detExecCost_of_actionPath_local sys.toDetGraph pTrue
    change detExecCost sys.toDetGraph z0 pTrue.actions = pTrue.execCost at h1
    rw [hAct, hCost] at h1
    exact h1
  have hExec : execActions sys.toDetGraph z0 solLearned.path.actions = some solLearned.target := by
    have h2 := execActions_of_actionPath_local sys.toDetGraph pTrue
    change execActions sys.toDetGraph z0 pTrue.actions = some solLearned.target at h2
    rw [hAct] at h2
    exact h2
  refine ⟨⟨solLearned.target, pTrue, solLearned.reachesDesired⟩, rfl, hAct, hLen, hCost, ?_, hExec,
    solLearned.reachesDesired⟩
  unfold executionCostDiscrepancy
  rw [hDetCost, Nat.sub_self]

private theorem runShieldedLearner_preserves_lookup {M : Nat} {A : Type} [DecidableEq A]
    (e n : Nat) (codebook : List (Fin M × List Bool)) (sys : QuotientSystem M A)
    (hSep : CodebookWellSeparated e n codebook) :
    ∀ (trace : List (NoisyStreamStep M A)) (st : ShieldedLearnerState M A)
      (z : Fin M) (a : A) (z' : Fin M),
      ValidAdversarialTrace e n codebook sys trace →
      (∀ entry ∈ st.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1) →
      lookupLearnedTrans st.learnedTable z a = some z' →
      lookupLearnedTrans (runShieldedLearner e codebook st trace).learnedTable z a = some z'
  | [], _, _, _, _, _, _, hLook => hLook
  | step :: rest, st, z, a, z', hTrace, hTbl, hLook => by
    have hStepValid : ValidAdversarialStep e n codebook sys step := hTrace step (by simp)
    have hRestValid : ValidAdversarialTrace e n codebook sys rest :=
      fun s hs => hTrace s (by simp [hs])
    rcases hStepValid with ⟨hNextEq, ⟨cwB, hMemB, hLenB, hNearB⟩, ⟨cwA, hMemA, hLenA, hNearA⟩⟩
    have hDecB : decodeBoundedGlitch codebook step.rxBefore e = some step.trueClass :=
      decode_via_theorem e n codebook step.trueClass cwB step.rxBefore hSep hMemB hLenB hNearB
    have hDecA : decodeBoundedGlitch codebook step.rxAfter e = some step.nextTrueClass :=
      decode_via_theorem e n codebook step.nextTrueClass cwA step.rxAfter hSep hMemA hLenA hNearA
    unfold runShieldedLearner shieldedLearnerStep
    rw [hDecB, hDecA]
    dsimp only
    cases hStepLook : lookupLearnedTrans st.learnedTable step.trueClass step.action with
    | none =>
      let stNext : ShieldedLearnerState M A :=
        { learnedClasses := insertClassUnique step.nextTrueClass
            (insertClassUnique step.trueClass st.learnedClasses)
          learnedTable := (step.trueClass, step.action, step.nextTrueClass) :: st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      have hTblNext : ∀ entry ∈ stNext.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1 := by
        intro entry hIn
        rcases List.mem_cons.1 hIn with rfl | hOld
        · exact hNextEq
        · exact hTbl entry hOld
      have hNePair : ¬ (step.trueClass = z ∧ step.action = a) := by
        intro hEq
        rcases hEq with ⟨rfl, rfl⟩
        rw [hStepLook] at hLook
        cases hLook
      have hLookNext : lookupLearnedTrans stNext.learnedTable z a = some z' := by
        show (if step.trueClass = z ∧ step.action = a then some step.nextTrueClass
              else lookupLearnedTrans st.learnedTable z a) = some z'
        simp only [hNePair, ↓reduceIte]
        exact hLook
      exact runShieldedLearner_preserves_lookup e n codebook sys hSep rest stNext z a z'
        hRestValid hTblNext hLookNext
    | some zOld =>
      have hOldEq : zOld = step.nextTrueClass := by
        have h1 := lookupLearnedTrans_sound sys st.learnedTable hTbl step.trueClass step.action zOld hStepLook
        exact h1.trans hNextEq.symm
      dsimp only
      simp only [hOldEq, ↓reduceIte]
      let stNext : ShieldedLearnerState M A :=
        { learnedClasses := insertClassUnique step.nextTrueClass
            (insertClassUnique step.trueClass st.learnedClasses)
          learnedTable := st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      exact runShieldedLearner_preserves_lookup e n codebook sys hSep rest stNext z a z'
        hRestValid hTbl hLook

private theorem runShieldedLearner_learns_step {M : Nat} {A : Type} [DecidableEq A]
    (e n : Nat) (codebook : List (Fin M × List Bool)) (sys : QuotientSystem M A)
    (hSep : CodebookWellSeparated e n codebook) :
    ∀ (trace : List (NoisyStreamStep M A)) (st : ShieldedLearnerState M A)
      (z : Fin M) (a : A),
      ValidAdversarialTrace e n codebook sys trace →
      (∀ entry ∈ st.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1) →
      (∃ step ∈ trace, step.trueClass = z ∧ step.action = a) →
      lookupLearnedTrans (runShieldedLearner e codebook st trace).learnedTable z a =
        some (sys.trans z a)
  | [], _, _, _, _, _, ⟨_, hMem, _⟩ => by cases hMem
  | step :: rest, st, z, a, hTrace, hTbl, ⟨targetStep, hTargetMem, hTargetZ, hTargetA⟩ => by
    have hStepValid : ValidAdversarialStep e n codebook sys step := hTrace step (by simp)
    have hRestValid : ValidAdversarialTrace e n codebook sys rest :=
      fun s hs => hTrace s (by simp [hs])
    rcases hStepValid with ⟨hNextEq, ⟨cwB, hMemB, hLenB, hNearB⟩, ⟨cwA, hMemA, hLenA, hNearA⟩⟩
    have hDecB : decodeBoundedGlitch codebook step.rxBefore e = some step.trueClass :=
      decode_via_theorem e n codebook step.trueClass cwB step.rxBefore hSep hMemB hLenB hNearB
    have hDecA : decodeBoundedGlitch codebook step.rxAfter e = some step.nextTrueClass :=
      decode_via_theorem e n codebook step.nextTrueClass cwA step.rxAfter hSep hMemA hLenA hNearA
    unfold runShieldedLearner shieldedLearnerStep
    rw [hDecB, hDecA]
    dsimp only
    cases hStepLook : lookupLearnedTrans st.learnedTable step.trueClass step.action with
    | none =>
      let stNext : ShieldedLearnerState M A :=
        { learnedClasses := insertClassUnique step.nextTrueClass
            (insertClassUnique step.trueClass st.learnedClasses)
          learnedTable := (step.trueClass, step.action, step.nextTrueClass) :: st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      have hTblNext : ∀ entry ∈ stNext.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1 := by
        intro entry hIn
        rcases List.mem_cons.1 hIn with rfl | hOld
        · exact hNextEq
        · exact hTbl entry hOld
      rcases List.mem_cons.1 hTargetMem with rfl | hInRest
      · have hLookNow : lookupLearnedTrans stNext.learnedTable z a = some (sys.trans z a) := by
          show (if targetStep.trueClass = z ∧ targetStep.action = a then some targetStep.nextTrueClass
                else lookupLearnedTrans st.learnedTable z a) = some (sys.trans z a)
          have hBoth : targetStep.trueClass = z ∧ targetStep.action = a := ⟨hTargetZ, hTargetA⟩
          simp only [hBoth, and_self, ↓reduceIte]
          rw [hNextEq, hTargetZ, hTargetA]
        exact runShieldedLearner_preserves_lookup e n codebook sys hSep rest stNext z a (sys.trans z a)
          hRestValid hTblNext hLookNow
      · exact runShieldedLearner_learns_step e n codebook sys hSep rest stNext z a
          hRestValid hTblNext ⟨targetStep, hInRest, hTargetZ, hTargetA⟩
    | some zOld =>
      have hOldEq : zOld = step.nextTrueClass := by
        have h1 := lookupLearnedTrans_sound sys st.learnedTable hTbl step.trueClass step.action zOld hStepLook
        exact h1.trans hNextEq.symm
      dsimp only
      simp only [hOldEq, ↓reduceIte]
      let stNext : ShieldedLearnerState M A :=
        { learnedClasses := insertClassUnique step.nextTrueClass
            (insertClassUnique step.trueClass st.learnedClasses)
          learnedTable := st.learnedTable
          falseSplits := st.falseSplits
          spohnShield := spohnShieldStep e st.spohnShield false }
      rcases List.mem_cons.1 hTargetMem with rfl | hInRest
      · have hLookNow : lookupLearnedTrans stNext.learnedTable z a = some (sys.trans z a) := by
          show lookupLearnedTrans st.learnedTable z a = some (sys.trans z a)
          rw [← hTargetZ, ← hTargetA, hStepLook, hOldEq, hNextEq]
        exact runShieldedLearner_preserves_lookup e n codebook sys hSep rest stNext z a (sys.trans z a)
          hRestValid hTbl hLookNow
      · exact runShieldedLearner_learns_step e n codebook sys hSep rest stNext z a
          hRestValid hTbl ⟨targetStep, hInRest, hTargetZ, hTargetA⟩

private theorem liftTruePath_to_learned {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A) (st : ShieldedLearnerState M A)
    (hExact : ∀ (z : Fin M) (a : A), lookupLearnedTrans st.learnedTable z a = some (sys.trans z a)) :
    ∀ {u v : Fin M} (p : ActionPath sys.toDetGraph.toActionGraph u v),
      ∃ pLearned : ActionPath (learnedQuotientGraph sys st).toActionGraph u v,
        pLearned.actions = p.actions ∧
        pLearned.length = p.length ∧
        pLearned.execCost = p.execCost
  | u, _, .nil _ => ⟨.nil u, rfl, rfl, rfl⟩
  | u, _, .cons (v := mid) a hStep rest => by
    have hNextEq : sys.trans u a = mid := Option.some.inj hStep
    have hLearnedStep : (learnedQuotientGraph sys st).toActionGraph.step u a mid := by
      show lookupLearnedTrans st.learnedTable u a = some mid
      rw [hExact u a, hNextEq]
    rcases liftTruePath_to_learned sys st hExact rest with ⟨pRest, hAct, hLen, hCost⟩
    refine ⟨.cons a hLearnedStep pRest, ?_, ?_, ?_⟩
    · exact congrArg (a :: ·) hAct
    · exact congrArg (· + 1) hLen
    · show sys.cost u a + pRest.execCost = sys.cost u a + rest.execCost
      exact congrArg (sys.cost u a + ·) hCost

private theorem liftTrueSolution_to_learned_and_optimal {M : Nat} {A : Type} [DecidableEq A]
    (sys : QuotientSystem M A) (st : ShieldedLearnerState M A)
    (hExact : ∀ (z : Fin M) (a : A), lookupLearnedTrans st.learnedTable z a = some (sys.trans z a)) :
    (∀ (z : Fin M) (a : A), (learnedQuotientGraph sys st).next z a = sys.toDetGraph.next z a) ∧
    (∀ (z0 : Fin M) (solTrue : Solution (sys.toDetProblem z0).toProblem),
      ∃ solLearned : Solution (learnedQuotientProblem sys st z0).toProblem,
        solLearned.target = solTrue.target ∧
        solLearned.path.actions = solTrue.path.actions ∧
        solLearned.path.length = solTrue.path.length ∧
        solLearned.path.execCost = solTrue.path.execCost) ∧
    (∀ (z0 : Fin M) (solLearned : Solution (learnedQuotientProblem sys st z0).toProblem),
      (∀ s : Solution (learnedQuotientProblem sys st z0).toProblem,
        solLearned.path.execCost ≤ s.path.execCost) →
      ∀ solTrue : Solution (sys.toDetProblem z0).toProblem,
        solLearned.path.execCost ≤ solTrue.path.execCost) := by
  refine ⟨hExact, ?_, ?_⟩
  · intro z0 solTrue
    rcases liftTruePath_to_learned sys st hExact solTrue.path with ⟨pL, hAct, hLen, hCost⟩
    exact ⟨⟨solTrue.target, pL, solTrue.reachesDesired⟩, rfl, hAct, hLen, hCost⟩
  · intro z0 solLearned hOpt solTrue
    rcases liftTruePath_to_learned sys st hExact solTrue.path with ⟨pL, _, _, hCost⟩
    have hLe := hOpt ⟨solTrue.target, pL, solTrue.reachesDesired⟩
    exact hCost ▸ hLe

/-!
## 5. Sharp `e + 1` Breakdown Converse & Fail-Closed Negative Controls
-/

/-- Concrete 2-class parity quotient system (`M = 2`, action `true` toggles class, `false` holds,
    desired state is `1`). -/
def parityQuotientSystem : QuotientSystem 2 Bool where
  trans z act := if act then ⟨(z.val + 1) % 2, by omega⟩ else z
  cost _ _ := 1
  desired z := decide (z.val = 1)

/-- Well-separated 3-bit repetition codebook for `Fin 2` (`e = 1`, `n = 3`, `d_H = 3 = 2 * 1 + 1`). -/
def fin2RepCodebook : List (Fin 2 × List Bool) :=
  [(⟨0, by decide⟩, repCodewordZero), (⟨1, by decide⟩, repCodewordOne)]

/-- Concrete 2-step trace where step 1 is clean (`0 --true--> 1`) and step 2 suffers an
    `e + 1 = 2`-bit adversarial corruption on `rxAfter` (`repCorruptedReadout = [true, true, false]`
    when true `nextTrueClass = 1` vs `repCorruptedZero = [false, false, true]` — here we corrupt
    `cw1 = [true, true, true]` by 2 bits to `[false, false, true]`, which decodes to `0 ≠ 1`). -/
def repCorruptedFromOne : List Bool := [false, false, true]

/-- Concrete 2-step trace with `e + 1 = 2` bit flips on step 2's successor observation,
    causing contradiction against step 1's learned edge `(0, true) ↦ 1`. -/
def exceededMarginTrace : List (NoisyStreamStep 2 Bool) :=
  [ { trueClass := ⟨0, by decide⟩
      action := true
      nextTrueClass := ⟨1, by decide⟩
      rxBefore := repCodewordZero
      rxAfter := repCodewordOne }
  , { trueClass := ⟨0, by decide⟩
      action := true
      nextTrueClass := ⟨1, by decide⟩
      rxBefore := repCodewordZero
      rxAfter := repCorruptedFromOne } ]

/-- Spurious CEGAR quotient cardinality after splitting a contradicted class (`M + falseSplits`). -/
def unshieldedQuotientSize (M : Nat) (st : ShieldedLearnerState M Bool) : Nat :=
  st.learnedClasses.length + st.falseSplits

/-- Exact binary goal-failure planning error (`0` if plan reaches a true desired state, `1` if not). -/
def trueGoalPlanningError {M : Nat} {A : Type} (sys : QuotientSystem M A) (z0 : Fin M)
    (plan : List A) : Nat :=
  match execActions sys.toDetGraph z0 plan with
  | none => 1
  | some zEnd => if sys.desired zEnd then 0 else 1

/-- Under-separated 2-bit codebook (`d_H = 2 < 2 * 1 + 1 = 3`) for fail-closed negative control. -/
def underSeparatedCodebook : List (Fin 2 × List Bool) :=
  [(⟨0, by decide⟩, [false, false]), (⟨1, by decide⟩, [true, true])]

/-- Insufficient 1-row `GF(2)` parity projection selecting only `{0, 1}` (omitting entangled
    channel `2`) for fail-closed negative control. -/
def insufficientParityProj (m : Nat) (_hm : 3 ≤ m) : LinearParityProj m 1 :=
  fun _ j => decide (j.val < 2)

private theorem fin2RepCodebook_wellSeparated :
    CodebookWellSeparated 1 3 fin2RepCodebook := by
  refine ⟨?_, ?_⟩
  · intro entry hMem
    rcases List.mem_cons.1 hMem with rfl | hTl
    · rfl
    · rcases List.mem_cons.1 hTl with rfl | hNil
      · rfl
      · cases hNil
  · exact List.Pairwise.cons
      (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hNil
        · exact Nat.le_refl 3
        · cases hNil)
      (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)

private theorem underSeparatedCodebook_fails :
    ¬ CodebookWellSeparated 1 2 underSeparatedCodebook ∧
    decodeBoundedGlitch underSeparatedCodebook [true, false] 1 = none := by
  refine ⟨?_, rfl⟩
  intro hSep
  have hPair := hSep.2
  unfold underSeparatedCodebook at hPair
  rw [List.pairwise_cons] at hPair
  have hDist : 2 * 1 + 1 ≤ hammingDist [false, false] [true, true] :=
    hPair.1 (⟨1, by decide⟩, [true, true]) (by simp)
  have hEval : hammingDist [false, false] [true, true] = 2 := rfl
  rw [hEval] at hDist
  omega

private theorem insufficientParityProj_fails (m : Nat) (hm : 3 ≤ m)
    (rep : RawBoolVec 1 → RawVec m) :
    ¬ SufficientRelationalQuotient (entangledParityWorld m hm)
        (insufficientParityProj m hm) rep := by
  intro hSuff
  let u : RawVec m := fun _ => 0
  let v : RawVec m := fun j => if j.val = 2 then 1 else 0
  have hProjEq :
      projectLinearParity (insufficientParityProj m hm) u =
      projectLinearParity (insufficientParityProj m hm) v := by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    dsimp only [projectLinearParity, evalParityRow]
    rcases finRange_ge3_split m hm with ⟨tail, hSplit, hTailGe⟩
    rw [hSplit]
    have h0 : insufficientParityProj m hm ⟨0, by decide⟩ ⟨0, by omega⟩ = true := rfl
    have h1 : insufficientParityProj m hm ⟨0, by decide⟩ ⟨1, by omega⟩ = true := rfl
    have h2 : insufficientParityProj m hm ⟨0, by decide⟩ ⟨2, by omega⟩ = false := rfl
    simp only [List.foldl_cons, h0, h1, h2, ↓reduceIte, Bool.false_eq_true]
    have hSimpU : (xor (xor false (decide (u ⟨0, by omega⟩ % 2 = 1))) (decide (u ⟨1, by omega⟩ % 2 = 1))) = false := rfl
    have hSimpV : (xor (xor false (decide (v ⟨0, by omega⟩ % 2 = 1))) (decide (v ⟨1, by omega⟩ % 2 = 1))) = false := rfl
    rw [hSimpU, hSimpV]
    have hTailU := foldl_xor_noop (insufficientParityProj m hm ⟨0, by decide⟩) u tail false
      (fun j hj => by unfold insufficientParityProj; have := hTailGe j hj; exact decide_eq_false (by omega))
    have hTailV := foldl_xor_noop (insufficientParityProj m hm ⟨0, by decide⟩) v tail false
      (fun j hj => by unfold insufficientParityProj; have := hTailGe j hj; exact decide_eq_false (by omega))
    rw [hTailU, hTailV]
  have hDesEq := (hSuff.2 u v hProjEq).1
  have hDesU : (entangledParityWorld m hm).desired u = false := rfl
  have hDesV : (entangledParityWorld m hm).desired v = true := rfl
  rw [hDesU, hDesV] at hDesEq
  cases hDesEq

/-!
## 6. Headline Theorem (`Link.noisy_joint_representation_and_relational_quotient_sound`)
-/

/-- **Theorem (`Link.noisy_joint_representation_and_relational_quotient_sound`)**:
    Constructive closure of Open Problems 1 and 5 uniting non-axis-aligned `GF(2)` relational
    concept discovery, concrete-graph `1`-Lipschitz Lawvere quasimetric lifting, and
    horizon-independent noisy-stream quotient and minimax planning stability:
    1. *General Relational Quotient `SpaceCompression` & Concrete-Graph `1`-Lipschitz Quasimetric*:
       Any `SufficientRelationalQuotient W P rep` induces a constructive `Link.SpaceCompression`
       lifting every quotient `Solution` into a concrete `Solution` on `W` with identical actions,
       length, execution cost, `detExecCost`, `execActions`, and goal satisfaction; AND any
       `1`-Lipschitz quotient potential `Φ` satisfies genuine concrete-graph `1`-Lipschitz
       inequalities for every concrete step `W.graph.next u a = some v` and every concrete
       `ActionPath W.toProblem.graph u v`, plus goal admissibility `Φ (projectLinearParity P s) ≤ p.execCost`.
    2. *Parameterized Entangled Relational World (`m ≥ 3`)*:
       On `entangledParityWorld m hm` (`x_0 ⊕ x_1 ⊕ x_2` hidden among `m` raw channels):
       - EVERY axis-aligned coordinate mask dropping any entangled channel `k < 3` refutes
         `SufficientFeatureMask`, and EVERY sufficient axis-aligned mask preserves an explicit
         8-element duplicate-free projected Boolean cube `(entangledCube8 m hm).map (projectMask mask)`;
       - the 1-row `GF(2)` parity projection `entangledParityProj m hm` satisfies
         `SufficientRelationalQuotient`, collapses `2 ^ m ≥ 8` raw Boolean states to `2`
         quotient classes (`allBoolVec1`), lifts the 1-step quotient solution `[true]` to an
         exact concrete solution, and supports the exact `1`-Lipschitz admissible Lawvere
         quasimetric potential `entangledQuotientPotential`.
    3. *Joint Noisy-Stream Quotient & Minimax Planning Stability (Arbitrary Horizon `H`)*:
       For any `M`-class `QuotientSystem M A`, any `CodebookWellSeparated e n codebook`
       (`d_H ≥ 2 * e + 1`), and any adversarial bounded-fault trace of ANY finite horizon `H`
       with `≤ e` arbitrary (possibly bursty/correlated) bit flips per step:
       - the Spohn `e`-plausible belief set is a singleton at every step,
       - the shielded online CEGAR learner triggers `0` false splits and `0` false Spohn shifts,
       - learned quotient cardinality stays strictly bounded (`learnedClasses.Nodup` and
         `learnedClasses.length ≤ M`),
       - every learned transition is exact (`z' = sys.trans z a`),
       - every plan verified on the shielded learned subgraph lifts to the true system with
         `executionCostDiscrepancy = 0` (exact execution-cost fidelity), AND
       - whenever `TraceCoversAllEdges trace` holds, the learned transition graph equals
         `sys.toDetGraph` identically, true solutions lift bidirectionally into the learned
         quotient with preserved cost, and every cost-minimal learned solution is globally
         cost-minimal on `sys` (`0` true minimax optimality gap).
    4. *Sharp `e + 1` Breakdown Converse & Fail-Closed Negative Controls*:
       - On the 2-class 3-bit repetition channel (`e = 1`, `d_H = 3`, satisfying
         `CodebookWellSeparated 1 3`), an `e + 1 = 2`-bit corruption triggers `falseSplits = 1 > 0`,
         expands unshielded CEGAR quotient size strictly past `M` (`3 > 2`), and yields a
         misdecoded non-goal empty plan with strictly positive planning error (`1 > 0`);
       - under-separated 2-bit codebook (`d_H = 2 < 3`) refutes `CodebookWellSeparated 1 2` and
         fails closed (`none`) on 1-bit midpoint corruption;
       - insufficient 2-channel parity projection refutes `SufficientRelationalQuotient` on
         `entangledParityWorld m hm` for every `m ≥ 3`. -/
theorem noisy_joint_representation_and_relational_quotient_sound :
    (∀ {m r : Nat} {A : Type}
        (W : DetProblem (RawVec m) A)
        (P : LinearParityProj m r)
        (rep : RawBoolVec r → RawVec m)
        (hSuff : SufficientRelationalQuotient W P rep),
      (∀ (solAbs : Solution (relationalQuotientProblem W P rep).toProblem),
        let C := relationalSpaceCompression W P rep hSuff
        let solConc := liftAbstractSolution C rfl solAbs
        solConc.path.actions = solAbs.path.actions ∧
        solConc.path.length = solAbs.path.length ∧
        solConc.path.execCost = solAbs.path.execCost ∧
        detExecCost W.graph W.current solConc.path.actions =
          detExecCost (relationalQuotientProblem W P rep).graph
            (relationalQuotientProblem W P rep).current solAbs.path.actions ∧
        execActions W.graph W.current solConc.path.actions = some solConc.target ∧
        W.desired solConc.target = true) ∧
      (∀ (Φ : RawBoolVec r → Nat),
        IsOneLipschitzQuotientPotential (relationalQuotientProblem W P rep) Φ →
        (∀ (u v : RawVec m) (a : A),
          W.graph.next u a = some v →
          Cost.le
            ((potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v))
            (Cost.finite (W.graph.cost u a))) ∧
        (∀ {u v : RawVec m} (p : ActionPath W.toProblem.graph u v),
          Cost.le
            ((potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v))
            (Cost.finite p.execCost)) ∧
        (∀ {s t : RawVec m} (p : ActionPath W.toProblem.graph s t),
          W.desired t = true →
          Φ (projectLinearParity P s) ≤ p.execCost))) ∧
    (∀ (m : Nat) (hm : 3 ≤ m),
      (∀ (mask : Fin m → Bool) (k : Fin m), k.val < 3 → mask k = false →
        ¬ SufficientFeatureMask (entangledParityWorld m hm) mask) ∧
      (∀ (mask : Fin m → Bool), SufficientFeatureMask (entangledParityWorld m hm) mask →
        (∀ u ∈ entangledCube8 m hm, IsBoolVec u) ∧
        ((entangledCube8 m hm).map (projectMask mask)).Nodup ∧
        ((entangledCube8 m hm).map (projectMask mask)).length = 8) ∧
      SufficientRelationalQuotient (entangledParityWorld m hm)
        (entangledParityProj m hm) (entangledParityRep m hm) ∧
      IsOneLipschitzQuotientPotential
        (relationalQuotientProblem (entangledParityWorld m hm)
          (entangledParityProj m hm) (entangledParityRep m hm))
        entangledQuotientPotential ∧
      (allBoolVec1.Nodup ∧ allBoolVec1.length = 2 ∧
        (∀ z : RawBoolVec 1, z ∈ allBoolVec1) ∧
        allBoolVec1.length < 8 ∧ 8 ≤ 2 ^ m) ∧
      (∃ solAbs : Solution (relationalQuotientProblem (entangledParityWorld m hm)
          (entangledParityProj m hm) (entangledParityRep m hm)).toProblem,
        solAbs.path.actions = [true] ∧
        solAbs.path.length = 1 ∧
        solAbs.path.execCost = 1)) ∧
    (∀ (M e n : Nat) (A : Type) [DecidableEq A]
        (codebook : List (Fin M × List Bool))
        (sys : QuotientSystem M A)
        (trace : List (NoisyStreamStep M A)),
      CodebookWellSeparated e n codebook →
      ValidAdversarialTrace e n codebook sys trace →
      (∀ step ∈ trace,
        (∃ cwB, spohnPlausibleSet codebook step.rxBefore e = [(step.trueClass, cwB)]) ∧
        (∃ cwA, spohnPlausibleSet codebook step.rxAfter e = [(step.nextTrueClass, cwA)])) ∧
      (let stEnd := runShieldedLearner e codebook (initShieldedLearner M A) trace
       stEnd.learnedClasses.Nodup ∧
       stEnd.learnedClasses.length ≤ M ∧
       stEnd.falseSplits = 0 ∧
       stEnd.spohnShield.shiftsTriggered = 0 ∧
       (∀ entry ∈ stEnd.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1) ∧
       (∀ (z0 : Fin M) (solLearned : Solution (learnedQuotientProblem sys stEnd z0).toProblem),
         ∃ solTrue : Solution (sys.toDetProblem z0).toProblem,
           solTrue.target = solLearned.target ∧
           solTrue.path.actions = solLearned.path.actions ∧
           solTrue.path.length = solLearned.path.length ∧
           solTrue.path.execCost = solLearned.path.execCost ∧
           executionCostDiscrepancy (detExecCost sys.toDetGraph z0 solLearned.path.actions)
             solLearned.path.execCost = 0 ∧
           execActions sys.toDetGraph z0 solLearned.path.actions = some solLearned.target ∧
           sys.desired solLearned.target = true) ∧
       (TraceCoversAllEdges trace →
         (∀ (z : Fin M) (a : A),
           (learnedQuotientGraph sys stEnd).next z a = sys.toDetGraph.next z a) ∧
         (∀ (z0 : Fin M) (solTrue : Solution (sys.toDetProblem z0).toProblem),
           ∃ solLearned : Solution (learnedQuotientProblem sys stEnd z0).toProblem,
             solLearned.target = solTrue.target ∧
             solLearned.path.actions = solTrue.path.actions ∧
             solLearned.path.length = solTrue.path.length ∧
             solLearned.path.execCost = solTrue.path.execCost) ∧
         (∀ (z0 : Fin M) (solLearned : Solution (learnedQuotientProblem sys stEnd z0).toProblem),
           (∀ s : Solution (learnedQuotientProblem sys stEnd z0).toProblem,
             solLearned.path.execCost ≤ s.path.execCost) →
           ∀ solTrue : Solution (sys.toDetProblem z0).toProblem,
             solLearned.path.execCost ≤ solTrue.path.execCost)))) ∧
    (CodebookWellSeparated 1 3 fin2RepCodebook ∧
     hammingDist repCodewordOne repCorruptedFromOne = 2 ∧
     decodeBoundedGlitch fin2RepCodebook repCorruptedFromOne 1 = some ⟨0, by decide⟩ ∧
     (let stBad := runShieldedLearner 1 fin2RepCodebook (initShieldedLearner 2 Bool) exceededMarginTrace
      stBad.falseSplits = 1 ∧
      2 < unshieldedQuotientSize 2 stBad) ∧
     (decodeBoundedGlitch fin2RepCodebook repCorruptedReadout 1 = some ⟨1, by decide⟩ ∧
      parityQuotientSystem.desired ⟨1, by decide⟩ = true ∧
      0 < trueGoalPlanningError parityQuotientSystem ⟨0, by decide⟩ []) ∧
     (¬ CodebookWellSeparated 1 2 underSeparatedCodebook ∧
      decodeBoundedGlitch underSeparatedCodebook [true, false] 1 = none) ∧
     (∀ (m : Nat) (hm : 3 ≤ m) (rep : RawBoolVec 1 → RawVec m),
      ¬ SufficientRelationalQuotient (entangledParityWorld m hm)
          (insufficientParityProj m hm) rep)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m r A W P rep hSuff
    refine ⟨?_, ?_⟩
    · intro solAbs
      dsimp only [liftAbstractSolution, DetProblem.toProblem]
      have hPres := liftRelationalPath_preserves W P rep hSuff solAbs.path W.current rfl
      have hCostConc :
          detExecCost W.graph W.current
            (liftAbstractPath (relationalSpaceCompression W P rep hSuff)
              solAbs.path W.current rfl).2.1.actions =
          (liftAbstractPath (relationalSpaceCompression W P rep hSuff)
            solAbs.path W.current rfl).2.1.execCost :=
        detExecCost_of_actionPath_local W.graph
          (liftAbstractPath (relationalSpaceCompression W P rep hSuff)
            solAbs.path W.current rfl).2.1
      have hCostAbs :
          detExecCost (relationalQuotientProblem W P rep).graph
            (relationalQuotientProblem W P rep).current solAbs.path.actions =
          solAbs.path.execCost :=
        detExecCost_of_actionPath_local (relationalQuotientProblem W P rep).graph solAbs.path
      refine ⟨hPres.1, hPres.2.1, hPres.2.2, ?_, ?_, ?_⟩
      · exact hCostConc.trans (hPres.2.2.trans hCostAbs.symm)
      · exact execActions_of_actionPath_local W.graph
          (liftAbstractPath (relationalSpaceCompression W P rep hSuff)
            solAbs.path W.current rfl).2.1
      · exact (relationalSpaceCompression W P rep hSuff).goalSound _
          ((liftAbstractPath (relationalSpaceCompression W P rep hSuff)
            solAbs.path W.current rfl).2.2.down.symm ▸ solAbs.reachesDesired)
    · intro Φ hPot
      exact relational_potential_concrete_lipschitz_and_admissible W P rep hSuff Φ hPot
  · intro m hm
    refine ⟨entangledParity_axis_aligned_impossibility m hm,
      entangledParity_axis_aligned_eight_distinct m hm,
      entangledParity_sufficient m hm,
      entangled_quotient_potential_valid m hm,
      ⟨allBoolVec1_complete_and_nodup.1,
       allBoolVec1_complete_and_nodup.2.1,
       allBoolVec1_complete_and_nodup.2.2,
       by decide,
       pow2_ge_eight m hm⟩,
      entangled_quotient_one_step_solution m hm⟩
  · intro M e n A _ codebook sys trace hSep hTrace
    refine ⟨?_, ?_⟩
    · intro step hStepMem
      rcases hTrace step hStepMem with ⟨_, ⟨cwB, hMemB, hLenB, hNearB⟩, ⟨cwA, hMemA, hLenA, hNearA⟩⟩
      exact ⟨⟨cwB, spohnPlausibleSet_singleton e n codebook step.trueClass cwB step.rxBefore
                hSep hMemB hLenB hNearB⟩,
             ⟨cwA, spohnPlausibleSet_singleton e n codebook step.nextTrueClass cwA step.rxAfter
                hSep hMemA hLenA hNearA⟩⟩
    · have hInv := runShieldedLearner_invariant e n codebook sys hSep trace
        (initShieldedLearner M A) hTrace List.nodup_nil rfl rfl (fun _ h => by cases h)
      refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2, ?_, ?_⟩
      · intro z0 solLearned
        exact liftLearnedSolution_execution_fidelity sys _ z0 hInv.2.2.2.2 solLearned
      · intro hCovers
        have hExact :
            ∀ (z : Fin M) (a : A),
              lookupLearnedTrans (runShieldedLearner e codebook (initShieldedLearner M A) trace).learnedTable z a =
                some (sys.trans z a) :=
          fun z a =>
            runShieldedLearner_learns_step e n codebook sys hSep trace (initShieldedLearner M A)
              z a hTrace (fun _ h => by cases h) (hCovers z a)
        exact liftTrueSolution_to_learned_and_optimal sys _ hExact
  · refine ⟨fin2RepCodebook_wellSeparated, rfl, rfl, ⟨rfl, by decide⟩,
      ⟨rfl, rfl, by decide⟩, underSeparatedCodebook_fails, insufficientParityProj_fails⟩

end Link
