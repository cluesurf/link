import Link.LawvereQuasimetric
import Link.ProblemSpace
import Link.ApproximateMorphismTransfer

/-!
# Link.DirectedGromovHausdorffTransfer: Directed Gromov-Hausdorff Transfer Bounds & Unit-Distortion Cliff

This module formalizes directed Gromov-Hausdorff correspondence distortion over exact integer
Lawvere quasimetrics (`Cost = ℕ ∪ {∞}`) and establishes both halves of Open Problem 9:
graceful heuristic-transfer degradation under bounded distortion AND a sharp unit-distortion
(`δ = 1`) structural cliff separating naive open-loop macro replay from repair-augmented transfer.

All proofs are 100% constructive and kernel-checked with zero unproven gaps and zero classical
postulates.

Scope:
- Defines `DirectedCorrespondence S1 S2`, `composeCorrespondence`, `ghDistortionBound M1 M2 R eps`,
  and `IsDirectedLawvereIsometry M1 M2` over arbitrary `LawvereSpace` instances (`Cost = ℕ ∪ {∞}`).
- Proves exact directed Gromov-Hausdorff laws:
  - Zero-distortion correspondence (`ghDistortionBound M1 M2 R 0`) forces exact distance equality
    `M1.dist x x' = M2.dist y y'` on every related pair.
  - Correspondence composition satisfies the additive distortion triangle inequality (`eps1 + eps2`).
  - Admissible shifted heuristic transport: across any `eps`-distortion correspondence,
    `M1.dist x g1 ∸ eps ≤ M2.dist y g2 ≤ M1.dist x g1 + eps`, and deflating ANY admissible
    source potential `h1 x ≤ M1.dist x g1` by `eps` yields an admissible target lower bound
    `Cost.monus (h1 x) (Cost.finite eps) ≤ M2.dist y g2`.
- Constructs a parametric family `(sourceGrid n, driftedGrid n)` (`n ≥ 2`) on `GridState n`
  (`n + 1` spine states and `n` costly decoy loops) with exact directed distortion `eps = 1`:
  proves exact shortest-path characterization lemmas (all-paths lower bound + attainment witness
  for every finite pair, automatically certifying `Cost.inf` unreachability) linking `sourceGrid n`
  and `driftedGrid n` to `(gridSystem n, sourceGridWeight n)` and `(gridSystem n, driftedGridWeight n)`,
  universal non-zero distortion across ALL correspondences (`∀ R, ¬ ghDistortionBound ... R 0`),
  `¬ IsDirectedLawvereIsometry (sourceGrid n) (driftedGrid n)`, global path optimality
  `2 * n + 1 ≤ p.cost (driftedGridWeight n)`, exact `±1` distance transfer bounds, and an executing
  deterministic A* search separation (`astarRun`):
  - Under tight budget `fuel = n + 1`, deflated transferred heuristic guidance solves
    `driftedGrid n` optimally at cost `2 * n + 1` in exact `n` expansions, while cold unguided
    search exhausts fuel (`.outOfFuel (n + 1)`).
  - Under ample budget `fuel = 2 * n + 1`, both find optimal cost `2 * n + 1`, with
    `guidedExpansions = n < 2 * n = coldExpansions` (`transferGain = n > 0`).
- Constructs a parametric unit-distortion cliff family `(cliffSource n, cliffTarget n)` (`n ≥ 2`)
  with exact shortest-path characterization lemmas linking `(cliffSourceMetric n, cliffTargetMetric n)`
  to `(cliffSourceGraph n, cliffTargetGraph n)` (all-sequences lower bound + attainment witness for
  every finite pair), exact directed distortion `δ = 1` (`ghDistortionBound ... 1` and universal
  `∀ R, ¬ ghDistortionBound ... R 0`), yet:
  - Naive open-loop macro replay shatters completely: EVERY valid source solution plan
    satisfies `isValidPlan (cliffTarget n) acts = false` (`0` solved without local repair).
  - Bounded-radius repaired transfer (`transferWithRepair` with `maxRepairLen = 2`) restores
    `100%` validity with `defectCount = 1`, `plan2.length = n + 1`, and `detExecCost = n + 1`.
- Proves infinite-distortion unreachability separation: whenever `M1.dist x x' = Cost.finite k`
  and `M2.dist y y' = Cost.inf` for related endpoints, NO finite `eps : Nat` can satisfy
  `ghDistortionBound M1 M2 R eps`, instantiated concretely on `severedTargetMetric n` (`n ≥ 2`).

Does not prove:
- Polynomial-time automatic discovery of minimum-distortion correspondences on arbitrary unlabeled
  graphs (finding minimum-distortion Gromov-Hausdorff correspondences is NP-hard in general).
- Stochastic, continuous, or real-valued Gromov-Hausdorff metrics outside Link Theory's strictly
  discrete integer `Cost = ℕ ∪ {∞}` Lawvere quasimetric ontology.
- Universal optimality of local repair across arbitrary global graph shortcuts beyond the proved
  bounded-radius transfer and unit-distortion cliff families.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Directed Lawvere Correspondence, Distortion, Composition & Heuristic Transport
-/

/-- Total surjective correspondence relation between two state spaces `S1` and `S2`. -/
structure DirectedCorrespondence (S1 S2 : Type) where
  rel : S1 → S2 → Prop
  leftTotal : ∀ x : S1, ∃ y : S2, rel x y
  rightTotal : ∀ y : S2, ∃ x : S1, rel x y

/-- Identity correspondence on a single state space `S`. -/
def idCorrespondence (S : Type) : DirectedCorrespondence S S where
  rel x y := x = y
  leftTotal x := ⟨x, rfl⟩
  rightTotal y := ⟨y, rfl⟩

/-- Relational composition of two directed correspondences. -/
def composeCorrespondence {S1 S2 S3 : Type}
    (R12 : DirectedCorrespondence S1 S2) (R23 : DirectedCorrespondence S2 S3) :
    DirectedCorrespondence S1 S3 where
  rel x z := ∃ y : S2, R12.rel x y ∧ R23.rel y z
  leftTotal x :=
    let ⟨y, hxy⟩ := R12.leftTotal x
    let ⟨z, hyz⟩ := R23.leftTotal y
    ⟨z, y, hxy, hyz⟩
  rightTotal z :=
    let ⟨y, hyz⟩ := R23.rightTotal z
    let ⟨x, hxy⟩ := R12.rightTotal y
    ⟨x, y, hxy, hyz⟩

/-- Exact integer directed Gromov-Hausdorff distortion bound `≤ eps` over `Cost = ℕ ∪ {∞}`:
    for all related pairs `(x, y)` and `(x', y')`, both directed distances stay within `+ eps`
    of each other, automatically forcing unreachable (`Cost.inf`) pairs to match unreachable pairs. -/
def ghDistortionBound {S1 S2 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
    (R : DirectedCorrespondence S1 S2) (eps : Nat) : Prop :=
  ∀ (x x' : S1) (y y' : S2), R.rel x y → R.rel x' y' →
    Cost.le (M1.dist x x') (Cost.add (M2.dist y y') (Cost.finite eps)) ∧
    Cost.le (M2.dist y y') (Cost.add (M1.dist x x') (Cost.finite eps))

/-- Bijective exact directed isometry between two `LawvereSpace`s. -/
def IsDirectedLawvereIsometry {S1 S2 : Type}
    (M1 : LawvereSpace S1) (M2 : LawvereSpace S2) : Prop :=
  ∃ (f : S1 → S2) (g : S2 → S1),
    (∀ x : S1, g (f x) = x) ∧
    (∀ y : S2, f (g y) = y) ∧
    (∀ x x' : S1, M2.dist (f x) (f x') = M1.dist x x')

private theorem ghDistortion_zero_isometry {S1 S2 : Type}
    (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
    (R : DirectedCorrespondence S1 S2)
    (hZero : ghDistortionBound M1 M2 R 0) :
    ∀ (x x' : S1) (y y' : S2), R.rel x y → R.rel x' y' → M1.dist x x' = M2.dist y y' := by
  intro x x' y y' hxy hx'y'
  have ⟨h12, h21⟩ := hZero x x' y y' hxy hx'y'
  rw [Cost.add_zero_right] at h12 h21
  exact Cost.le_antisymm h12 h21

private theorem ghDistortion_compose {S1 S2 S3 : Type}
    (M1 : LawvereSpace S1) (M2 : LawvereSpace S2) (M3 : LawvereSpace S3)
    (R12 : DirectedCorrespondence S1 S2) (R23 : DirectedCorrespondence S2 S3)
    (eps1 eps2 : Nat)
    (h12 : ghDistortionBound M1 M2 R12 eps1)
    (h23 : ghDistortionBound M2 M3 R23 eps2) :
    ghDistortionBound M1 M3 (composeCorrespondence R12 R23) (eps1 + eps2) := by
  intro x x' z z' hxz hx'z'
  rcases hxz with ⟨y, hxy, hyz⟩
  rcases hx'z' with ⟨y', hx'y', hy'z'⟩
  have ⟨hM1Le, hM2Le1⟩ := h12 x x' y y' hxy hx'y'
  have ⟨hM2Le3, hM3Le⟩ := h23 y y' z z' hyz hy'z'
  constructor
  · have hLift : Cost.le (Cost.add (M2.dist y y') (Cost.finite eps1))
        (Cost.add (Cost.add (M3.dist z z') (Cost.finite eps2)) (Cost.finite eps1)) :=
      Cost.add_le_add hM2Le3 (Cost.le_refl _)
    have hAssoc : Cost.add (Cost.add (M3.dist z z') (Cost.finite eps2)) (Cost.finite eps1) =
        Cost.add (M3.dist z z') (Cost.finite (eps1 + eps2)) := by
      rw [Cost.add_assoc]
      show Cost.add (M3.dist z z') (Cost.finite (eps2 + eps1)) =
        Cost.add (M3.dist z z') (Cost.finite (eps1 + eps2))
      rw [Nat.add_comm]
    rw [hAssoc] at hLift
    exact Cost.le_trans hM1Le hLift
  · have hLift : Cost.le (Cost.add (M2.dist y y') (Cost.finite eps2))
        (Cost.add (Cost.add (M1.dist x x') (Cost.finite eps1)) (Cost.finite eps2)) :=
      Cost.add_le_add hM2Le1 (Cost.le_refl _)
    have hAssoc : Cost.add (Cost.add (M1.dist x x') (Cost.finite eps1)) (Cost.finite eps2) =
        Cost.add (M1.dist x x') (Cost.finite (eps1 + eps2)) := by
      rw [Cost.add_assoc]
      rfl
    rw [hAssoc] at hLift
    exact Cost.le_trans hM3Le hLift

private theorem ghDistortion_heuristic_transport {S1 S2 : Type}
    (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
    (R : DirectedCorrespondence S1 S2) (eps : Nat)
    (hDist : ghDistortionBound M1 M2 R eps)
    (x g1 : S1) (y g2 : S2) (hxy : R.rel x y) (hg : R.rel g1 g2) :
    Cost.le (Cost.monus (M1.dist x g1) (Cost.finite eps)) (M2.dist y g2) ∧
    Cost.le (M2.dist y g2) (Cost.add (M1.dist x g1) (Cost.finite eps)) ∧
    (∀ h1 : S1 → Cost, Cost.le (h1 x) (M1.dist x g1) →
      Cost.le (Cost.monus (h1 x) (Cost.finite eps)) (M2.dist y g2)) := by
  have ⟨h12, h21⟩ := hDist x g1 y g2 hxy hg
  have hLower : Cost.le (Cost.monus (M1.dist x g1) (Cost.finite eps)) (M2.dist y g2) := by
    apply (lawvere_monus_adjunction (M1.dist x g1) (Cost.finite eps) (M2.dist y g2)).mpr
    rw [Cost.add_comm]
    exact h12
  refine ⟨hLower, h21, ?_⟩
  intro h1 hAdm
  exact Cost.le_trans (Cost.monus_le_monus_left (Cost.finite eps) hAdm) hLower

private theorem ghDistortion_infinite_separation {S1 S2 : Type}
    (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
    (R : DirectedCorrespondence S1 S2)
    (x x' : S1) (y y' : S2) (k : Nat)
    (hxy : R.rel x y) (hx'y' : R.rel x' y')
    (hFin : M1.dist x x' = Cost.finite k) (hInf : M2.dist y y' = Cost.inf) :
    ∀ eps : Nat, ¬ ghDistortionBound M1 M2 R eps := by
  intro eps hBound
  have ⟨_, h21⟩ := hBound x x' y y' hxy hx'y'
  rw [hFin, hInf] at h21
  exact h21

/-!
## 2. Executing Expansion-Metered Deterministic A* Runner
-/

/-- Result of an expansion-metered deterministic A* search run. -/
inductive SearchRunResult (α : Type) where
  | found (goal : α) (cost : Nat) (expansions : Nat) : SearchRunResult α
  | unreachable (expansions : Nat) : SearchRunResult α
  | outOfFuel (expansions : Nat) : SearchRunResult α
  deriving DecidableEq, Repr

/-- Deterministic expansion-metered A* search loop built directly on `Link.ProblemSpace`'s
    `pickMinOpen` and `astarStep`. -/
def astarRunLoop {α : Type} [DecidableEq α]
    (w : α → α → Nat) (h : α → Nat) (isGoal : α → Bool) (nbrs : α → List α) :
    Nat → Nat → AStarState α → SearchRunResult α
  | 0, expanded, _ => .outOfFuel expanded
  | fuel + 1, expanded, st =>
    match pickMinOpen st.gScore h st.openSet with
    | none => .unreachable expanded
    | some sPop =>
      if isGoal sPop then
        match st.gScore sPop with
        | .finite c => .found sPop c expanded
        | .inf => .outOfFuel expanded
      else
        astarRunLoop w h isGoal nbrs fuel (expanded + 1) (astarStep w nbrs st sPop)

/-- Run expansion-metered deterministic A* from `start` with budget `fuel`. -/
def astarRun {α : Type} [DecidableEq α]
    (w : α → α → Nat) (h : α → Nat) (isGoal : α → Bool) (nbrs : α → List α)
    (start : α) (fuel : Nat) : SearchRunResult α :=
  astarRunLoop w h isGoal nbrs fuel 0 (astarInit start)

private theorem foldl_keep_head_of_all_gt {α : Type} (gScore : α → Cost) (h : α → Nat)
    (head : α) :
    ∀ (xs : List α),
      (∀ y : α, y ∈ xs → costLeBool (astarFScore gScore h y) (astarFScore gScore h head) = false) →
      xs.foldl (fun best y =>
        if costLeBool (astarFScore gScore h y) (astarFScore gScore h best) then y else best) head = head
  | [], _ => rfl
  | y :: ys, hAll => by
    dsimp only [List.foldl]
    have hy : costLeBool (astarFScore gScore h y) (astarFScore gScore h head) = false :=
      hAll y (List.Mem.head ys)
    rw [hy]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact foldl_keep_head_of_all_gt gScore h head ys (fun z hz => hAll z (List.Mem.tail y hz))

/-!
## 3. Pillar 2: Non-Isometric Weighted Directed Family `(sourceGrid n, driftedGrid n)` (`δ = 1`)
-/

/-- State space of the `n`-stage spine-and-decoy directed network (`n + 1` spine states and `n`
    costly-return decoy states). -/
inductive GridState (n : Nat) where
  | spine (i : Fin (n + 1)) : GridState n
  | decoy (i : Fin n) : GridState n
  deriving DecidableEq, Repr

/-- Exact shortest-path distance of `sourceGrid n`:
    spine step `i → i + 1` costs `2`, branch `spine i → decoy i` costs `1`, return `decoy i → spine i`
    costs `3`. -/
def sourceGridDist (n : Nat) : GridState n → GridState n → Cost
  | .spine i, .spine j =>
    if i.val ≤ j.val then Cost.finite (2 * (j.val - i.val)) else Cost.inf
  | .spine i, .decoy j =>
    if i.val ≤ j.val then Cost.finite (2 * (j.val - i.val) + 1) else Cost.inf
  | .decoy i, .spine j =>
    if i.val ≤ j.val then Cost.finite (3 + 2 * (j.val - i.val)) else Cost.inf
  | .decoy i, .decoy j =>
    if i.val = j.val then Cost.finite 0
    else if i.val < j.val then Cost.finite (4 + 2 * (j.val - i.val))
    else Cost.inf

/-- Exact shortest-path distance of `driftedGrid n`: identical to `sourceGrid n` EXCEPT the final
    spine transition `spine (n - 1) → spine n` inflates by `+1` (weight `2` → `3`), shifting
    all non-trivial goal-reaching distances by `+1`. -/
def driftedGridDist (n : Nat) (x y : GridState n) : Cost :=
  match x, y with
  | .spine i, .spine j =>
    if i.val = j.val then Cost.finite 0
    else if i.val < j.val then
      Cost.finite (2 * (j.val - i.val) + (if j.val = n then 1 else 0))
    else Cost.inf
  | .spine i, .decoy j =>
    if i.val ≤ j.val then Cost.finite (2 * (j.val - i.val) + 1) else Cost.inf
  | .decoy i, .spine j =>
    if i.val ≤ j.val then
      Cost.finite (3 + 2 * (j.val - i.val) + (if j.val = n then 1 else 0))
    else Cost.inf
  | .decoy i, .decoy j =>
    if i.val = j.val then Cost.finite 0
    else if i.val < j.val then Cost.finite (4 + 2 * (j.val - i.val))
    else Cost.inf

private theorem sourceGridDist_triangle (n : Nat) (x y z : GridState n) :
    Cost.le (sourceGridDist n x z) (Cost.add (sourceGridDist n x y) (sourceGridDist n y z)) := by
  cases x with
  | spine i =>
    cases y with
    | spine k =>
      cases z with
      | spine j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
    | decoy k =>
      cases z with
      | spine j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split
        all_goals try split
        all_goals simp only [Cost.add, Cost.le]
        all_goals first | trivial | omega
  | decoy i =>
    cases y with
    | spine k =>
      cases z with
      | spine j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split
        all_goals try split
        all_goals simp only [Cost.add, Cost.le]
        all_goals first | trivial | omega
    | decoy k =>
      cases z with
      | spine j =>
        dsimp only [sourceGridDist]
        split <;> split <;> split
        all_goals try split
        all_goals simp only [Cost.add, Cost.le]
        all_goals first | trivial | omega
      | decoy j =>
        dsimp only [sourceGridDist]
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega

/-- Source Lawvere directed quasimetric space `sourceGrid n`. -/
def sourceGrid (n : Nat) : LawvereSpace (GridState n) where
  dist := sourceGridDist n
  zero_self x := by
    cases x with
    | spine i =>
      dsimp only [sourceGridDist]
      simp
    | decoy i =>
      dsimp only [sourceGridDist]
      simp
  triangle := sourceGridDist_triangle n

private theorem driftedGridDist_triangle (n : Nat) (x y z : GridState n) :
    Cost.le (driftedGridDist n x z) (Cost.add (driftedGridDist n x y) (driftedGridDist n y z)) := by
  cases x with
  | spine i =>
    have hi := i.isLt
    cases y with
    | spine k =>
      have hk := k.isLt
      cases z with
      | spine j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split
        · exact Cost.zero_le _
        · split
          · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
              (try split) <;> (try split) <;> (try split) <;>
              simp only [Cost.add, Cost.le] <;> first | trivial | omega
          · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
              simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega
    | decoy k =>
      have hk := k.isLt
      cases z with
      | spine j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split
        · exact Cost.zero_le _
        · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega
  | decoy i =>
    have hi := i.isLt
    cases y with
    | spine k =>
      have hk := k.isLt
      cases z with
      | spine j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split
        · exact Cost.zero_le _
        · split <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [Cost.add, Cost.le] <;> first | trivial | omega
    | decoy k =>
      have hk := k.isLt
      cases z with
      | spine j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega
      | decoy j =>
        have hj := j.isLt
        dsimp only [driftedGridDist]
        split
        · exact Cost.zero_le _
        · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [Cost.add, Cost.le] <;> first | trivial | omega

/-- Drifted Lawvere directed quasimetric space `driftedGrid n`. -/
def driftedGrid (n : Nat) : LawvereSpace (GridState n) where
  dist := driftedGridDist n
  zero_self x := by
    cases x with
    | spine i =>
      dsimp only [driftedGridDist]
      simp
    | decoy i =>
      dsimp only [driftedGridDist]
      simp
  triangle := driftedGridDist_triangle n

private theorem grid_gh_distortion_one (n : Nat) :
    ghDistortionBound (sourceGrid n) (driftedGrid n) (idCorrespondence (GridState n)) 1 := by
  intro x x' y y' hxy hx'y'
  subst hxy
  subst hx'y'
  cases x with
  | spine i =>
    cases x' with
    | spine j =>
      show Cost.le (sourceGridDist n (.spine i) (.spine j))
          (Cost.add (driftedGridDist n (.spine i) (.spine j)) (Cost.finite 1)) ∧
        Cost.le (driftedGridDist n (.spine i) (.spine j))
          (Cost.add (sourceGridDist n (.spine i) (.spine j)) (Cost.finite 1))
      dsimp only [sourceGridDist, driftedGridDist]
      constructor
      · split <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega
      · split <;> (try split) <;> (try split) <;> (try split) <;>
          simp only [Cost.add, Cost.le] <;> first | trivial | omega
    | decoy j =>
      show Cost.le (sourceGridDist n (.spine i) (.decoy j))
          (Cost.add (driftedGridDist n (.spine i) (.decoy j)) (Cost.finite 1)) ∧
        Cost.le (driftedGridDist n (.spine i) (.decoy j))
          (Cost.add (sourceGridDist n (.spine i) (.decoy j)) (Cost.finite 1))
      dsimp only [sourceGridDist, driftedGridDist]
      constructor <;> split <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
  | decoy i =>
    cases x' with
    | spine j =>
      show Cost.le (sourceGridDist n (.decoy i) (.spine j))
          (Cost.add (driftedGridDist n (.decoy i) (.spine j)) (Cost.finite 1)) ∧
        Cost.le (driftedGridDist n (.decoy i) (.spine j))
          (Cost.add (sourceGridDist n (.decoy i) (.spine j)) (Cost.finite 1))
      dsimp only [sourceGridDist, driftedGridDist]
      constructor
      · split <;> (try split) <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
      · split <;> (try split) <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
    | decoy j =>
      show Cost.le (sourceGridDist n (.decoy i) (.decoy j))
          (Cost.add (driftedGridDist n (.decoy i) (.decoy j)) (Cost.finite 1)) ∧
        Cost.le (driftedGridDist n (.decoy i) (.decoy j))
          (Cost.add (sourceGridDist n (.decoy i) (.decoy j)) (Cost.finite 1))
      dsimp only [sourceGridDist, driftedGridDist]
      constructor
      · split <;> (try split) <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega
      · split <;> (try split) <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega

private theorem sourceGridDist_finite_le (n : Nat) (x y : GridState n) (k : Nat)
    (hEq : sourceGridDist n x y = Cost.finite k) :
    k ≤ 2 * n + 3 := by
  cases x with
  | spine i =>
    have hi := i.isLt
    cases y with
    | spine j =>
      have hj := j.isLt
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · injection hEq with hk; omega
      · cases hEq
    | decoy j =>
      have hj := j.isLt
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · injection hEq with hk; omega
      · cases hEq
  | decoy i =>
    have hi := i.isLt
    cases y with
    | spine j =>
      have hj := j.isLt
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · injection hEq with hk; omega
      · cases hEq
    | decoy j =>
      have hj := j.isLt
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · injection hEq with hk; omega
      · split at hEq
        · injection hEq with hk; omega
        · cases hEq

private theorem grid_gh_distortion_not_zero_any (n : Nat) (hn : 2 ≤ n)
    (R : DirectedCorrespondence (GridState n) (GridState n)) :
    ¬ ghDistortionBound (sourceGrid n) (driftedGrid n) R 0 := by
  intro hZero
  let u : GridState n := .decoy ⟨0, by omega⟩
  let v : GridState n := .spine ⟨n, Nat.lt_succ_self n⟩
  rcases R.rightTotal u with ⟨x, hxu⟩
  rcases R.rightTotal v with ⟨y, hyv⟩
  have hEq := ghDistortion_zero_isometry (sourceGrid n) (driftedGrid n) R hZero x y u v hxu hyv
  have hD2 : (driftedGrid n).dist u v = Cost.finite (2 * n + 4) := by
    show driftedGridDist n u v = Cost.finite (2 * n + 4)
    unfold driftedGridDist
    dsimp only [u, v]
    have hLe : 0 ≤ n := Nat.zero_le n
    simp only [hLe, ↓reduceIte]
    congr 1
    omega
  rw [hD2] at hEq
  have hLe := sourceGridDist_finite_le n x y (2 * n + 4) hEq
  omega

private theorem grid_not_isometry (n : Nat) (hn : 2 ≤ n) :
    ¬ IsDirectedLawvereIsometry (sourceGrid n) (driftedGrid n) := by
  rintro ⟨f, g, _, hfg, hPres⟩
  let u : GridState n := .decoy ⟨0, by omega⟩
  let v : GridState n := .spine ⟨n, Nat.lt_succ_self n⟩
  have hD2 : (driftedGrid n).dist u v = Cost.finite (2 * n + 4) := by
    show driftedGridDist n u v = Cost.finite (2 * n + 4)
    unfold driftedGridDist
    dsimp only [u, v]
    have hLe : 0 ≤ n := Nat.zero_le n
    simp only [hLe, ↓reduceIte]
    congr 1
    omega
  have hD1 : (sourceGrid n).dist (g u) (g v) = Cost.finite (2 * n + 4) := by
    have hEq := hPres (g u) (g v)
    rw [hfg u, hfg v, hD2] at hEq
    exact hEq.symm
  have hLe := sourceGridDist_finite_le n (g u) (g v) (2 * n + 4) hD1
  omega

/-- Deterministic adjacency list of `driftedGrid n` (and `sourceGrid n`). -/
def gridNeighbors (n : Nat) : GridState n → List (GridState n)
  | .spine i =>
    if h : i.val < n then
      [.decoy ⟨i.val, h⟩, .spine ⟨i.val + 1, Nat.succ_lt_succ h⟩]
    else
      []
  | .decoy i => [.spine ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]

/-- Directed transition system induced by `gridNeighbors n`. -/
def gridSystem (n : Nat) : TransitionSystem (GridState n) where
  edge u v := v ∈ gridNeighbors n u

/-- Exact edge weights of `sourceGrid n`. -/
def sourceGridWeight (n : Nat) : GridState n → GridState n → Nat
  | .spine _, .spine _ => 2
  | .spine _, .decoy _ => 1
  | .decoy _, .spine _ => 3
  | .decoy _, .decoy _ => 0

/-- Exact edge weights of `driftedGrid n`. -/
def driftedGridWeight (n : Nat) : GridState n → GridState n → Nat
  | .spine _, .spine j => if j.val = n then 3 else 2
  | .spine _, .decoy _ => 1
  | .decoy _, .spine _ => 3
  | .decoy _, .decoy _ => 0

private theorem path_append_cost {α : Type} {G : TransitionSystem α} (w : α → α → Nat)
    {a b c : α} (p : AdmissiblePath G a b) (q : AdmissiblePath G b c) :
    (p.append q).cost w = p.cost w + q.cost w := by
  induction p with
  | nil _ =>
    exact (Nat.zero_add (q.cost w)).symm
  | cons _ rest ih =>
    show w _ _ + (rest.append q).cost w = (w _ _ + rest.cost w) + q.cost w
    rw [ih, Nat.add_assoc]

private theorem lawvere_path_lower_bound {α : Type} (G : TransitionSystem α)
    (M : LawvereSpace α) (w : α → α → Nat)
    (hEdge : ∀ u v, G.edge u v → Cost.le (M.dist u v) (Cost.finite (w u v))) :
    ∀ {u v : α} (p : AdmissiblePath G u v), Cost.le (M.dist u v) (Cost.finite (p.cost w))
  | _, _, .nil s => by
    rw [M.zero_self s]
    exact Cost.zero_le _
  | u, v, .cons (b := m) hStep rest => by
    have h1 := hEdge u m hStep
    have h2 := lawvere_path_lower_bound G M w hEdge rest
    have hTri := M.triangle u m v
    have hSum := Cost.add_le_add h1 h2
    exact Cost.le_trans hTri hSum

private theorem sourceGrid_edge_le (n : Nat) (u v : GridState n)
    (hEdge : (gridSystem n).edge u v) :
    Cost.le ((sourceGrid n).dist u v) (Cost.finite (sourceGridWeight n u v)) := by
  cases u with
  | spine i =>
    change v ∈ gridNeighbors n (GridState.spine i) at hEdge
    dsimp only [gridNeighbors] at hEdge
    split at hEdge
    · rename_i hiLt
      rcases List.mem_cons.mp hEdge with rfl | hTail
      · show Cost.le (sourceGridDist n (GridState.spine i) (GridState.decoy ⟨i.val, hiLt⟩)) (Cost.finite 1)
        dsimp only [sourceGridDist]
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Cost.le]
      · rcases List.mem_cons.mp hTail with rfl | hNil
        · show Cost.le (sourceGridDist n (GridState.spine i) (GridState.spine ⟨i.val + 1, Nat.succ_lt_succ hiLt⟩)) (Cost.finite 2)
          dsimp only [sourceGridDist]
          have hLe : i.val ≤ i.val + 1 := Nat.le_succ i.val
          simp only [hLe, ↓reduceIte, Cost.le]
          omega
        · cases hNil
    · cases hEdge
  | decoy i =>
    change v ∈ gridNeighbors n (GridState.decoy i) at hEdge
    dsimp only [gridNeighbors] at hEdge
    rcases List.mem_cons.mp hEdge with rfl | hNil
    · show Cost.le (sourceGridDist n (GridState.decoy i) (GridState.spine ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (Cost.finite 3)
      dsimp only [sourceGridDist]
      simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Cost.le]
    · cases hNil

private theorem driftedGrid_edge_le (n : Nat) (u v : GridState n)
    (hEdge : (gridSystem n).edge u v) :
    Cost.le ((driftedGrid n).dist u v) (Cost.finite (driftedGridWeight n u v)) := by
  cases u with
  | spine i =>
    change v ∈ gridNeighbors n (GridState.spine i) at hEdge
    dsimp only [gridNeighbors] at hEdge
    split at hEdge
    · rename_i hiLt
      rcases List.mem_cons.mp hEdge with rfl | hTail
      · show Cost.le (driftedGridDist n (GridState.spine i) (GridState.decoy ⟨i.val, hiLt⟩)) (Cost.finite 1)
        dsimp only [driftedGridDist]
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Cost.le]
      · rcases List.mem_cons.mp hTail with rfl | hNil
        · show Cost.le (driftedGridDist n (GridState.spine i) (GridState.spine ⟨i.val + 1, Nat.succ_lt_succ hiLt⟩))
            (Cost.finite (if i.val + 1 = n then 3 else 2))
          dsimp only [driftedGridDist]
          have hNe : i.val ≠ i.val + 1 := Nat.ne_of_lt (Nat.lt_succ_self i.val)
          have hLt : i.val < i.val + 1 := Nat.lt_succ_self i.val
          simp only [hNe, hLt, ↓reduceIte]
          split <;> simp only [Cost.le] <;> omega
        · cases hNil
    · cases hEdge
  | decoy i =>
    change v ∈ gridNeighbors n (GridState.decoy i) at hEdge
    dsimp only [gridNeighbors] at hEdge
    rcases List.mem_cons.mp hEdge with rfl | hNil
    · show Cost.le (driftedGridDist n (GridState.decoy i) (GridState.spine ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (Cost.finite 3)
      dsimp only [driftedGridDist]
      have hLe : i.val ≤ i.val := Nat.le_refl i.val
      have hNe : i.val ≠ n := Nat.ne_of_lt i.isLt
      simp only [hLe, hNe, ↓reduceIte, Nat.sub_self, Cost.le]
      omega
    · cases hNil

private theorem sourceGrid_path_lower_bound (n : Nat) (u v : GridState n)
    (p : AdmissiblePath (gridSystem n) u v) :
    Cost.le ((sourceGrid n).dist u v) (Cost.finite (p.cost (sourceGridWeight n))) :=
  lawvere_path_lower_bound (gridSystem n) (sourceGrid n) (sourceGridWeight n)
    (sourceGrid_edge_le n) p

private theorem driftedGrid_path_lower_bound (n : Nat) (u v : GridState n)
    (p : AdmissiblePath (gridSystem n) u v) :
    Cost.le ((driftedGrid n).dist u v) (Cost.finite (p.cost (driftedGridWeight n))) :=
  lawvere_path_lower_bound (gridSystem n) (driftedGrid n) (driftedGridWeight n)
    (driftedGrid_edge_le n) p

private theorem gridSpinePath_exists (n : Nat) (j : Fin (n + 1)) :
    ∀ (d : Nat) (i : Fin (n + 1)), i.val + d = j.val →
      Nonempty { p : AdmissiblePath (gridSystem n) (GridState.spine i) (GridState.spine j) //
        p.cost (sourceGridWeight n) = 2 * d ∧
        p.cost (driftedGridWeight n) =
          if j.val = n then (if d = 0 then 0 else 2 * d + 1) else 2 * d }
  | 0, i, hEq => by
    have hij : i = j := Fin.ext (by omega)
    subst hij
    refine ⟨⟨.nil (GridState.spine i), rfl, ?_⟩⟩
    show 0 = if i.val = n then (if 0 = 0 then 0 else 2 * 0 + 1) else 2 * 0
    split <;> simp
  | d + 1, i, hEq => by
    have hj := j.isLt
    have hiLt : i.val < n := by omega
    let nxt : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ hiLt⟩
    have hEdge : (gridSystem n).edge (GridState.spine i) (GridState.spine nxt) := by
      show GridState.spine nxt ∈ gridNeighbors n (GridState.spine i)
      dsimp only [gridNeighbors]
      simp only [hiLt, ↓reduceDIte]
      exact List.Mem.tail _ (List.Mem.head _)
    rcases gridSpinePath_exists n j d nxt (by dsimp only [nxt]; omega) with ⟨⟨rest, hSrc, hDrf⟩⟩
    refine ⟨⟨.cons hEdge rest, ?_, ?_⟩⟩
    · show sourceGridWeight n (GridState.spine i) (GridState.spine nxt) + rest.cost (sourceGridWeight n) = 2 * (d + 1)
      rw [hSrc]
      dsimp only [sourceGridWeight]
      omega
    · show driftedGridWeight n (GridState.spine i) (GridState.spine nxt) + rest.cost (driftedGridWeight n) = _
      rw [hDrf]
      dsimp only [driftedGridWeight, nxt]
      have hSuccNe : d + 1 ≠ 0 := Nat.succ_ne_zero d
      simp only [hSuccNe, ↓reduceIte]
      split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem sourceGrid_shortest_path_attained (n : Nat) (u v : GridState n) (k : Nat)
    (hEq : (sourceGrid n).dist u v = Cost.finite k) :
    Nonempty { p : AdmissiblePath (gridSystem n) u v // p.cost (sourceGridWeight n) = k } := by
  cases u with
  | spine i =>
    cases v with
    | spine j =>
      change sourceGridDist n (GridState.spine i) (GridState.spine j) = Cost.finite k at hEq
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · rename_i hLe
        injection hEq with hk
        rcases gridSpinePath_exists n j (j.val - i.val) i (by omega) with ⟨⟨p, hSrc, _⟩⟩
        exact ⟨⟨p, by omega⟩⟩
      · cases hEq
    | decoy j =>
      change sourceGridDist n (GridState.spine i) (GridState.decoy j) = Cost.finite k at hEq
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · rename_i hLe
        injection hEq with hk
        let sj : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        rcases gridSpinePath_exists n sj (j.val - i.val) i (by dsimp only [sj]; omega) with ⟨⟨p, hSrc, _⟩⟩
        have hEdge : (gridSystem n).edge (GridState.spine sj) (GridState.decoy j) := by
          show GridState.decoy j ∈ gridNeighbors n (GridState.spine sj)
          dsimp only [gridNeighbors, sj]
          have hjLt := j.isLt
          simp only [hjLt, ↓reduceDIte]
          exact List.Mem.head _
        refine ⟨⟨p.append (.cons hEdge (.nil (GridState.decoy j))), ?_⟩⟩
        rw [path_append_cost]
        show p.cost (sourceGridWeight n) + (1 + 0) = k
        omega
      · cases hEq
  | decoy i =>
    cases v with
    | spine j =>
      change sourceGridDist n (GridState.decoy i) (GridState.spine j) = Cost.finite k at hEq
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · rename_i hLe
        injection hEq with hk
        let si : Fin (n + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rcases gridSpinePath_exists n j (j.val - i.val) si (by dsimp only [si]; omega) with ⟨⟨p, hSrc, _⟩⟩
        have hEdge : (gridSystem n).edge (GridState.decoy i) (GridState.spine si) := by
          show GridState.spine si ∈ gridNeighbors n (GridState.decoy i)
          dsimp only [gridNeighbors]
          exact List.Mem.head _
        refine ⟨⟨.cons hEdge p, ?_⟩⟩
        show 3 + p.cost (sourceGridWeight n) = k
        omega
      · cases hEq
    | decoy j =>
      change sourceGridDist n (GridState.decoy i) (GridState.decoy j) = Cost.finite k at hEq
      dsimp only [sourceGridDist] at hEq
      split at hEq
      · rename_i hEqVal
        injection hEq with hk
        have hij : i = j := Fin.ext hEqVal
        subst hij
        exact ⟨⟨.nil (GridState.decoy i), by show 0 = k; omega⟩⟩
      · split at hEq
        · rename_i _ hLe
          injection hEq with hk
          let si : Fin (n + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let sj : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          rcases gridSpinePath_exists n sj (j.val - i.val) si (by dsimp only [si, sj]; omega) with ⟨⟨p, hSrc, _⟩⟩
          have hEdge1 : (gridSystem n).edge (GridState.decoy i) (GridState.spine si) := by
            show GridState.spine si ∈ gridNeighbors n (GridState.decoy i)
            dsimp only [gridNeighbors]
            exact List.Mem.head _
          have hEdge2 : (gridSystem n).edge (GridState.spine sj) (GridState.decoy j) := by
            show GridState.decoy j ∈ gridNeighbors n (GridState.spine sj)
            dsimp only [gridNeighbors, sj]
            have hjLt := j.isLt
            simp only [hjLt, ↓reduceDIte]
            exact List.Mem.head _
          refine ⟨⟨.cons hEdge1 (p.append (.cons hEdge2 (.nil (GridState.decoy j)))), ?_⟩⟩
          show 3 + (p.append (.cons hEdge2 (.nil (GridState.decoy j)))).cost (sourceGridWeight n) = k
          rw [path_append_cost]
          show 3 + (p.cost (sourceGridWeight n) + (1 + 0)) = k
          omega
        · cases hEq

private theorem driftedGrid_shortest_path_attained (n : Nat) (u v : GridState n) (k : Nat)
    (hEq : (driftedGrid n).dist u v = Cost.finite k) :
    Nonempty { p : AdmissiblePath (gridSystem n) u v // p.cost (driftedGridWeight n) = k } := by
  cases u with
  | spine i =>
    cases v with
    | spine j =>
      change driftedGridDist n (GridState.spine i) (GridState.spine j) = Cost.finite k at hEq
      dsimp only [driftedGridDist] at hEq
      split at hEq
      · rename_i hijEq
        injection hEq with hk
        have hij : i = j := Fin.ext hijEq
        subst hij
        exact ⟨⟨.nil (GridState.spine i), by show 0 = k; omega⟩⟩
      · split at hEq
        · rename_i _ hLt
          injection hEq with hk
          rcases gridSpinePath_exists n j (j.val - i.val) i (by omega) with ⟨⟨p, _, hDrf⟩⟩
          refine ⟨⟨p, ?_⟩⟩
          rw [hDrf]
          have hSubNe : j.val - i.val ≠ 0 := by omega
          simp only [hSubNe, ↓reduceIte]
          match Nat.decEq j.val n with
          | isTrue hjEq =>
            simp only [hjEq, ↓reduceIte] at hk ⊢
            omega
          | isFalse hjNe =>
            simp only [hjNe, ↓reduceIte] at hk ⊢
            omega
        · cases hEq
    | decoy j =>
      change driftedGridDist n (GridState.spine i) (GridState.decoy j) = Cost.finite k at hEq
      dsimp only [driftedGridDist] at hEq
      split at hEq
      · rename_i hLe
        injection hEq with hk
        let sj : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        rcases gridSpinePath_exists n sj (j.val - i.val) i (by dsimp only [sj]; omega) with ⟨⟨p, _, hDrf⟩⟩
        have hSjNe : sj.val ≠ n := Nat.ne_of_lt j.isLt
        simp only [hSjNe, ↓reduceIte] at hDrf
        have hEdge : (gridSystem n).edge (GridState.spine sj) (GridState.decoy j) := by
          show GridState.decoy j ∈ gridNeighbors n (GridState.spine sj)
          dsimp only [gridNeighbors, sj]
          have hjLt := j.isLt
          simp only [hjLt, ↓reduceDIte]
          exact List.Mem.head _
        refine ⟨⟨p.append (.cons hEdge (.nil (GridState.decoy j))), ?_⟩⟩
        rw [path_append_cost]
        show p.cost (driftedGridWeight n) + (1 + 0) = k
        omega
      · cases hEq
  | decoy i =>
    cases v with
    | spine j =>
      change driftedGridDist n (GridState.decoy i) (GridState.spine j) = Cost.finite k at hEq
      dsimp only [driftedGridDist] at hEq
      split at hEq
      · rename_i hLe
        let si : Fin (n + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rcases gridSpinePath_exists n j (j.val - i.val) si (by dsimp only [si]; omega) with ⟨⟨p, _, hDrf⟩⟩
        have hEdge : (gridSystem n).edge (GridState.decoy i) (GridState.spine si) := by
          show GridState.spine si ∈ gridNeighbors n (GridState.decoy i)
          dsimp only [gridNeighbors]
          exact List.Mem.head _
        have hiLt := i.isLt
        split at hEq
        · rename_i hjEq
          injection hEq with hk
          refine ⟨⟨.cons hEdge p, ?_⟩⟩
          show 3 + p.cost (driftedGridWeight n) = k
          rw [hDrf]
          simp only [hjEq, ↓reduceIte]
          split <;> omega
        · rename_i hjNe
          injection hEq with hk
          refine ⟨⟨.cons hEdge p, ?_⟩⟩
          show 3 + p.cost (driftedGridWeight n) = k
          rw [hDrf]
          simp only [hjNe, ↓reduceIte]
          omega
      · cases hEq
    | decoy j =>
      change driftedGridDist n (GridState.decoy i) (GridState.decoy j) = Cost.finite k at hEq
      dsimp only [driftedGridDist] at hEq
      split at hEq
      · rename_i hEqVal
        injection hEq with hk
        have hij : i = j := Fin.ext hEqVal
        subst hij
        exact ⟨⟨.nil (GridState.decoy i), by show 0 = k; omega⟩⟩
      · split at hEq
        · rename_i _ hLe
          injection hEq with hk
          let si : Fin (n + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let sj : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          rcases gridSpinePath_exists n sj (j.val - i.val) si (by dsimp only [si, sj]; omega) with ⟨⟨p, _, hDrf⟩⟩
          have hSjNe : sj.val ≠ n := Nat.ne_of_lt j.isLt
          simp only [hSjNe, ↓reduceIte] at hDrf
          have hEdge1 : (gridSystem n).edge (GridState.decoy i) (GridState.spine si) := by
            show GridState.spine si ∈ gridNeighbors n (GridState.decoy i)
            dsimp only [gridNeighbors]
            exact List.Mem.head _
          have hEdge2 : (gridSystem n).edge (GridState.spine sj) (GridState.decoy j) := by
            show GridState.decoy j ∈ gridNeighbors n (GridState.spine sj)
            dsimp only [gridNeighbors, sj]
            have hjLt := j.isLt
            simp only [hjLt, ↓reduceDIte]
            exact List.Mem.head _
          refine ⟨⟨.cons hEdge1 (p.append (.cons hEdge2 (.nil (GridState.decoy j)))), ?_⟩⟩
          show 3 + (p.append (.cons hEdge2 (.nil (GridState.decoy j)))).cost (driftedGridWeight n) = k
          rw [path_append_cost]
          show 3 + (p.cost (driftedGridWeight n) + (1 + 0)) = k
          omega
        · cases hEq

private theorem driftedGrid_start_goal_optimal (n : Nat) (hn : 2 ≤ n)
    (p : AdmissiblePath (gridSystem n) (GridState.spine ⟨0, Nat.zero_lt_succ n⟩) (GridState.spine ⟨n, Nat.lt_succ_self n⟩)) :
    2 * n + 1 ≤ p.cost (driftedGridWeight n) := by
  have hLe := driftedGrid_path_lower_bound n (GridState.spine ⟨0, Nat.zero_lt_succ n⟩) (GridState.spine ⟨n, Nat.lt_succ_self n⟩) p
  have hDist : (driftedGrid n).dist (GridState.spine ⟨0, Nat.zero_lt_succ n⟩) (GridState.spine ⟨n, Nat.lt_succ_self n⟩) =
      Cost.finite (2 * n + 1) := by
    show driftedGridDist n (GridState.spine ⟨0, Nat.zero_lt_succ n⟩) (GridState.spine ⟨n, Nat.lt_succ_self n⟩) =
      Cost.finite (2 * n + 1)
    dsimp only [driftedGridDist]
    have h0Ne : (0 : Nat) ≠ n := by omega
    have h0Lt : (0 : Nat) < n := by omega
    simp only [h0Ne, h0Lt, ↓reduceIte, Nat.sub_zero]
  rw [hDist] at hLe
  exact hLe

/-- Goal predicate for `driftedGrid n` (`spine n`). -/
def gridIsGoal (n : Nat) : GridState n → Bool
  | .spine i => decide (i.val = n)
  | .decoy _ => false

/-- Zero unguided heuristic for cold Dijkstra search. -/
def zeroGridHeuristic (n : Nat) : GridState n → Nat :=
  fun _ => 0

/-- Deflated Gromov-Hausdorff transferred heuristic `d1(x, spine n) ∸ 1` for `driftedGrid n`. -/
def deflatedGridHeuristic (n : Nat) : GridState n → Nat
  | .spine i => if i.val < n then 2 * (n - i.val) - 1 else 0
  | .decoy i => 2 * (n - i.val) + 2

private theorem deflatedGridHeuristic_eq_monus (n : Nat) (x : GridState n) :
    Cost.finite (deflatedGridHeuristic n x) =
      Cost.monus ((sourceGrid n).dist x (.spine ⟨n, Nat.lt_succ_self n⟩)) (Cost.finite 1) := by
  cases x with
  | spine i =>
    have hi := i.isLt
    unfold deflatedGridHeuristic
    show Cost.finite (if i.val < n then 2 * (n - i.val) - 1 else 0) =
      Cost.monus (sourceGridDist n (.spine i) (.spine ⟨n, Nat.lt_succ_self n⟩)) (Cost.finite 1)
    unfold sourceGridDist
    have hLe : i.val ≤ n := by omega
    simp only [hLe, ↓reduceIte, Cost.monus]
    split
    · rfl
    · congr 1; omega
  | decoy i =>
    have hi := i.isLt
    unfold deflatedGridHeuristic
    show Cost.finite (2 * (n - i.val) + 2) =
      Cost.monus (sourceGridDist n (.decoy i) (.spine ⟨n, Nat.lt_succ_self n⟩)) (Cost.finite 1)
    unfold sourceGridDist
    have hLe : i.val ≤ n := by omega
    simp only [hLe, ↓reduceIte, Cost.monus]
    congr 1
    omega

/-- Invariant tracked during guided A* execution on `driftedGrid n` at spine index `k ≤ n`. -/
private def GuidedGridInv (n k : Nat) (hk : k ≤ n) (st : AStarState (GridState n)) : Prop :=
  (∃ decoys : List (GridState n),
    st.openSet = GridState.spine ⟨k, Nat.lt_succ_of_le hk⟩ :: decoys ∧
    ∀ d : GridState n, d ∈ decoys → ∃ j : Fin n, d = GridState.decoy j ∧ j.val < k) ∧
  (∀ x : GridState n, x ∈ st.closedSet → ∃ j : Fin (n + 1), x = GridState.spine j ∧ j.val < k) ∧
  st.gScore (.spine ⟨k, Nat.lt_succ_of_le hk⟩) =
    Cost.finite (if k < n then 2 * k else 2 * n + 1) ∧
  (∀ j : Fin n, j.val < k → st.gScore (.decoy j) = Cost.finite (2 * j.val + 1)) ∧
  (∀ j : Fin n, k ≤ j.val → st.gScore (.decoy j) = Cost.inf) ∧
  (∀ j : Fin (n + 1), k < j.val → st.gScore (.spine j) = Cost.inf)

private theorem guidedGrid_step (n k : Nat) (hkLt : k < n) (st : AStarState (GridState n))
    (hInv : GuidedGridInv n k (Nat.le_of_lt hkLt) st) :
    pickMinOpen st.gScore (deflatedGridHeuristic n) st.openSet =
      some (GridState.spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩) ∧
    GuidedGridInv n (k + 1) hkLt
      (astarStep (driftedGridWeight n) (gridNeighbors n) st
        (GridState.spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩)) := by
  rcases hInv with ⟨⟨decoys, hOpen, hDecoys⟩, hClosed, hGCur, hGDecLt, hGDecGe, hGSpineGt⟩
  let cur : GridState n := .spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩
  let decK : GridState n := .decoy ⟨k, hkLt⟩
  let nxt : GridState n := .spine ⟨k + 1, Nat.succ_lt_succ hkLt⟩
  have hPick : pickMinOpen st.gScore (deflatedGridHeuristic n) st.openSet = some cur := by
    rw [hOpen]
    unfold pickMinOpen
    apply congrArg some
    apply foldl_keep_head_of_all_gt
    intro y hy
    rcases hDecoys y hy with ⟨j, rfl, hjLt⟩
    have hjN := j.isLt
    have hFY : astarFScore st.gScore (deflatedGridHeuristic n) (.decoy j) =
        Cost.finite (2 * n + 3) := by
      unfold astarFScore
      rw [hGDecLt j hjLt]
      unfold deflatedGridHeuristic
      show Cost.finite ((2 * j.val + 1) + (2 * (n - j.val) + 2)) = Cost.finite (2 * n + 3)
      congr 1
      omega
    have hFCur : astarFScore st.gScore (deflatedGridHeuristic n) cur =
        Cost.finite (2 * n - 1) := by
      unfold astarFScore
      rw [hGCur]
      simp only [hkLt, ↓reduceIte]
      dsimp only [cur, deflatedGridHeuristic]
      simp only [hkLt, ↓reduceIte]
      show Cost.finite (2 * k + (2 * (n - k) - 1)) = Cost.finite (2 * n - 1)
      congr 1
      omega
    rw [hFY, hFCur]
    show decide (2 * n + 3 ≤ 2 * n - 1) = false
    exact decide_eq_false (by omega)
  refine ⟨hPick, ?_⟩
  have hFilterDecoys : decoys.filter (fun x => decide (x ≠ cur)) = decoys := by
    apply List.filter_eq_self.mpr
    intro y hy
    rcases hDecoys y hy with ⟨j, rfl, _⟩
    exact decide_eq_true (by dsimp only [cur]; intro hEq; cases hEq)
  have hFilterOpen : st.openSet.filter (fun x => decide (x ≠ cur)) = decoys := by
    rw [hOpen, List.filter_cons]
    have hSelf : decide (cur ≠ cur) = false := decide_eq_false (fun h => h rfl)
    rw [hSelf]
    exact hFilterDecoys
  have hNbrsCur : gridNeighbors n cur = [decK, nxt] := by
    unfold gridNeighbors
    dsimp only [cur, decK, nxt]
    simp only [hkLt, ↓reduceDIte]
  have hDecKNotClosed : decK ∉ (cur :: st.closedSet) := by
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hIn
    · dsimp only [decK, cur] at hEq
      cases hEq
    · rcases hClosed decK hIn with ⟨j, hEq, _⟩
      dsimp only [decK] at hEq
      cases hEq
  have hDecKNotOpen : decK ∉ decoys := by
    intro hMem
    rcases hDecoys decK hMem with ⟨j, hEq, hjLt⟩
    dsimp only [decK] at hEq
    injection hEq with hFin
    have hVal : k = j.val := congrArg Fin.val hFin
    omega
  have hNxtNotClosed : nxt ∉ (cur :: st.closedSet) := by
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hIn
    · dsimp only [nxt, cur] at hEq
      injection hEq with hFin
      have hVal : k + 1 = k := congrArg Fin.val hFin
      omega
    · rcases hClosed nxt hIn with ⟨j, hEq, hjLt⟩
      dsimp only [nxt] at hEq
      injection hEq with hFin
      have hVal : k + 1 = j.val := congrArg Fin.val hFin
      omega
  have hNxtNeDec : nxt ≠ decK := by
    dsimp only [nxt, decK]
    intro hEq
    cases hEq
  have hNxtNotOpen : nxt ∉ (decK :: decoys) := by
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hIn
    · exact hNxtNeDec hEq
    · rcases hDecoys nxt hIn with ⟨j, hEq, _⟩
      dsimp only [nxt] at hEq
      cases hEq
  have hStepUnfold : astarStep (driftedGridWeight n) (gridNeighbors n) st cur =
      let g1 : GridState n → Cost := fun x =>
        if x = decK then Cost.min (st.gScore decK) (Cost.add (st.gScore cur) (Cost.finite (driftedGridWeight n cur decK)))
        else st.gScore x
      let g2 : GridState n → Cost := fun x =>
        if x = nxt then Cost.min (g1 nxt) (Cost.add (st.gScore cur) (Cost.finite (driftedGridWeight n cur nxt)))
        else g1 x
      { gScore := g2
        openSet := nxt :: decK :: decoys
        closedSet := cur :: st.closedSet } := by
    unfold astarStep
    rw [hFilterOpen, hNbrsCur]
    unfold astarRelaxList
    simp only [hDecKNotClosed, hDecKNotOpen, ↓reduceIte]
    unfold astarRelaxList
    simp only [hNxtNotClosed, hNxtNotOpen, ↓reduceIte]
    rfl
  rw [hStepUnfold]
  dsimp only
  refine ⟨⟨decK :: decoys, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    cases hd with
    | head => exact ⟨⟨k, hkLt⟩, rfl, Nat.lt_succ_self k⟩
    | tail _ hIn =>
      rcases hDecoys d hIn with ⟨j, rfl, hjLt⟩
      exact ⟨j, rfl, Nat.lt_succ_of_lt hjLt⟩
  · intro x hx
    cases hx with
    | head => exact ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩, rfl, Nat.lt_succ_self k⟩
    | tail _ hIn =>
      rcases hClosed x hIn with ⟨j, rfl, hjLt⟩
      exact ⟨j, rfl, Nat.lt_succ_of_lt hjLt⟩
  · have hEqNxt : GridState.spine ⟨k + 1, Nat.succ_lt_succ hkLt⟩ = nxt := rfl
    simp only [hEqNxt, ↓reduceIte]
    simp only [hNxtNeDec, ↓reduceIte]
    rw [hGSpineGt ⟨k + 1, Nat.succ_lt_succ hkLt⟩ (Nat.lt_succ_self k), hGCur]
    simp only [hkLt, ↓reduceIte, Cost.min, Cost.add]
    have hW : driftedGridWeight n cur nxt = if k + 1 = n then 3 else 2 := rfl
    rw [hW]
    split <;> split <;> congr 1 <;> omega
  · intro j hjLt
    have hNeNxt : GridState.decoy j ≠ nxt := by
      dsimp only [nxt]
      intro hEq
      cases hEq
    simp only [hNeNxt, ↓reduceIte]
    match Nat.decEq j.val k with
    | isTrue hjk =>
      have hEqDec : GridState.decoy j = decK := by
        apply congrArg GridState.decoy
        exact Fin.ext hjk
      rw [hEqDec]
      simp only [↓reduceIte]
      rw [hGDecGe ⟨k, hkLt⟩ (Nat.le_refl k), hGCur]
      simp only [hkLt, ↓reduceIte, Cost.min, Cost.add]
      have hW : driftedGridWeight n cur decK = 1 := rfl
      rw [hW]
      congr 1
      omega
    | isFalse hjk =>
      have hNeDec : GridState.decoy j ≠ decK := by
        dsimp only [decK]
        intro hEq
        injection hEq with hFin
        have hVal : j.val = k := congrArg Fin.val hFin
        exact hjk hVal
      simp only [hNeDec, ↓reduceIte]
      exact hGDecLt j (by omega)
  · intro j hjGe
    have hNeNxt : GridState.decoy j ≠ nxt := by
      dsimp only [nxt]
      intro hEq
      cases hEq
    have hNeDec : GridState.decoy j ≠ decK := by
      dsimp only [decK]
      intro hEq
      injection hEq with hFin
      have hVal : j.val = k := congrArg Fin.val hFin
      omega
    simp only [hNeNxt, hNeDec, ↓reduceIte]
    exact hGDecGe j (by omega)
  · intro j hjGt
    have hNeNxt : GridState.spine j ≠ nxt := by
      dsimp only [nxt]
      intro hEq
      injection hEq with hFin
      have hVal : j.val = k + 1 := congrArg Fin.val hFin
      omega
    have hNeDec : GridState.spine j ≠ decK := by
      dsimp only [decK]
      intro hEq
      cases hEq
    simp only [hNeNxt, hNeDec, ↓reduceIte]
    exact hGSpineGt j (by omega)

private theorem guidedGrid_run_from (n : Nat) :
    ∀ (rem k extra : Nat) (hk : k + rem = n) (st : AStarState (GridState n)),
      GuidedGridInv n k (by omega) st →
      astarRunLoop (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) (rem + 1 + extra) k st =
        .found (.spine ⟨n, Nat.lt_succ_self n⟩) (2 * n + 1) n
  | 0, k, extra, hk, st, hInv => by
    have hkEq : k = n := by omega
    subst k
    rcases hInv with ⟨⟨decoys, hOpen, hDecoys⟩, _, hGCur, hGDecLt, _, _⟩
    let goal : GridState n := .spine ⟨n, Nat.lt_succ_self n⟩
    have hPick : pickMinOpen st.gScore (deflatedGridHeuristic n) st.openSet = some goal := by
      rw [hOpen]
      unfold pickMinOpen
      apply congrArg some
      apply foldl_keep_head_of_all_gt
      intro y hy
      rcases hDecoys y hy with ⟨j, rfl, hjLt⟩
      have hFY : astarFScore st.gScore (deflatedGridHeuristic n) (.decoy j) =
          Cost.finite (2 * n + 3) := by
        unfold astarFScore
        rw [hGDecLt j hjLt]
        unfold deflatedGridHeuristic
        show Cost.finite ((2 * j.val + 1) + (2 * (n - j.val) + 2)) = Cost.finite (2 * n + 3)
        congr 1
        omega
      have hFGoal : astarFScore st.gScore (deflatedGridHeuristic n) goal =
          Cost.finite (2 * n + 1) := by
        unfold astarFScore
        rw [hGCur]
        have hNotLt : ¬ (n < n) := Nat.lt_irrefl n
        simp only [hNotLt, ↓reduceIte]
        dsimp only [goal, deflatedGridHeuristic]
        simp only [hNotLt, ↓reduceIte]
        show Cost.finite (2 * n + 1 + 0) = Cost.finite (2 * n + 1)
        congr 1
      rw [hFY, hFGoal]
      show decide (2 * n + 3 ≤ 2 * n + 1) = false
      exact decide_eq_false (by omega)
    have hFuel : 0 + 1 + extra = extra + 1 := by omega
    rw [hFuel]
    unfold astarRunLoop
    rw [hPick]
    dsimp only
    have hIsG : gridIsGoal n goal = true := by
      show decide (n = n) = true
      simp
    rw [hIsG]
    simp only [↓reduceIte]
    rw [hGCur]
    have hNotLt : ¬ (n < n) := Nat.lt_irrefl n
    simp only [hNotLt, ↓reduceIte]
    rfl
  | rem + 1, k, extra, hk, st, hInv => by
    have hkLt : k < n := by omega
    have ⟨hPick, hNextInv⟩ := guidedGrid_step n k hkLt st hInv
    have hFuel : (rem + 1) + 1 + extra = (rem + 1 + extra) + 1 := by omega
    rw [hFuel]
    unfold astarRunLoop
    rw [hPick]
    dsimp only
    have hNotGoal : gridIsGoal n (.spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩) = false := by
      show decide (k = n) = false
      exact decide_eq_false (by omega)
    rw [hNotGoal]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact guidedGrid_run_from n rem (k + 1) extra (by omega) _ hNextInv

private theorem guidedGrid_init_inv (n : Nat) (hn : 2 ≤ n) :
    GuidedGridInv n 0 (Nat.zero_le n) (astarInit (.spine ⟨0, Nat.zero_lt_succ n⟩)) := by
  refine ⟨⟨[], rfl, (fun _ h => by cases h)⟩, (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
  · unfold astarInit
    have h0Lt : 0 < n := by omega
    simp [h0Lt]
  · intro j hj
    omega
  · intro j _
    unfold astarInit
    simp
  · intro j hj
    unfold astarInit
    dsimp only
    have hNe : GridState.spine j ≠ GridState.spine ⟨0, Nat.zero_lt_succ n⟩ := by
      intro hEq
      injection hEq with hFin
      have hVal : j.val = 0 := congrArg Fin.val hFin
      omega
    simp only [hNe, ↓reduceIte]

/-- Invariant tracked during cold unguided Dijkstra execution on `driftedGrid n` at spine index `k ≤ n`. -/
private def ColdGridInv (n k : Nat) (hk : k ≤ n) (st : AStarState (GridState n)) : Prop :=
  st.openSet = [GridState.spine ⟨k, Nat.lt_succ_of_le hk⟩] ∧
  (∀ j : Fin (n + 1), j.val < k → GridState.spine j ∈ st.closedSet) ∧
  (∀ j : Fin (n + 1), k ≤ j.val → GridState.spine j ∉ st.closedSet) ∧
  (∀ j : Fin n, k ≤ j.val → GridState.decoy j ∉ st.closedSet) ∧
  st.gScore (.spine ⟨k, Nat.lt_succ_of_le hk⟩) =
    Cost.finite (if k < n then 2 * k else 2 * n + 1) ∧
  (∀ j : Fin n, k ≤ j.val → st.gScore (.decoy j) = Cost.inf) ∧
  (∀ j : Fin (n + 1), k < j.val → st.gScore (.spine j) = Cost.inf)

private theorem coldGrid_two_steps (n k : Nat) (hkLt : k < n) (st : AStarState (GridState n))
    (hInv : ColdGridInv n k (Nat.le_of_lt hkLt) st) :
    let cur : GridState n := .spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩
    let decK : GridState n := .decoy ⟨k, hkLt⟩
    let st1 := astarStep (driftedGridWeight n) (gridNeighbors n) st cur
    let st2 := astarStep (driftedGridWeight n) (gridNeighbors n) st1 decK
    pickMinOpen st.gScore (zeroGridHeuristic n) st.openSet = some cur ∧
    pickMinOpen st1.gScore (zeroGridHeuristic n) st1.openSet = some decK ∧
    ColdGridInv n (k + 1) hkLt st2 := by
  rcases hInv with ⟨hOpen, hClSpineLt, hClSpineGe, hClDecGe, hGCur, hGDecGe, hGSpineGt⟩
  let cur : GridState n := .spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩
  let decK : GridState n := .decoy ⟨k, hkLt⟩
  let nxt : GridState n := .spine ⟨k + 1, Nat.succ_lt_succ hkLt⟩
  have hPick1 : pickMinOpen st.gScore (zeroGridHeuristic n) st.openSet = some cur := by
    rw [hOpen]
    rfl
  have hFilter1 : st.openSet.filter (fun x => decide (x ≠ cur)) = [] := by
    rw [hOpen, List.filter_cons]
    have hSelf : decide (cur ≠ cur) = false := decide_eq_false (fun h => h rfl)
    rw [hSelf]
    rfl
  have hNbrsCur : gridNeighbors n cur = [decK, nxt] := by
    unfold gridNeighbors
    dsimp only [cur, decK, nxt]
    simp only [hkLt, ↓reduceDIte]
  have hDecNotCl : decK ∉ (cur :: st.closedSet) := by
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hIn
    · dsimp only [decK, cur] at hEq
      cases hEq
    · exact hClDecGe ⟨k, hkLt⟩ (Nat.le_refl k) hIn
  have hNxtNotCl : nxt ∉ (cur :: st.closedSet) := by
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hIn
    · dsimp only [nxt, cur] at hEq
      injection hEq with hFin
      have hVal : k + 1 = k := congrArg Fin.val hFin
      omega
    · exact hClSpineGe ⟨k + 1, Nat.succ_lt_succ hkLt⟩ (Nat.le_succ k) hIn
  have hNxtNeDec : nxt ≠ decK := by
    dsimp only [nxt, decK]
    intro hEq
    cases hEq
  have hNxtNotOpen1 : nxt ∉ ([decK] : List (GridState n)) := by
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hIn
    · exact hNxtNeDec hEq
    · cases hIn
  let g1 : GridState n → Cost := fun x =>
    if x = decK then Cost.min (st.gScore decK) (Cost.add (st.gScore cur) (Cost.finite (driftedGridWeight n cur decK)))
    else st.gScore x
  let g2 : GridState n → Cost := fun x =>
    if x = nxt then Cost.min (g1 nxt) (Cost.add (st.gScore cur) (Cost.finite (driftedGridWeight n cur nxt)))
    else g1 x
  have hSt1Eq : astarStep (driftedGridWeight n) (gridNeighbors n) st cur =
      { gScore := g2, openSet := [nxt, decK], closedSet := cur :: st.closedSet } := by
    unfold astarStep
    rw [hFilter1, hNbrsCur]
    unfold astarRelaxList
    simp only [hDecNotCl, List.not_mem_nil, ↓reduceIte]
    unfold astarRelaxList
    simp only [hNxtNotCl, hNxtNotOpen1, ↓reduceIte]
    rfl
  have hG2Dec : g2 decK = Cost.finite (2 * k + 1) := by
    dsimp only [g2, g1]
    have hDecNeNxt : decK ≠ nxt := fun h => hNxtNeDec h.symm
    simp only [hDecNeNxt, ↓reduceIte]
    rw [hGDecGe ⟨k, hkLt⟩ (Nat.le_refl k), hGCur]
    simp only [hkLt, ↓reduceIte, Cost.min, Cost.add]
    have hW : driftedGridWeight n cur decK = 1 := rfl
    rw [hW]
  have hG2Nxt : g2 nxt = Cost.finite (if k + 1 < n then 2 * (k + 1) else 2 * n + 1) := by
    dsimp only [g2, g1]
    simp only [hNxtNeDec, ↓reduceIte]
    rw [hGSpineGt ⟨k + 1, Nat.succ_lt_succ hkLt⟩ (Nat.lt_succ_self k), hGCur]
    simp only [hkLt, ↓reduceIte, Cost.min, Cost.add]
    have hW : driftedGridWeight n cur nxt = if k + 1 = n then 3 else 2 := rfl
    rw [hW]
    split <;> split <;> congr 1 <;> omega
  have hPick2 : pickMinOpen (astarStep (driftedGridWeight n) (gridNeighbors n) st cur).gScore
      (zeroGridHeuristic n)
      (astarStep (driftedGridWeight n) (gridNeighbors n) st cur).openSet = some decK := by
    rw [hSt1Eq]
    unfold pickMinOpen astarFScore zeroGridHeuristic
    dsimp only [List.foldl]
    have hCmp : costLeBool (Cost.add (g2 decK) (Cost.finite 0))
        (Cost.add (g2 nxt) (Cost.finite 0)) = true := by
      rw [hG2Dec, hG2Nxt]
      simp only [Cost.add, Nat.add_zero, costLeBool]
      apply decide_eq_true
      split <;> omega
    simp only [hCmp, ↓reduceIte]
  have hSt2Eq : astarStep (driftedGridWeight n) (gridNeighbors n)
      (astarStep (driftedGridWeight n) (gridNeighbors n) st cur) decK =
      { gScore := g2, openSet := [nxt], closedSet := decK :: cur :: st.closedSet } := by
    rw [hSt1Eq]
    unfold astarStep
    have hFilter2 : ([nxt, decK] : List (GridState n)).filter (fun x => decide (x ≠ decK)) = [nxt] := by
      simp only [List.filter_cons, List.filter_nil]
      have hT : decide (nxt ≠ decK) = true := decide_eq_true hNxtNeDec
      have hF : decide (decK ≠ decK) = false := decide_eq_false (fun h => h rfl)
      rw [hT, hF]
      rfl
    rw [hFilter2]
    have hNbrsDec : gridNeighbors n decK = [cur] := rfl
    rw [hNbrsDec]
    have hCurCl : cur ∈ (decK :: cur :: st.closedSet) := List.Mem.tail decK (List.Mem.head _)
    unfold astarRelaxList
    simp only [hCurCl, ↓reduceIte]
    rfl
  refine ⟨hPick1, hPick2, ?_⟩
  rw [hSt2Eq]
  refine ⟨rfl, ?_, ?_, ?_, hG2Nxt, ?_, ?_⟩
  · intro j hjLt
    match Nat.decEq j.val k with
    | isTrue hjk =>
      have hEq : GridState.spine j = cur := by
        apply congrArg GridState.spine
        exact Fin.ext hjk
      rw [hEq]
      exact List.Mem.tail decK (List.Mem.head _)
    | isFalse hjk =>
      exact List.Mem.tail decK (List.Mem.tail cur (hClSpineLt j (by omega)))
  · intro j hjGe hMem
    rcases List.mem_cons.mp hMem with hEq1 | hIn1
    · dsimp only [decK] at hEq1
      cases hEq1
    · rcases List.mem_cons.mp hIn1 with hEq2 | hIn2
      · dsimp only [cur] at hEq2
        injection hEq2 with hFin
        have hVal : j.val = k := congrArg Fin.val hFin
        omega
      · exact hClSpineGe j (by omega) hIn2
  · intro j hjGe hMem
    rcases List.mem_cons.mp hMem with hEq1 | hIn1
    · dsimp only [decK] at hEq1
      injection hEq1 with hFin
      have hVal : j.val = k := congrArg Fin.val hFin
      omega
    · rcases List.mem_cons.mp hIn1 with hEq2 | hIn2
      · dsimp only [cur] at hEq2
        cases hEq2
      · exact hClDecGe j (by omega) hIn2
  · intro j hjGe
    dsimp only [g2, g1]
    have hNeNxt : GridState.decoy j ≠ nxt := by
      dsimp only [nxt]
      intro hEq
      cases hEq
    have hNeDec : GridState.decoy j ≠ decK := by
      dsimp only [decK]
      intro hEq
      injection hEq with hFin
      have hVal : j.val = k := congrArg Fin.val hFin
      omega
    simp only [hNeNxt, hNeDec, ↓reduceIte]
    exact hGDecGe j (by omega)
  · intro j hjGt
    dsimp only [g2, g1]
    have hNeNxt : GridState.spine j ≠ nxt := by
      dsimp only [nxt]
      intro hEq
      injection hEq with hFin
      have hVal : j.val = k + 1 := congrArg Fin.val hFin
      omega
    have hNeDec : GridState.spine j ≠ decK := by
      dsimp only [decK]
      intro hEq
      cases hEq
    simp only [hNeNxt, hNeDec, ↓reduceIte]
    exact hGSpineGt j (by omega)

private theorem coldGrid_run_found (n : Nat) :
    ∀ (rem k : Nat) (hk : k + rem = n) (st : AStarState (GridState n)),
      ColdGridInv n k (by omega) st →
      astarRunLoop (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) (2 * rem + 1) (2 * k) st =
        .found (.spine ⟨n, Nat.lt_succ_self n⟩) (2 * n + 1) (2 * n)
  | 0, k, hk, st, hInv => by
    have hkEq : k = n := by omega
    subst k
    rcases hInv with ⟨hOpen, _, _, _, hGCur, _, _⟩
    unfold astarRunLoop
    rw [hOpen]
    dsimp only [pickMinOpen, List.foldl]
    have hIsG : gridIsGoal n (.spine ⟨n, Nat.lt_succ_self n⟩) = true := by
      show decide (n = n) = true
      simp
    rw [hIsG]
    simp only [↓reduceIte]
    rw [hGCur]
    have hNotLt : ¬ (n < n) := Nat.lt_irrefl n
    simp only [hNotLt, ↓reduceIte]
  | rem + 1, k, hk, st, hInv => by
    have hkLt : k < n := by omega
    have ⟨hPick1, hPick2, hNextInv⟩ := coldGrid_two_steps n k hkLt st hInv
    have hFuel : 2 * (rem + 1) + 1 = ((2 * rem + 1) + 1) + 1 := by omega
    rw [hFuel]
    unfold astarRunLoop
    rw [hPick1]
    dsimp only
    have hNotG1 : gridIsGoal n (.spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩) = false := by
      show decide (k = n) = false
      exact decide_eq_false (by omega)
    rw [hNotG1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold astarRunLoop
    rw [hPick2]
    dsimp only
    have hNotG2 : gridIsGoal n (.decoy ⟨k, hkLt⟩) = false := rfl
    rw [hNotG2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hExp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hExp]
    exact coldGrid_run_found n rem (k + 1) (by omega) _ hNextInv

private theorem coldGrid_run_outOfFuel (n : Nat) :
    ∀ (fuel k : Nat) (hk : k ≤ n) (_hSmall : fuel ≤ 2 * (n - k)) (st : AStarState (GridState n)),
      ColdGridInv n k hk st →
      astarRunLoop (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) fuel (2 * k) st = .outOfFuel (2 * k + fuel)
  | 0, k, _, _, _, _ => by
    unfold astarRunLoop
    rw [Nat.add_zero]
  | 1, k, hk, _hSmall, st, hInv => by
    have hkLt : k < n := by omega
    have ⟨hPick1, _, _⟩ := coldGrid_two_steps n k hkLt st hInv
    unfold astarRunLoop
    rw [hPick1]
    dsimp only
    have hNotG1 : gridIsGoal n (.spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩) = false := by
      show decide (k = n) = false
      exact decide_eq_false (by omega)
    rw [hNotG1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  | fuel + 2, k, hk, hSmall, st, hInv => by
    have hkLt : k < n := by omega
    have ⟨hPick1, hPick2, hNextInv⟩ := coldGrid_two_steps n k hkLt st hInv
    unfold astarRunLoop
    rw [hPick1]
    dsimp only
    have hNotG1 : gridIsGoal n (.spine ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩) = false := by
      show decide (k = n) = false
      exact decide_eq_false (by omega)
    rw [hNotG1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold astarRunLoop
    rw [hPick2]
    dsimp only
    have hNotG2 : gridIsGoal n (.decoy ⟨k, hkLt⟩) = false := rfl
    rw [hNotG2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hExp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hExp]
    have hRec := coldGrid_run_outOfFuel n fuel (k + 1) hkLt (by omega) _ hNextInv
    rw [hRec]
    congr 1
    omega

private theorem coldGrid_init_inv (n : Nat) (hn : 2 ≤ n) :
    ColdGridInv n 0 (Nat.zero_le n) (astarInit (.spine ⟨0, Nat.zero_lt_succ n⟩)) := by
  refine ⟨rfl, (fun j hj => by omega), (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_, ?_, ?_⟩
  · unfold astarInit
    have h0Lt : 0 < n := by omega
    simp [h0Lt]
  · intro j _
    unfold astarInit
    simp
  · intro j hj
    unfold astarInit
    dsimp only
    have hNe : GridState.spine j ≠ GridState.spine ⟨0, Nat.zero_lt_succ n⟩ := by
      intro hEq
      injection hEq with hFin
      have hVal : j.val = 0 := congrArg Fin.val hFin
      omega
    simp only [hNe, ↓reduceIte]

/-!
## 4. Pillar 3: Sharp Unit-Distortion Cliff Counterexample (`δ = 1`)
-/

/-- Source action graph of the unit-distortion cliff family (`n + 1` states `0 .. n`, shared action
    alphabet `Fin (n + 3)`): actions `0 .. n - 1` advance `i → i + 1` at unit cost, while detour
    actions `n, n + 1, n + 2` are unavailable (`none`). -/
def cliffSourceGraph (n : Nat) : DetGraph (Fin (n + 1)) (Fin (n + 3)) where
  next s a :=
    if h : s.val < n ∧ s.val = a.val then
      some ⟨s.val + 1, Nat.succ_lt_succ h.1⟩
    else
      none
  cost _ _ := 1

/-- Source deterministic problem `cliffSource n` (start `0`, goal `n`). -/
def cliffSource (n : Nat) : DetProblem (Fin (n + 1)) (Fin (n + 3)) where
  graph := cliffSourceGraph n
  current := ⟨0, Nat.zero_lt_succ n⟩
  desired s := decide (s.val = n)

/-- Canonical `n`-step solution plan `[0, 1, ..., n - 1]` for `cliffSource n`. -/
def cliffPlanFrom (n : Nat) : (remaining : Nat) → remaining ≤ n → List (Fin (n + 3))
  | 0, _ => []
  | r + 1, hLe => ⟨n - (r + 1), by omega⟩ :: cliffPlanFrom n r (by omega)

/-- Canonical `n`-step solution plan for `cliffSource n`. -/
def cliffSourcePlan (n : Nat) : List (Fin (n + 3)) :=
  cliffPlanFrom n n (Nat.le_refl n)

/-- Target action graph of the unit-distortion cliff family (`n + 2` states: `0 .. n` plus
    verification detour state `n + 1`, shared action alphabet `Fin (n + 3)`):
    - actions `0 .. n - 2` remain intact (`i → i + 1`),
    - action `n - 1` is severed (`none`),
    - action `n` enters the detour `(n - 1) → (n + 1)` at cost `1`,
    - action `n + 1` exits the detour `(n + 1) → n` at cost `1`,
    - action `n + 2` rolls back `(n + 1) → (n - 1)` at cost `1` (preserving exact `δ = 1`
      directed quasimetric distortion!). -/
def cliffTargetGraph (n : Nat) : DetGraph (Fin (n + 2)) (Fin (n + 3)) where
  next s a :=
    if h : s.val + 1 < n ∧ s.val = a.val then
      some ⟨s.val + 1, by omega⟩
    else if s.val + 1 = n ∧ a.val = n then
      some ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    else if s.val = n + 1 ∧ a.val = n + 1 then
      some ⟨n, by omega⟩
    else if hRoll : s.val = n + 1 ∧ a.val = n + 2 ∧ 1 ≤ n then
      some ⟨n - 1, by omega⟩
    else
      none
  cost _ _ := 1

/-- Target deterministic problem `cliffTarget n` (start `0`, goal `n`). -/
def cliffTarget (n : Nat) : DetProblem (Fin (n + 2)) (Fin (n + 3)) where
  graph := cliffTargetGraph n
  current := ⟨0, by omega⟩
  desired s := decide (s.val = n)

/-- Exact shortest-path directed Lawvere quasimetric of `cliffSource n`. -/
def cliffSourceDist (n : Nat) (x y : Fin (n + 1)) : Cost :=
  if x.val ≤ y.val then Cost.finite (y.val - x.val) else Cost.inf

/-- Exact shortest-path directed Lawvere quasimetric of `cliffTarget n`:
    states `0 .. n - 1` advance sequentially; `(n - 1) ↔ detour` has bidirectional unit cost;
    `detour → n` has cost `1`; state `n` is absorbing. -/
def cliffTargetDist (n : Nat) (u v : Fin (n + 2)) : Cost :=
  if u.val = v.val then Cost.finite 0
  else if u.val < n then
    if v.val < n then
      if u.val ≤ v.val then Cost.finite (v.val - u.val) else Cost.inf
    else if v.val = n + 1 then
      Cost.finite (n - u.val)
    else
      Cost.finite (n - u.val + 1)
  else if u.val = n + 1 then
    if v.val + 1 = n then Cost.finite 1
    else if v.val = n then Cost.finite 1
    else Cost.inf
  else
    Cost.inf

/-- `LawvereSpace` for `cliffSource n`. -/
def cliffSourceMetric (n : Nat) : LawvereSpace (Fin (n + 1)) where
  dist := cliffSourceDist n
  zero_self x := by
    dsimp only [cliffSourceDist]
    simp
  triangle x y z := by
    dsimp only [cliffSourceDist]
    split <;> split <;> split <;> simp only [Cost.add, Cost.le] <;> first | trivial | omega

/-- `LawvereSpace` for `cliffTarget n` (`n ≥ 2`). -/
def cliffTargetMetric (n : Nat) : LawvereSpace (Fin (n + 2)) where
  dist := cliffTargetDist n
  zero_self x := by
    dsimp only [cliffTargetDist]
    simp
  triangle x y z := by
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    match Nat.decEq x.val z.val with
    | isTrue hxz =>
      have hEq : cliffTargetDist n x z = Cost.finite 0 := by
        dsimp only [cliffTargetDist]
        simp only [hxz, ↓reduceIte]
      rw [hEq]
      exact Cost.zero_le _
    | isFalse hxz =>
      match Nat.decEq x.val y.val with
      | isTrue hxy =>
        have hXY : y = x := Fin.ext hxy.symm
        subst hXY
        have hEq : cliffTargetDist n y y = Cost.finite 0 := by
          dsimp only [cliffTargetDist]
          simp
        rw [hEq, Cost.add_zero_left]
        exact Cost.le_refl _
      | isFalse hxy =>
        match Nat.decEq y.val z.val with
        | isTrue hyz =>
          have hYZ : z = y := Fin.ext hyz.symm
          subst hYZ
          have hEq : cliffTargetDist n z z = Cost.finite 0 := by
            dsimp only [cliffTargetDist]
            simp
          rw [hEq, Cost.add_zero_right]
          exact Cost.le_refl _
        | isFalse hyz =>
          dsimp only [cliffTargetDist]
          simp only [hxz, hxy, hyz, ↓reduceIte]
          split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [Cost.add, Cost.le] <;> first | trivial | omega

/-- Total surjective correspondence between `cliffSource n` (`Fin (n + 1)`) and `cliffTarget n`
    (`Fin (n + 2)`): relates every `i ↔ i` (`0 ≤ i ≤ n`) and also `(n - 1) ↔ detour (n + 1)`. -/
def cliffCorrespondence (n : Nat) (hn : 2 ≤ n) :
    DirectedCorrespondence (Fin (n + 1)) (Fin (n + 2)) where
  rel x y := y.val = x.val ∨ (x.val + 1 = n ∧ y.val = n + 1)
  leftTotal x := ⟨⟨x.val, by omega⟩, Or.inl rfl⟩
  rightTotal y :=
    if h : y.val ≤ n then
      ⟨⟨y.val, by omega⟩, Or.inl rfl⟩
    else
      ⟨⟨n - 1, by omega⟩, Or.inr ⟨by dsimp only; omega, by have hy := y.isLt; omega⟩⟩

private theorem cliff_gh_distortion_one (n : Nat) (hn : 2 ≤ n) :
    ghDistortionBound (cliffSourceMetric n) (cliffTargetMetric n) (cliffCorrespondence n hn) 1 := by
  intro x x' y y' hxy hx'y'
  have hx := x.isLt
  have hx' := x'.isLt
  have hy := y.isLt
  have hy' := y'.isLt
  show Cost.le (cliffSourceDist n x x') (Cost.add (cliffTargetDist n y y') (Cost.finite 1)) ∧
    Cost.le (cliffTargetDist n y y') (Cost.add (cliffSourceDist n x x') (Cost.finite 1))
  dsimp only [cliffSourceDist, cliffTargetDist]
  rcases hxy with hxyEq | ⟨hxPen, hyDet⟩ <;> rcases hx'y' with hx'y'Eq | ⟨hx'Pen, hy'Det⟩
  · constructor
    · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
    · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
  · constructor
    · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
    · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
  · constructor
    · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
    · split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
  · constructor
    · split <;> (try split) <;> simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega
    · split <;> (try split) <;> simp only [Cost.add, Cost.le] <;> first | trivial | exact False.elim (by omega) | omega

private theorem cliffSourceDist_finite_le (n : Nat) (x y : Fin (n + 1)) (k : Nat)
    (hEq : cliffSourceDist n x y = Cost.finite k) :
    k ≤ n := by
  have hx := x.isLt
  have hy := y.isLt
  dsimp only [cliffSourceDist] at hEq
  split at hEq
  · injection hEq with hk; omega
  · cases hEq

private theorem cliff_gh_distortion_not_zero_any (n : Nat) (hn : 2 ≤ n)
    (R : DirectedCorrespondence (Fin (n + 1)) (Fin (n + 2))) :
    ¬ ghDistortionBound (cliffSourceMetric n) (cliffTargetMetric n) R 0 := by
  intro hZero
  let u : Fin (n + 2) := ⟨0, by omega⟩
  let v : Fin (n + 2) := ⟨n, by omega⟩
  rcases R.rightTotal u with ⟨x, hxu⟩
  rcases R.rightTotal v with ⟨y, hyv⟩
  have hEq := ghDistortion_zero_isometry (cliffSourceMetric n) (cliffTargetMetric n) R hZero x y u v hxu hyv
  have h2 : (cliffTargetMetric n).dist u v = Cost.finite (n + 1) := by
    show cliffTargetDist n u v = Cost.finite (n + 1)
    dsimp only [cliffTargetDist, u, v]
    have hNe : (0 : Nat) ≠ n := by omega
    have h0Lt : (0 : Nat) < n := by omega
    have hNLt : ¬ (n < n) := Nat.lt_irrefl n
    have hNNe : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
    simp only [hNe, h0Lt, hNLt, hNNe, ↓reduceIte, Nat.sub_zero]
  rw [h2] at hEq
  have hLe := cliffSourceDist_finite_le n x y (n + 1) hEq
  omega

private theorem lawvere_detGraph_lower_bound {S A : Type} (g : DetGraph S A) (M : LawvereSpace S)
    (hEdge : ∀ s a s', g.next s a = some s' → Cost.le (M.dist s s') (Cost.finite (g.cost s a))) :
    ∀ (acts : List A) (s t : S),
      execActions g s acts = some t →
      Cost.le (M.dist s t) (Cost.finite (detExecCost g s acts))
  | [], s, t, hExec => by
    simp only [execActions] at hExec
    injection hExec with hEq
    subst hEq
    rw [M.zero_self s]
    exact Cost.zero_le _
  | a :: rest, s, t, hExec => by
    simp only [execActions] at hExec
    cases hNext : g.next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some s' =>
      rw [hNext] at hExec
      have hStep := hEdge s a s' hNext
      have hRest := lawvere_detGraph_lower_bound g M hEdge rest s' t hExec
      have hTri := M.triangle s s' t
      have hCost : detExecCost g s (a :: rest) = g.cost s a + detExecCost g s' rest := by
        simp only [detExecCost, hNext]
      rw [hCost]
      exact Cost.le_trans hTri (Cost.add_le_add hStep hRest)

private theorem execActions_append {S A : Type} (g : DetGraph S A) :
    ∀ (a1 a2 : List A) (s m t : S),
      execActions g s a1 = some m →
      execActions g m a2 = some t →
      execActions g s (a1 ++ a2) = some t ∧
      detExecCost g s (a1 ++ a2) = detExecCost g s a1 + detExecCost g m a2
  | [], a2, s, m, t, h1, h2 => by
    simp only [execActions] at h1
    injection h1 with hEq
    subst hEq
    exact ⟨h2, by simp only [List.nil_append, detExecCost, Nat.zero_add]⟩
  | a :: rest, a2, s, m, t, h1, h2 => by
    simp only [execActions] at h1
    cases hNext : g.next s a with
    | none =>
      rw [hNext] at h1
      cases h1
    | some s' =>
      rw [hNext] at h1
      have ⟨hExecRec, hCostRec⟩ := execActions_append g rest a2 s' m t h1 h2
      constructor
      · simp only [List.cons_append, execActions, hNext]
        exact hExecRec
      · simp only [List.cons_append, detExecCost, hNext, hCostRec, Nat.add_assoc]

private theorem cliffSource_edge_le (n : Nat) (s : Fin (n + 1)) (a : Fin (n + 3)) (s' : Fin (n + 1))
    (hNext : (cliffSourceGraph n).next s a = some s') :
    Cost.le ((cliffSourceMetric n).dist s s') (Cost.finite ((cliffSourceGraph n).cost s a)) := by
  unfold cliffSourceGraph at hNext
  dsimp only at hNext
  split at hNext
  · rename_i hCond
    injection hNext with hEq
    rw [← hEq]
    show Cost.le (cliffSourceDist n s ⟨s.val + 1, Nat.succ_lt_succ hCond.1⟩) (Cost.finite 1)
    dsimp only [cliffSourceDist]
    have hLe : s.val ≤ s.val + 1 := Nat.le_succ s.val
    simp only [hLe, ↓reduceIte, Cost.le]
    omega
  · cases hNext

private theorem cliffSource_detGraph_lower_bound (n : Nat) (s t : Fin (n + 1))
    (acts : List (Fin (n + 3))) (hExec : execActions (cliffSourceGraph n) s acts = some t) :
    Cost.le ((cliffSourceMetric n).dist s t) (Cost.finite (detExecCost (cliffSourceGraph n) s acts)) :=
  lawvere_detGraph_lower_bound (cliffSourceGraph n) (cliffSourceMetric n)
    (cliffSource_edge_le n) acts s t hExec

private theorem cliffSource_slice_exists (n : Nat) (t : Fin (n + 1)) :
    ∀ (d : Nat) (s : Fin (n + 1)), s.val + d = t.val →
      ∃ acts : List (Fin (n + 3)),
        execActions (cliffSourceGraph n) s acts = some t ∧
        detExecCost (cliffSourceGraph n) s acts = d
  | 0, s, hEq => by
    have hst : s = t := Fin.ext (by omega)
    subst hst
    exact ⟨[], rfl, rfl⟩
  | d + 1, s, hEq => by
    have ht := t.isLt
    have hsLt : s.val < n := by omega
    let a : Fin (n + 3) := ⟨s.val, by omega⟩
    let nxt : Fin (n + 1) := ⟨s.val + 1, Nat.succ_lt_succ hsLt⟩
    have hNext : (cliffSourceGraph n).next s a = some nxt := by
      unfold cliffSourceGraph
      dsimp only [a, nxt]
      have hCond : s.val < n ∧ s.val = s.val := ⟨hsLt, rfl⟩
      rw [dite_eq_left hCond]
    obtain ⟨rest, hExec, hCost⟩ := cliffSource_slice_exists n t d nxt (by dsimp only [nxt]; omega)
    refine ⟨a :: rest, ?_, ?_⟩
    · simp only [execActions, hNext]
      exact hExec
    · simp only [detExecCost, hNext, hCost]
      show 1 + d = d + 1
      omega

private theorem cliffSource_shortest_path_attained (n : Nat) (s t : Fin (n + 1)) (k : Nat)
    (hEq : (cliffSourceMetric n).dist s t = Cost.finite k) :
    ∃ acts : List (Fin (n + 3)),
      execActions (cliffSourceGraph n) s acts = some t ∧
      detExecCost (cliffSourceGraph n) s acts = k := by
  change cliffSourceDist n s t = Cost.finite k at hEq
  dsimp only [cliffSourceDist] at hEq
  split at hEq
  · rename_i hLe
    injection hEq with hk
    obtain ⟨acts, hExec, hCost⟩ := cliffSource_slice_exists n t (t.val - s.val) s (by omega)
    exact ⟨acts, hExec, by omega⟩
  · cases hEq

private theorem cliffTarget_edge_le (n : Nat) (hn : 2 ≤ n)
    (s : Fin (n + 2)) (a : Fin (n + 3)) (s' : Fin (n + 2))
    (hNext : (cliffTargetGraph n).next s a = some s') :
    Cost.le ((cliffTargetMetric n).dist s s') (Cost.finite ((cliffTargetGraph n).cost s a)) := by
  unfold cliffTargetGraph at hNext
  dsimp only at hNext
  split at hNext
  · rename_i hC1
    injection hNext with hEq
    rw [← hEq]
    show Cost.le (cliffTargetDist n s ⟨s.val + 1, by omega⟩) (Cost.finite 1)
    dsimp only [cliffTargetDist]
    have hNe : s.val ≠ s.val + 1 := Nat.ne_of_lt (Nat.lt_succ_self s.val)
    have hSLt : s.val < n := by omega
    have hS1Lt : s.val + 1 < n := hC1.1
    have hLe : s.val ≤ s.val + 1 := Nat.le_succ s.val
    simp only [hNe, hSLt, hS1Lt, hLe, ↓reduceIte, Cost.le]
    omega
  · split at hNext
    · rename_i _ hC2
      injection hNext with hEq
      rw [← hEq]
      show Cost.le (cliffTargetDist n s ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) (Cost.finite 1)
      dsimp only [cliffTargetDist]
      have hNe : s.val ≠ n + 1 := by omega
      have hSLt : s.val < n := by omega
      have hNotLt : ¬ (n + 1 < n) := by omega
      simp only [hNe, hSLt, hNotLt, ↓reduceIte, Cost.le]
      omega
    · split at hNext
      · rename_i _ _ hC3
        injection hNext with hEq
        rw [← hEq]
        show Cost.le (cliffTargetDist n s ⟨n, by omega⟩) (Cost.finite 1)
        dsimp only [cliffTargetDist]
        have hSDet : s.val = n + 1 := hC3.1
        rw [hSDet]
        have hNe : n + 1 ≠ n := by omega
        have hNotLt : ¬ (n + 1 < n) := by omega
        simp only [hNe, hNotLt, ↓reduceIte, Cost.le]
        exact Nat.le_refl 1
      · split at hNext
        · rename_i _ _ _ hC4
          injection hNext with hEq
          rw [← hEq]
          show Cost.le (cliffTargetDist n s ⟨n - 1, by omega⟩) (Cost.finite 1)
          dsimp only [cliffTargetDist]
          have hSDet : s.val = n + 1 := hC4.1
          rw [hSDet]
          have hNe : n + 1 ≠ n - 1 := by omega
          have hNotLt : ¬ (n + 1 < n) := by omega
          have hPen : n - 1 + 1 = n := by omega
          simp only [hNe, hNotLt, hPen, ↓reduceIte, Cost.le]
          exact Nat.le_refl 1
        · cases hNext

private theorem cliffTarget_detGraph_lower_bound (n : Nat) (hn : 2 ≤ n) (s t : Fin (n + 2))
    (acts : List (Fin (n + 3))) (hExec : execActions (cliffTargetGraph n) s acts = some t) :
    Cost.le ((cliffTargetMetric n).dist s t) (Cost.finite (detExecCost (cliffTargetGraph n) s acts)) :=
  lawvere_detGraph_lower_bound (cliffTargetGraph n) (cliffTargetMetric n)
    (cliffTarget_edge_le n hn) acts s t hExec

private theorem cliffTarget_slice_exists (n : Nat) (t : Fin (n + 2)) (ht : t.val < n) :
    ∀ (d : Nat) (s : Fin (n + 2)), s.val + d = t.val →
      ∃ acts : List (Fin (n + 3)),
        execActions (cliffTargetGraph n) s acts = some t ∧
        detExecCost (cliffTargetGraph n) s acts = d
  | 0, s, hEq => by
    have hst : s = t := Fin.ext (by omega)
    subst hst
    exact ⟨[], rfl, rfl⟩
  | d + 1, s, hEq => by
    have hS1Lt : s.val + 1 < n := by omega
    let a : Fin (n + 3) := ⟨s.val, by omega⟩
    let nxt : Fin (n + 2) := ⟨s.val + 1, by omega⟩
    have hNext : (cliffTargetGraph n).next s a = some nxt := by
      unfold cliffTargetGraph
      dsimp only [a, nxt]
      have hCond : s.val + 1 < n ∧ s.val = s.val := ⟨hS1Lt, rfl⟩
      rw [dite_eq_left hCond]
    obtain ⟨rest, hExec, hCost⟩ := cliffTarget_slice_exists n t ht d nxt (by dsimp only [nxt]; omega)
    refine ⟨a :: rest, ?_, ?_⟩
    · simp only [execActions, hNext]
      exact hExec
    · simp only [detExecCost, hNext, hCost]
      show 1 + d = d + 1
      omega

private theorem cliffTarget_shortest_path_attained (n : Nat) (hn : 2 ≤ n) (u v : Fin (n + 2)) (k : Nat)
    (hEq : (cliffTargetMetric n).dist u v = Cost.finite k) :
    ∃ acts : List (Fin (n + 3)),
      execActions (cliffTargetGraph n) u acts = some v ∧
      detExecCost (cliffTargetGraph n) u acts = k := by
  have hu := u.isLt
  have hv := v.isLt
  let pen : Fin (n + 2) := ⟨n - 1, by omega⟩
  let det : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  let goal : Fin (n + 2) := ⟨n, by omega⟩
  have hStepEnter : (cliffTargetGraph n).next pen ⟨n, by omega⟩ = some det := by
    unfold cliffTargetGraph
    dsimp only [pen, det]
    have h1 : ¬ (n - 1 + 1 < n ∧ n - 1 = n) := fun h => by have := h.2; omega
    have h2 : n - 1 + 1 = n ∧ n = n := ⟨by omega, rfl⟩
    rw [dite_eq_right h1, ite_eq_left h2]
  have hStepExit : (cliffTargetGraph n).next det ⟨n + 1, by omega⟩ = some goal := by
    unfold cliffTargetGraph
    dsimp only [det, goal]
    have h1 : ¬ (n + 1 + 1 < n ∧ n + 1 = n + 1) := fun h => by have := h.1; omega
    have h2 : ¬ (n + 1 + 1 = n ∧ n + 1 = n) := fun h => by have := h.1; omega
    have h3 : n + 1 = n + 1 ∧ n + 1 = n + 1 := ⟨rfl, rfl⟩
    rw [dite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hStepRoll : (cliffTargetGraph n).next det ⟨n + 2, by omega⟩ = some pen := by
    unfold cliffTargetGraph
    dsimp only [det, pen]
    have h1 : ¬ (n + 1 + 1 < n ∧ n + 1 = n + 2) := fun h => by have := h.1; omega
    have h2 : ¬ (n + 1 + 1 = n ∧ n + 2 = n) := fun h => by have := h.1; omega
    have h3 : ¬ (n + 1 = n + 1 ∧ n + 2 = n + 1) := fun h => by have := h.2; omega
    have h4 : n + 1 = n + 1 ∧ n + 2 = n + 2 ∧ 1 ≤ n := ⟨rfl, rfl, by omega⟩
    rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left h4]
  change cliffTargetDist n u v = Cost.finite k at hEq
  dsimp only [cliffTargetDist] at hEq
  split at hEq
  · rename_i huv
    injection hEq with hk
    have hFin : u = v := Fin.ext huv
    rw [hFin]
    exact ⟨[], rfl, by show 0 = k; omega⟩
  · split at hEq
    · rename_i _ huLt
      split at hEq
      · rename_i hvLt
        split at hEq
        · rename_i hLe
          injection hEq with hk
          obtain ⟨acts, hExec, hCost⟩ := cliffTarget_slice_exists n v hvLt (v.val - u.val) u (by omega)
          exact ⟨acts, hExec, by omega⟩
        · cases hEq
      · split at hEq
        · rename_i _ hvDet
          injection hEq with hk
          have hvEq : v = det := Fin.ext hvDet
          obtain ⟨pre, hPreExec, hPreCost⟩ :=
            cliffTarget_slice_exists n pen (by dsimp only [pen]; omega) (n - 1 - u.val) u
              (by dsimp only [pen]; omega)
          have hTailExec : execActions (cliffTargetGraph n) pen [⟨n, by omega⟩] = some det := by
            simp only [execActions, hStepEnter]
          have hTailCost : detExecCost (cliffTargetGraph n) pen [⟨n, by omega⟩] = 1 := by
            simp only [detExecCost, hStepEnter]
            rfl
          have ⟨hAllExec, hAllCost⟩ := execActions_append (cliffTargetGraph n) pre [⟨n, by omega⟩] u pen det hPreExec hTailExec
          rw [hvEq]
          exact ⟨pre ++ [⟨n, by omega⟩], hAllExec, by omega⟩
        · rename_i hvNotLt hvNotDet
          injection hEq with hk
          have hvEq : v = goal := Fin.ext (by dsimp only [goal]; omega)
          obtain ⟨pre, hPreExec, hPreCost⟩ :=
            cliffTarget_slice_exists n pen (by dsimp only [pen]; omega) (n - 1 - u.val) u
              (by dsimp only [pen]; omega)
          have hTailExec : execActions (cliffTargetGraph n) pen [⟨n, by omega⟩, ⟨n + 1, by omega⟩] = some goal := by
            simp only [execActions, hStepEnter, hStepExit]
          have hTailCost : detExecCost (cliffTargetGraph n) pen [⟨n, by omega⟩, ⟨n + 1, by omega⟩] = 2 := by
            simp only [detExecCost, hStepEnter, hStepExit]
            rfl
          have ⟨hAllExec, hAllCost⟩ :=
            execActions_append (cliffTargetGraph n) pre [⟨n, by omega⟩, ⟨n + 1, by omega⟩] u pen goal hPreExec hTailExec
          rw [hvEq]
          exact ⟨pre ++ [⟨n, by omega⟩, ⟨n + 1, by omega⟩], hAllExec, by omega⟩
    · split at hEq
      · rename_i _ _ huDet
        have huEq : u = det := Fin.ext huDet
        split at hEq
        · rename_i hvPen
          injection hEq with hk
          have hvEq : v = pen := Fin.ext (by dsimp only [pen]; omega)
          rw [huEq, hvEq]
          refine ⟨[⟨n + 2, by omega⟩], ?_, ?_⟩
          · simp only [execActions, hStepRoll]
          · simp only [detExecCost, hStepRoll]
            show 1 + 0 = k
            omega
        · split at hEq
          · rename_i _ hvGoal
            injection hEq with hk
            have hvEq : v = goal := Fin.ext (by dsimp only [goal]; omega)
            rw [huEq, hvEq]
            refine ⟨[⟨n + 1, by omega⟩], ?_, ?_⟩
            · simp only [execActions, hStepExit]
            · simp only [detExecCost, hStepExit]
              show 1 + 0 = k
              omega
          · cases hEq
      · cases hEq

private theorem cliffSourcePlan_exec_from (n : Nat) :
    ∀ (rem : Nat) (hLe : rem ≤ n),
      execActions (cliffSource n).graph ⟨n - rem, by omega⟩ (cliffPlanFrom n rem hLe) =
        some ⟨n, Nat.lt_succ_self n⟩
  | 0, _ => by
    simp only [cliffPlanFrom, execActions]
    apply congrArg some
    apply Fin.ext
    simp
  | r + 1, hLe => by
    simp only [cliffPlanFrom, execActions]
    have hStep : (cliffSource n).graph.next ⟨n - (r + 1), by omega⟩ ⟨n - (r + 1), by omega⟩ =
        some ⟨n - r, by omega⟩ := by
      unfold cliffSource cliffSourceGraph
      dsimp only
      have hCond : n - (r + 1) < n ∧ n - (r + 1) = n - (r + 1) := ⟨by omega, rfl⟩
      simp only [hCond]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
    rw [hStep]
    exact cliffSourcePlan_exec_from n r (by omega)

private theorem cliffSourcePlan_valid (n : Nat) :
    isValidPlan (cliffSource n) (cliffSourcePlan n) = true := by
  unfold isValidPlan cliffSourcePlan
  have hExec := cliffSourcePlan_exec_from n n (Nat.le_refl n)
  have hCur : (⟨n - n, by omega⟩ : Fin (n + 1)) = (cliffSource n).current := by
    apply Fin.ext
    simp [cliffSource]
  rw [hCur] at hExec
  rw [hExec]
  show decide (n = n) = true
  simp

/-- Every action used in any executable `cliffSource n` plan has index `< n`. -/
private theorem cliffSource_exec_actions_lt (n : Nat) :
    ∀ (acts : List (Fin (n + 3))) (s t : Fin (n + 1)),
      execActions (cliffSource n).graph s acts = some t →
      ∀ a : Fin (n + 3), a ∈ acts → a.val < n
  | [], _, _, _, _, hMem => by cases hMem
  | a :: rest, s, t, hExec, b, hMem => by
    simp only [execActions] at hExec
    cases hNext : (cliffSource n).graph.next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some s' =>
      rw [hNext] at hExec
      have haLt : a.val < n := by
        unfold cliffSource cliffSourceGraph at hNext
        dsimp only at hNext
        split at hNext
        · rename_i hCond; omega
        · cases hNext
      cases hMem with
      | head => exact haLt
      | tail _ hIn => exact cliffSource_exec_actions_lt n rest s' t hExec b hIn

/-- In `cliffTarget n`, any sequence of actions with indices `< n` starting below `n` stays
    strictly below `n` (never reaching goal state `n`). -/
private theorem cliffTarget_exec_lt_n_stays_below (n : Nat) :
    ∀ (acts : List (Fin (n + 3))) (s t : Fin (n + 2)),
      s.val < n →
      (∀ a : Fin (n + 3), a ∈ acts → a.val < n) →
      execActions (cliffTarget n).graph s acts = some t →
      t.val < n
  | [], s, t, hsLt, _, hExec => by
    simp only [execActions] at hExec
    injection hExec with hEq
    rw [← hEq]
    exact hsLt
  | a :: rest, s, t, hsLt, hAllLt, hExec => by
    simp only [execActions] at hExec
    cases hNext : (cliffTarget n).graph.next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some s' =>
      rw [hNext] at hExec
      have haLt : a.val < n := hAllLt a (List.Mem.head rest)
      have hs'Lt : s'.val < n := by
        unfold cliffTarget cliffTargetGraph at hNext
        dsimp only at hNext
        split at hNext
        · rename_i hCond
          injection hNext with hEq
          rw [← hEq]
          dsimp only
          have hStepLt := hCond.1
          omega
        · split at hNext
          · rename_i hC2
            have hA := hC2.2
            exact False.elim (Nat.ne_of_lt haLt hA)
          · split at hNext
            · rename_i hC3
              have hA := hC3.2
              rw [hA] at haLt
              exact False.elim (Nat.not_lt_of_ge (Nat.le_succ n) haLt)
            · split at hNext
              · rename_i hC4
                have hA := hC4.2.1
                rw [hA] at haLt
                exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right n 2) haLt)
              · cases hNext
      exact cliffTarget_exec_lt_n_stays_below n rest s' t hs'Lt
        (fun b hb => hAllLt b (List.Mem.tail a hb)) hExec

/-- **Sharp Unit-Distortion Naive Replay Collapse**: EVERY valid solution plan of `cliffSource n`
    fails completely (`isValidPlan (cliffTarget n) acts = false`) under naive open-loop replay! -/
private theorem cliff_naive_replay_shatters (n : Nat) (hn : 2 ≤ n)
    (acts : List (Fin (n + 3)))
    (hSrcValid : isValidPlan (cliffSource n) acts = true) :
    isValidPlan (cliffTarget n) acts = false := by
  unfold isValidPlan at hSrcValid
  cases hSrcExec : execActions (cliffSource n).graph (cliffSource n).current acts with
  | none =>
    rw [hSrcExec] at hSrcValid
    cases hSrcValid
  | some sEnd =>
    have hAllLt : ∀ a : Fin (n + 3), a ∈ acts → a.val < n :=
      cliffSource_exec_actions_lt n acts (cliffSource n).current sEnd hSrcExec
    unfold isValidPlan
    cases hTgtExec : execActions (cliffTarget n).graph (cliffTarget n).current acts with
    | none => rfl
    | some tEnd =>
      have htLt : tEnd.val < n :=
        cliffTarget_exec_lt_n_stays_below n acts (cliffTarget n).current tEnd
          (by show 0 < n; omega) hAllLt hTgtExec
      show decide (tEnd.val = n) = false
      exact decide_eq_false (by omega)

/-- Bounded-radius repair specification (`maxRepairLen = 2`, `maxRepairCost = 2`, `costSlack = 0`)
    bridging the severed final transition `(n - 1) → n` via `[action n, action (n + 1)]`. -/
def cliffRepairSpec (n : Nat) :
    PartialMorphismSpec (cliffSource n) (cliffTarget n) where
  mapState s := ⟨s.val, by omega⟩
  mapCurrent := rfl
  mapGoal s hGoal := hGoal
  mapAction a := some a
  repairBridge s1 _ _ :=
    if s1.val + 1 = n then
      some [⟨n, by omega⟩, ⟨n + 1, by omega⟩]
    else
      none
  costSlack := 0
  maxRepairLen := 2
  maxRepairCost := 2

private theorem cliff_repair_transfer_from (n : Nat) (hn : 2 ≤ n) :
    ∀ (rem : Nat) (hPos : 1 ≤ rem) (hLe : rem ≤ n),
      ∃ plan2 : List (Fin (n + 3)),
        transferWithRepair (cliffRepairSpec n) ⟨n - rem, by omega⟩ (cliffPlanFrom n rem hLe) =
          some (plan2, 1) ∧
        execActions (cliffTarget n).graph ⟨n - rem, by omega⟩ plan2 =
          some ⟨n, by omega⟩ ∧
        plan2.length = rem + 1 ∧
        detExecCost (cliffTarget n).graph ⟨n - rem, by omega⟩ plan2 = rem + 1
  | 0, hPos, _ => False.elim (Nat.not_succ_le_zero 0 hPos)
  | 1, _, hLe => by
    let pen1 : Fin (n + 1) := ⟨n - 1, by omega⟩
    let pen2 : Fin (n + 2) := ⟨n - 1, by omega⟩
    let actPen : Fin (n + 3) := ⟨n - 1, by omega⟩
    let patch : List (Fin (n + 3)) := [⟨n, by omega⟩, ⟨n + 1, by omega⟩]
    have hNext1 : (cliffSource n).graph.next pen1 actPen = some ⟨n, Nat.lt_succ_self n⟩ := by
      unfold cliffSource cliffSourceGraph
      dsimp only [pen1, actPen]
      have hCond : n - 1 < n ∧ n - 1 = n - 1 := ⟨by omega, rfl⟩
      rw [dite_eq_left hCond]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
    have hNext2None : (cliffTarget n).graph.next pen2 actPen = none := by
      unfold cliffTarget cliffTargetGraph
      dsimp only [pen2, actPen]
      have h1 : ¬ (n - 1 + 1 < n ∧ n - 1 = n - 1) := fun h => by have := h.1; omega
      have h2 : ¬ (n - 1 + 1 = n ∧ n - 1 = n) := fun h => by have := h.2; omega
      have h3 : ¬ (n - 1 = n + 1 ∧ n - 1 = n + 1) := fun h => by have := h.1; omega
      have h4 : ¬ (n - 1 = n + 1 ∧ n - 1 = n + 2 ∧ 1 ≤ n) := fun h => by have := h.1; omega
      rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_right h4]
    have hPatchStep1 : (cliffTarget n).graph.next pen2 ⟨n, by omega⟩ =
        some ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
      unfold cliffTarget cliffTargetGraph
      dsimp only [pen2]
      have h1 : ¬ (n - 1 + 1 < n ∧ n - 1 = n) := fun h => by have := h.2; omega
      have h2 : n - 1 + 1 = n ∧ n = n := ⟨by omega, rfl⟩
      rw [dite_eq_right h1, ite_eq_left h2]
    have hPatchStep2 : (cliffTarget n).graph.next ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ⟨n + 1, by omega⟩ =
        some ⟨n, by omega⟩ := by
      unfold cliffTarget cliffTargetGraph
      dsimp only
      have h1 : ¬ (n + 1 + 1 < n ∧ n + 1 = n + 1) := fun h => by have := h.1; omega
      have h2 : ¬ (n + 1 + 1 = n ∧ n + 1 = n) := fun h => by have := h.1; omega
      have h3 : n + 1 = n + 1 ∧ n + 1 = n + 1 := ⟨rfl, rfl⟩
      rw [dite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    have hPatchExec : execActions (cliffTarget n).graph pen2 patch = some ⟨n, by omega⟩ := by
      simp only [patch, execActions, hPatchStep1, hPatchStep2]
    have hPatchCost : detExecCost (cliffTarget n).graph pen2 patch = 2 := by
      dsimp only [patch]
      unfold detExecCost
      rw [hPatchStep1]
      dsimp only
      unfold detExecCost
      rw [hPatchStep2]
      rfl
    have hTry : tryRepairStep (cliffRepairSpec n) pen1 actPen ⟨n, Nat.lt_succ_self n⟩ = some patch := by
      unfold tryRepairStep
      have hBr : (cliffRepairSpec n).repairBridge pen1 actPen ⟨n, Nat.lt_succ_self n⟩ = some patch := by
        unfold cliffRepairSpec
        dsimp only [pen1, patch]
        have hEq : n - 1 + 1 = n := by omega
        simp only [hEq, ↓reduceIte]
      have hMapPen : (cliffRepairSpec n).mapState pen1 = pen2 := rfl
      have hMapGoal : (cliffRepairSpec n).mapState ⟨n, Nat.lt_succ_self n⟩ = ⟨n, by omega⟩ := rfl
      have hMaxLen : (cliffRepairSpec n).maxRepairLen = 2 := rfl
      have hMaxCost : (cliffRepairSpec n).maxRepairCost = 2 := rfl
      simp only [hBr, hMapPen, hMapGoal, hMaxLen, hMaxCost, hPatchExec, hPatchCost]
      simp [patch]
    have hStep : transferStep (cliffRepairSpec n) pen1 actPen ⟨n, Nat.lt_succ_self n⟩ =
        some (patch, 1) := by
      unfold transferStep
      have hMapAct : (cliffRepairSpec n).mapAction actPen = some actPen := rfl
      have hMapPen : (cliffRepairSpec n).mapState pen1 = pen2 := rfl
      rw [hMapAct]
      dsimp only
      rw [hMapPen, hNext2None]
      dsimp only
      rw [hTry]
    refine ⟨patch, ?_, hPatchExec, rfl, hPatchCost⟩
    unfold cliffPlanFrom
    unfold transferWithRepair
    have hPenEq : (⟨n - 1, by omega⟩ : Fin (n + 1)) = pen1 := rfl
    have hActEq : (⟨n - 1, by omega⟩ : Fin (n + 3)) = actPen := rfl
    rw [hPenEq, hActEq, hNext1]
    dsimp only
    rw [hStep]
    rfl
  | r + 2, _, hLe => by
    let idx := n - (r + 2)
    let cur1 : Fin (n + 1) := ⟨idx, by omega⟩
    let cur2 : Fin (n + 2) := ⟨idx, by omega⟩
    let act : Fin (n + 3) := ⟨idx, by omega⟩
    let nxt1 : Fin (n + 1) := ⟨n - (r + 1), by omega⟩
    let nxt2 : Fin (n + 2) := ⟨n - (r + 1), by omega⟩
    have hNext1 : (cliffSource n).graph.next cur1 act = some nxt1 := by
      unfold cliffSource cliffSourceGraph
      dsimp only [cur1, act, nxt1, idx]
      have hCond : n - (r + 2) < n ∧ n - (r + 2) = n - (r + 2) := ⟨by omega, rfl⟩
      rw [dite_eq_left hCond]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
    have hNext2 : (cliffTarget n).graph.next cur2 act = some nxt2 := by
      unfold cliffTarget cliffTargetGraph
      dsimp only [cur2, act, nxt2, idx]
      have hCond : n - (r + 2) + 1 < n ∧ n - (r + 2) = n - (r + 2) := ⟨by omega, rfl⟩
      rw [dite_eq_left hCond]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
    have hStep : transferStep (cliffRepairSpec n) cur1 act nxt1 = some ([act], 0) := by
      unfold transferStep
      have hMapAct : (cliffRepairSpec n).mapAction act = some act := rfl
      have hMapCur : (cliffRepairSpec n).mapState cur1 = cur2 := rfl
      have hMapNxt : (cliffRepairSpec n).mapState nxt1 = nxt2 := rfl
      have hSlack : (cliffRepairSpec n).costSlack = 0 := rfl
      rw [hMapAct]
      dsimp only
      simp only [hMapCur, hMapNxt, hSlack, hNext2]
      simp [cliffTarget, cliffTargetGraph, cliffSource, cliffSourceGraph]
    obtain ⟨tailPlan, hTailTrans, hTailExec, hTailLen, hTailCost⟩ :=
      cliff_repair_transfer_from n hn (r + 1) (by omega) (by omega)
    refine ⟨act :: tailPlan, ?_, ?_, ?_, ?_⟩
    · unfold cliffPlanFrom
      unfold transferWithRepair
      have hCur1Eq : (⟨n - (r + 2), by omega⟩ : Fin (n + 1)) = cur1 := rfl
      have hActEq : (⟨n - (r + 1 + 1), by omega⟩ : Fin (n + 3)) = act := rfl
      rw [hCur1Eq, hActEq, hNext1]
      dsimp only
      rw [hStep]
      dsimp only
      rw [hTailTrans]
      rfl
    · simp only [execActions]
      have hCur2Eq : (⟨n - (r + 2), by omega⟩ : Fin (n + 2)) = cur2 := rfl
      rw [hCur2Eq, hNext2]
      exact hTailExec
    · simp only [List.length_cons, hTailLen]
    · simp only [detExecCost]
      have hCur2Eq : (⟨n - (r + 2), by omega⟩ : Fin (n + 2)) = cur2 := rfl
      rw [hCur2Eq, hNext2]
      dsimp only
      rw [hTailCost]
      show 1 + (r + 1 + 1) = r + 2 + 1
      omega

/-!
## 5. Pillar 4: Severed-Reachability Concrete Infinite-Distortion Witness
-/

/-- Severed target quasimetric on `Fin (n + 1)`: stages `0 .. n - 1` advance sequentially, while
    goal state `n` is completely disconnected from all earlier states (`dist i n = inf` for `i < n`). -/
def severedTargetDist (n : Nat) (x y : Fin (n + 1)) : Cost :=
  if x.val = y.val then Cost.finite 0
  else if x.val < n then
    if y.val < n then
      if x.val ≤ y.val then Cost.finite (y.val - x.val) else Cost.inf
    else Cost.inf
  else Cost.inf

/-- `LawvereSpace` for the severed target world `severedTargetMetric n`. -/
def severedTargetMetric (n : Nat) : LawvereSpace (Fin (n + 1)) where
  dist := severedTargetDist n
  zero_self x := by
    dsimp only [severedTargetDist]
    simp
  triangle x y z := by
    dsimp only [severedTargetDist]
    match Nat.decEq x.val z.val with
    | isTrue hxz =>
      simp only [hxz, ↓reduceIte]
      exact Cost.zero_le _
    | isFalse hxz =>
      match Nat.decEq x.val y.val with
      | isTrue hxy =>
        have hXY : y = x := Fin.ext hxy.symm
        subst hXY
        simp only [↓reduceIte, Cost.add_zero_left]
        exact Cost.le_refl _
      | isFalse hxy =>
        match Nat.decEq y.val z.val with
        | isTrue hyz =>
          have hYZ : z = y := Fin.ext hyz.symm
          subst hYZ
          simp only [↓reduceIte, Cost.add_zero_right]
          exact Cost.le_refl _
        | isFalse hyz =>
          simp only [hxz, hxy, hyz, ↓reduceIte]
          split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [Cost.add, Cost.le] <;> first | trivial | omega

/-!
## 6. Headline Theorem: Directed Gromov-Hausdorff Transfer Bounds & Unit-Distortion Cliff
-/

/-- **Theorem (`directed_gromov_hausdorff_transfer_bounds_and_cliff`)**:
    1. *Exact Integer Directed Correspondence & Distortion Laws*:
       - Zero-distortion correspondence (`ghDistortionBound M1 M2 R 0`) implies exact distance
         preservation `M1.dist x x' = M2.dist y y'` on all related pairs.
       - Correspondence composition adds distortion bounds (`eps1 + eps2`).
       - Admissible shifted heuristic transport: across any `eps`-distortion correspondence,
         `M1.dist x g1 ∸ eps ≤ M2.dist y g2 ≤ M1.dist x g1 + eps`, and deflating any admissible
         source potential `h1 x ≤ M1.dist x g1` by `eps` preserves admissibility on `M2`.
    2. *Constructive Graceful Degradation & Positive Transfer Gain Under Bounded `δ = 1`*:
       For every `n ≥ 2`, `(sourceGrid n, driftedGrid n)` satisfies exact `ghDistortionBound ... 1`,
       universal space-level non-zero distortion across ALL correspondences (`∀ R, ¬ ghDistortionBound ... R 0`),
       breaks exact isometry (`¬ IsDirectedLawvereIsometry (sourceGrid n) (driftedGrid n)`),
       matches the exact shortest-path costs of `(gridSystem n, sourceGridWeight n)` and
       `(gridSystem n, driftedGridWeight n)` (lower bound over all paths + attainment witness for
       every finite pair, plus global optimality `2 * n + 1 ≤ p.cost (driftedGridWeight n)`), obeys
       exact `±1` distance bounds across all pairs, and yields strict positive A* transfer gain
       via the exact deflated heuristic `d1(x, goal) ∸ 1`:
       - Under tight budget `fuel = n + 1`, guided A* solves `driftedGrid n` optimally at cost
         `2 * n + 1` in `n` expansions while cold unguided search fails (`.outOfFuel (n + 1)`).
       - Under ample budget `fuel = 2 * n + 1`, guided A* solves in `n` expansions versus `2 * n`
         for cold search (`transferGain = 2 * n - n = n > 0`).
    3. *Sharp Unit-Distortion Cliff Counterexample (Open Problem 9 Boundary)*:
       For every `n ≥ 2`, `(cliffSourceMetric n, cliffTargetMetric n)` matches the exact
       shortest-path action-sequence costs of `(cliffSourceGraph n, cliffTargetGraph n)` (lower
       bound over all sequences + attainment witness for every finite pair), has exact directed
       quasimetric distortion `δ = 1` (`ghDistortionBound ... 1` and universal
       `∀ R, ¬ ghDistortionBound ... R 0`), yet EVERY valid source plan shatters under naive
       open-loop replay (`isValidPlan (cliffTarget n) acts = false`), whereas bounded-radius
       repaired transfer (`transferWithRepair (cliffRepairSpec n)` with `maxRepairLen = 2`)
       restores `100%` validity with `defectCount = 1`, `plan2.length = n + 1`, and
       `detExecCost = n + 1`.
    4. *Infinite-Distortion Unreachability Separation*:
       Whenever related pairs have `M1.dist x x' = Cost.finite k` and `M2.dist y y' = Cost.inf`,
       NO finite distortion bound `eps : Nat` satisfies `ghDistortionBound M1 M2 R eps`,
       instantiated concretely on `(cliffSourceMetric n, severedTargetMetric n)` for every `n ≥ 2`. -/
theorem directed_gromov_hausdorff_transfer_bounds_and_cliff :
    (∀ {S1 S2 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
      (R : DirectedCorrespondence S1 S2),
      (ghDistortionBound M1 M2 R 0 →
        ∀ (x x' : S1) (y y' : S2), R.rel x y → R.rel x' y' → M1.dist x x' = M2.dist y y') ∧
      (∀ (eps : Nat), ghDistortionBound M1 M2 R eps →
        ∀ (x g1 : S1) (y g2 : S2), R.rel x y → R.rel g1 g2 →
          Cost.le (Cost.monus (M1.dist x g1) (Cost.finite eps)) (M2.dist y g2) ∧
          Cost.le (M2.dist y g2) (Cost.add (M1.dist x g1) (Cost.finite eps)) ∧
          (∀ h1 : S1 → Cost, Cost.le (h1 x) (M1.dist x g1) →
            Cost.le (Cost.monus (h1 x) (Cost.finite eps)) (M2.dist y g2)))) ∧
    (∀ {S1 S2 S3 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2) (M3 : LawvereSpace S3)
      (R12 : DirectedCorrespondence S1 S2) (R23 : DirectedCorrespondence S2 S3)
      (eps1 eps2 : Nat),
      ghDistortionBound M1 M2 R12 eps1 →
      ghDistortionBound M2 M3 R23 eps2 →
      ghDistortionBound M1 M3 (composeCorrespondence R12 R23) (eps1 + eps2)) ∧
    (∀ (n : Nat), 2 ≤ n →
      let start : GridState n := .spine ⟨0, Nat.zero_lt_succ n⟩
      let goal : GridState n := .spine ⟨n, Nat.lt_succ_self n⟩
      ghDistortionBound (sourceGrid n) (driftedGrid n) (idCorrespondence (GridState n)) 1 ∧
      (∀ R : DirectedCorrespondence (GridState n) (GridState n),
        ¬ ghDistortionBound (sourceGrid n) (driftedGrid n) R 0) ∧
      ¬ IsDirectedLawvereIsometry (sourceGrid n) (driftedGrid n) ∧
      (∀ (u v : GridState n) (p : AdmissiblePath (gridSystem n) u v),
        Cost.le ((sourceGrid n).dist u v) (Cost.finite (p.cost (sourceGridWeight n)))) ∧
      (∀ (u v : GridState n) (k : Nat),
        (sourceGrid n).dist u v = Cost.finite k →
        Nonempty { p : AdmissiblePath (gridSystem n) u v // p.cost (sourceGridWeight n) = k }) ∧
      (∀ (u v : GridState n) (p : AdmissiblePath (gridSystem n) u v),
        Cost.le ((driftedGrid n).dist u v) (Cost.finite (p.cost (driftedGridWeight n)))) ∧
      (∀ (u v : GridState n) (k : Nat),
        (driftedGrid n).dist u v = Cost.finite k →
        Nonempty { p : AdmissiblePath (gridSystem n) u v // p.cost (driftedGridWeight n) = k }) ∧
      (∀ p : AdmissiblePath (gridSystem n) start goal, 2 * n + 1 ≤ p.cost (driftedGridWeight n)) ∧
      (∀ x y : GridState n,
        Cost.le (Cost.monus ((sourceGrid n).dist x y) (Cost.finite 1)) ((driftedGrid n).dist x y) ∧
        Cost.le ((driftedGrid n).dist x y) (Cost.add ((sourceGrid n).dist x y) (Cost.finite 1))) ∧
      (∀ x : GridState n,
        Cost.finite (deflatedGridHeuristic n x) =
          Cost.monus ((sourceGrid n).dist x goal) (Cost.finite 1)) ∧
      astarRun (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (n + 1) = .found goal (2 * n + 1) n ∧
      astarRun (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (n + 1) = .outOfFuel (n + 1) ∧
      astarRun (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (2 * n + 1) = .found goal (2 * n + 1) n ∧
      astarRun (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (2 * n + 1) = .found goal (2 * n + 1) (2 * n) ∧
      n < 2 * n) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ghDistortionBound (cliffSourceMetric n) (cliffTargetMetric n) (cliffCorrespondence n hn) 1 ∧
      (∀ R : DirectedCorrespondence (Fin (n + 1)) (Fin (n + 2)),
        ¬ ghDistortionBound (cliffSourceMetric n) (cliffTargetMetric n) R 0) ∧
      (∀ (s t : Fin (n + 1)) (acts : List (Fin (n + 3))),
        execActions (cliffSourceGraph n) s acts = some t →
        Cost.le ((cliffSourceMetric n).dist s t) (Cost.finite (detExecCost (cliffSourceGraph n) s acts))) ∧
      (∀ (s t : Fin (n + 1)) (k : Nat),
        (cliffSourceMetric n).dist s t = Cost.finite k →
        ∃ acts : List (Fin (n + 3)),
          execActions (cliffSourceGraph n) s acts = some t ∧
          detExecCost (cliffSourceGraph n) s acts = k) ∧
      (∀ (s t : Fin (n + 2)) (acts : List (Fin (n + 3))),
        execActions (cliffTargetGraph n) s acts = some t →
        Cost.le ((cliffTargetMetric n).dist s t) (Cost.finite (detExecCost (cliffTargetGraph n) s acts))) ∧
      (∀ (s t : Fin (n + 2)) (k : Nat),
        (cliffTargetMetric n).dist s t = Cost.finite k →
        ∃ acts : List (Fin (n + 3)),
          execActions (cliffTargetGraph n) s acts = some t ∧
          detExecCost (cliffTargetGraph n) s acts = k) ∧
      isValidPlan (cliffSource n) (cliffSourcePlan n) = true ∧
      (∀ acts : List (Fin (n + 3)),
        isValidPlan (cliffSource n) acts = true →
        isValidPlan (cliffTarget n) acts = false) ∧
      (∃ plan2 : List (Fin (n + 3)),
        transferWithRepair (cliffRepairSpec n) (cliffSource n).current (cliffSourcePlan n) =
          some (plan2, 1) ∧
        isValidPlan (cliffTarget n) plan2 = true ∧
        plan2.length = n + 1 ∧
        detExecCost (cliffTarget n).graph (cliffTarget n).current plan2 = n + 1)) ∧
    ((∀ {S1 S2 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
      (R : DirectedCorrespondence S1 S2) (x x' : S1) (y y' : S2) (k : Nat),
      R.rel x y → R.rel x' y' →
      M1.dist x x' = Cost.finite k → M2.dist y y' = Cost.inf →
      ∀ eps : Nat, ¬ ghDistortionBound M1 M2 R eps) ∧
     (∀ (n : Nat), 2 ≤ n →
      ∀ (R : DirectedCorrespondence (Fin (n + 1)) (Fin (n + 1))),
        R.rel ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ →
        R.rel ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ →
        ∀ eps : Nat, ¬ ghDistortionBound (cliffSourceMetric n) (severedTargetMetric n) R eps)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S1 S2 M1 M2 R
    exact ⟨ghDistortion_zero_isometry M1 M2 R,
      fun eps hDist x g1 y g2 hxy hg => ghDistortion_heuristic_transport M1 M2 R eps hDist x g1 y g2 hxy hg⟩
  · intro S1 S2 S3 M1 M2 M3 R12 R23 eps1 eps2 h12 h23
    exact ghDistortion_compose M1 M2 M3 R12 R23 eps1 eps2 h12 h23
  · intro n hn
    dsimp only
    have hDist1 := grid_gh_distortion_one n
    have hTightGuided :
        astarRun (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
          (gridNeighbors n) (.spine ⟨0, Nat.zero_lt_succ n⟩) (n + 1) =
        .found (.spine ⟨n, Nat.lt_succ_self n⟩) (2 * n + 1) n := by
      unfold astarRun
      have h := guidedGrid_run_from n n 0 0 (Nat.zero_add n)
        (astarInit (.spine ⟨0, Nat.zero_lt_succ n⟩)) (guidedGrid_init_inv n hn)
      simpa only [Nat.add_zero] using h
    have hTightCold :
        astarRun (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
          (gridNeighbors n) (.spine ⟨0, Nat.zero_lt_succ n⟩) (n + 1) =
        .outOfFuel (n + 1) := by
      unfold astarRun
      have h := coldGrid_run_outOfFuel n (n + 1) 0 (Nat.zero_le n) (by omega)
        (astarInit (.spine ⟨0, Nat.zero_lt_succ n⟩)) (coldGrid_init_inv n hn)
      simpa only [Nat.mul_zero, Nat.zero_add] using h
    have hAmpleGuided :
        astarRun (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
          (gridNeighbors n) (.spine ⟨0, Nat.zero_lt_succ n⟩) (2 * n + 1) =
        .found (.spine ⟨n, Nat.lt_succ_self n⟩) (2 * n + 1) n := by
      unfold astarRun
      have h := guidedGrid_run_from n n 0 n (Nat.zero_add n)
        (astarInit (.spine ⟨0, Nat.zero_lt_succ n⟩)) (guidedGrid_init_inv n hn)
      have hFuel : n + 1 + n = 2 * n + 1 := by omega
      rw [hFuel] at h
      exact h
    have hAmpleCold :
        astarRun (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
          (gridNeighbors n) (.spine ⟨0, Nat.zero_lt_succ n⟩) (2 * n + 1) =
        .found (.spine ⟨n, Nat.lt_succ_self n⟩) (2 * n + 1) (2 * n) := by
      unfold astarRun
      have h := coldGrid_run_found n n 0 (Nat.zero_add n)
        (astarInit (.spine ⟨0, Nat.zero_lt_succ n⟩)) (coldGrid_init_inv n hn)
      simpa only [Nat.mul_zero] using h
    refine ⟨hDist1, grid_gh_distortion_not_zero_any n hn, grid_not_isometry n hn,
      sourceGrid_path_lower_bound n, sourceGrid_shortest_path_attained n,
      driftedGrid_path_lower_bound n, driftedGrid_shortest_path_attained n,
      driftedGrid_start_goal_optimal n hn, ?_, deflatedGridHeuristic_eq_monus n,
      hTightGuided, hTightCold, hAmpleGuided, hAmpleCold, by omega⟩
    intro x y
    have hTr := ghDistortion_heuristic_transport (sourceGrid n) (driftedGrid n)
      (idCorrespondence (GridState n)) 1 hDist1 x y x y rfl rfl
    exact ⟨hTr.1, hTr.2.1⟩
  · intro n hn
    refine ⟨cliff_gh_distortion_one n hn, cliff_gh_distortion_not_zero_any n hn,
      cliffSource_detGraph_lower_bound n, cliffSource_shortest_path_attained n,
      cliffTarget_detGraph_lower_bound n hn, cliffTarget_shortest_path_attained n hn,
      cliffSourcePlan_valid n, cliff_naive_replay_shatters n hn, ?_⟩
    obtain ⟨plan2, hTrans, hExec, hLen, hCost⟩ :=
      cliff_repair_transfer_from n hn n (by omega) (Nat.le_refl n)
    have hCur1 : (⟨n - n, by omega⟩ : Fin (n + 1)) = (cliffSource n).current := by
      apply Fin.ext
      simp [cliffSource]
    have hCur2 : (⟨n - n, by omega⟩ : Fin (n + 2)) = (cliffTarget n).current := by
      apply Fin.ext
      simp [cliffTarget]
    rw [hCur1] at hTrans
    rw [hCur2] at hExec hCost
    have hValid2 : isValidPlan (cliffTarget n) plan2 = true := by
      unfold isValidPlan
      rw [hExec]
      show decide (n = n) = true
      simp
    exact ⟨plan2, hTrans, hValid2, hLen, hCost⟩
  · refine ⟨fun M1 M2 R x x' y y' k hxy hx'y' hFin hInf =>
        ghDistortion_infinite_separation M1 M2 R x x' y y' k hxy hx'y' hFin hInf, ?_⟩
    intro n hn R h0 hN eps
    have hFin : (cliffSourceMetric n).dist ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ = Cost.finite n := by
      show cliffSourceDist n ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ = Cost.finite n
      unfold cliffSourceDist
      simp
    have hInf : (severedTargetMetric n).dist ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ = Cost.inf := by
      show severedTargetDist n ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ = Cost.inf
      unfold severedTargetDist
      have hNe : (0 : Nat) ≠ n := by omega
      simp [hNe]
    exact ghDistortion_infinite_separation (cliffSourceMetric n) (severedTargetMetric n) R
      ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩
      n h0 hN hFin hInf eps

end Link
