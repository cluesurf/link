import Link.ParametricConceptWorld

/-!
# Link.AutonomousIsomorphismDiscovery: Sound & Complete Autonomous Concept-World Isomorphism Discovery

This module formalizes autonomous, zero-hint discovery of structural isomorphisms between
finite discrete deterministic concept worlds `W1 W2 : DetProblem (Fin n) (Fin m)`, cast
explicitly in Link Theory's scale-invariant `Problem -> Solution` framework.

At the meta-level, discovering a cross-world isomorphism IS solving a standard
`DetProblem (IsoSearchState n m) (IsoSearchMove n m)` (`isoDiscoveryProblem W1 W2`):
- current state = empty state-action correspondence `⟨[], []⟩`;
- moves = invariant-pruned atomic extensions (`assignState` / `assignAction`) that enforce
  injectivity, initial-state anchoring, goal compatibility, transition equivariance, and
  step-cost equality;
- desired state = a complete correspondence passing `checkFiniteIso`, from which
  `isoOfSearchSolution` constructively extracts a verified `ConceptWorldIso W1 W2` that
  transports object-level `Solution W1.toProblem` directly into `Solution W2.toProblem`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Defines `checkFiniteIso`, an exhaustive computable Boolean verifier over `List.finRange n`
  and `List.finRange m` checking left and right state inverses, left and right action inverses,
  initial-state preservation, goal-predicate preservation, transition equivariance, and
  additive step-cost equality for `DetProblem (Fin n) (Fin m)`.
- Defines `buildIsoOfChecked`, constructively lifting any candidate passing `checkFiniteIso`
  into a verified `ConceptWorldIso W1 W2`.
- Defines the meta-level `isoDiscoveryProblem W1 W2 : DetProblem (IsoSearchState n m) (IsoSearchMove n m)`
  and `isoOfSearchSolution`, proving exact bidirectional equivalence between meta-level
  `Solution (isoDiscoveryProblem W1 W2).toProblem` and `ConceptWorldIso W1 W2`.
- Defines `allFinBijections` (via canonical `0`-swap and `Fin`-lifting recursion) and
  `discoverFiniteIso`, a computable deterministic zero-hint search that filters state
  bijections by initial-state and goal compatibility before checking full transition and cost
  equivariance across all action bijections.
- Proves the four-part headline theorem `autonomous_isomorphism_discovery_sound_and_complete`:
  1. Soundness & Solution Transport: any `some (fS, invS, fA, invA)` returned by
     `discoverFiniteIso W1 W2` satisfies `checkFiniteIso = true`, builds a verified
     `ConceptWorldIso W1 W2`, and transports every `Solution W1.toProblem` to a valid
     `Solution W2.toProblem` with identical step length and identical `detExecCost`.
  2. Completeness & Scale-Invariant Equivalence: for every finite `n, m` and all
     `W1 W2 : DetProblem (Fin n) (Fin m)`, `discoverFiniteIso W1 W2 = none ↔ ¬ Nonempty (ConceptWorldIso W1 W2)`
     and `Nonempty (Solution (isoDiscoveryProblem W1 W2).toProblem) ↔ Nonempty (ConceptWorldIso W1 W2)`.
  3. Concrete Zero-Hint Scrambled-Twin Witness: on `chain3` (`n = 4, m = 3`) and a genuinely
     scrambled derangement twin `scrambledTwin3` (zero fixed states, zero fixed actions, zero
     hints supplied), `discoverFiniteIso` returns `some _`, recovers the exact hidden state
     and action bijections, yields a meta-level `Solution (isoDiscoveryProblem chain3 scrambledTwin3).toProblem`
     of length `7`, and transports `chainCanonicalSolution 3` to solve `scrambledTwin3` in
     3 steps at cost 3.
  4. Concrete Broken-World Fail-Closed Rejection: on `brokenTwin3` (final unlock operator
     rewired to a self-loop), `discoverFiniteIso chain3 brokenTwin3 = none`,
     `¬ Nonempty (ConceptWorldIso chain3 brokenTwin3)`, and
     `¬ Nonempty (Solution (isoDiscoveryProblem chain3 brokenTwin3).toProblem)`.

Does not prove:
- Polynomial-time complexity on arbitrary worst-case unlabeled graphs: exact backtracking
  over candidate bijections has worst-case exponential scaling on highly symmetric unlabeled
  graphs (the graph-isomorphism boundary).
- Approximate or incomplete analogies, non-bijective homomorphisms, stochastic transitions,
  or continuous state spaces: this module treats exact bijective discrete worlds
  `DetProblem (Fin n) (Fin m)`.
- Online active black-box query lower bounds when the transition graph is initially unknown
  and must be probed before running isomorphism discovery.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Exhaustive Computable Bijection Checker & Isomorphism Constructor
-/

/-- Exhaustively check left and right state inverse laws on `Fin n`. -/
def checkStateInv {n : Nat} (fS invS : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun s =>
    decide (invS (fS s) = s) && decide (fS (invS s) = s)

/-- Exhaustively check left and right action inverse laws on `Fin m`. -/
def checkActionInv {m : Nat} (fA invA : Fin m → Fin m) : Bool :=
  (List.finRange m).all fun a =>
    decide (invA (fA a) = a) && decide (fA (invA a) = a)

/-- Check state-only preconditions (`checkStateInv`, initial state, and goal predicate). -/
def checkStatePre {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
    (fS invS : Fin n → Fin n) : Bool :=
  checkStateInv fS invS &&
  decide (fS W1.current = W2.current) &&
  (List.finRange n).all fun s => decide (W2.desired (fS s) = W1.desired s)

/-- Exhaustively verify every `ConceptWorldIso` obligation between finite indexed discrete
    worlds `W1 W2 : DetProblem (Fin n) (Fin m)`. -/
def checkFiniteIso {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
    (fS invS : Fin n → Fin n) (fA invA : Fin m → Fin m) : Bool :=
  checkStatePre W1 W2 fS invS &&
  checkActionInv fA invA &&
  ((List.finRange n).all fun s =>
    (List.finRange m).all fun a =>
      decide (W2.graph.next (fS s) (fA a) = (W1.graph.next s a).map fS)) &&
  ((List.finRange n).all fun s =>
    (List.finRange m).all fun a =>
      decide (W2.graph.cost (fS s) (fA a) = W1.graph.cost s a))

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · cases h
  · rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · cases h
  · exact h

private theorem checkFiniteIso_statePre {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    {fS invS : Fin n → Fin n} {fA invA : Fin m → Fin m}
    (h : checkFiniteIso W1 W2 fS invS fA invA = true) :
    checkStatePre W1 W2 fS invS = true := by
  unfold checkFiniteIso at h
  exact bool_and_left (bool_and_left (bool_and_left h))

private theorem checkFiniteIso_actionInv {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    {fS invS : Fin n → Fin n} {fA invA : Fin m → Fin m}
    (h : checkFiniteIso W1 W2 fS invS fA invA = true) :
    checkActionInv fA invA = true := by
  unfold checkFiniteIso at h
  exact bool_and_right (bool_and_left (bool_and_left h))

private theorem checkFiniteIso_next {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    {fS invS : Fin n → Fin n} {fA invA : Fin m → Fin m}
    (h : checkFiniteIso W1 W2 fS invS fA invA = true) :
    ((List.finRange n).all fun s =>
      (List.finRange m).all fun a =>
        decide (W2.graph.next (fS s) (fA a) = (W1.graph.next s a).map fS)) = true := by
  unfold checkFiniteIso at h
  exact bool_and_right (bool_and_left h)

private theorem checkFiniteIso_cost {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    {fS invS : Fin n → Fin n} {fA invA : Fin m → Fin m}
    (h : checkFiniteIso W1 W2 fS invS fA invA = true) :
    ((List.finRange n).all fun s =>
      (List.finRange m).all fun a =>
        decide (W2.graph.cost (fS s) (fA a) = W1.graph.cost s a)) = true := by
  unfold checkFiniteIso at h
  exact bool_and_right h

/-- Constructively build a verified `ConceptWorldIso W1 W2` from a passing `checkFiniteIso`. -/
def buildIsoOfChecked {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
    (fS invS : Fin n → Fin n) (fA invA : Fin m → Fin m)
    (h : checkFiniteIso W1 W2 fS invS fA invA = true) :
    ConceptWorldIso W1 W2 where
  mapState := fS
  invState := invS
  mapAction := fA
  invAction := invA
  leftInvState s := by
    have hPre := checkFiniteIso_statePre h
    unfold checkStatePre checkStateInv at hPre
    have hInv := bool_and_left (bool_and_left hPre)
    have hAt := List.all_eq_true.mp hInv s (List.mem_finRange s)
    exact of_decide_eq_true (bool_and_left hAt)
  rightInvState s := by
    have hPre := checkFiniteIso_statePre h
    unfold checkStatePre checkStateInv at hPre
    have hInv := bool_and_left (bool_and_left hPre)
    have hAt := List.all_eq_true.mp hInv s (List.mem_finRange s)
    exact of_decide_eq_true (bool_and_right hAt)
  leftInvAction a := by
    have hInv := checkFiniteIso_actionInv h
    unfold checkActionInv at hInv
    have hAt := List.all_eq_true.mp hInv a (List.mem_finRange a)
    exact of_decide_eq_true (bool_and_left hAt)
  rightInvAction a := by
    have hInv := checkFiniteIso_actionInv h
    unfold checkActionInv at hInv
    have hAt := List.all_eq_true.mp hInv a (List.mem_finRange a)
    exact of_decide_eq_true (bool_and_right hAt)
  mapCurrent := by
    have hPre := checkFiniteIso_statePre h
    unfold checkStatePre at hPre
    exact of_decide_eq_true (bool_and_right (bool_and_left hPre))
  preserveNext s a := by
    have hAll := checkFiniteIso_next h
    have hS := List.all_eq_true.mp hAll s (List.mem_finRange s)
    have hA := List.all_eq_true.mp hS a (List.mem_finRange a)
    exact of_decide_eq_true hA
  preserveCost s a := by
    have hAll := checkFiniteIso_cost h
    have hS := List.all_eq_true.mp hAll s (List.mem_finRange s)
    have hA := List.all_eq_true.mp hS a (List.mem_finRange a)
    exact of_decide_eq_true hA
  preserveGoal s := by
    have hPre := checkFiniteIso_statePre h
    unfold checkStatePre at hPre
    have hGoal := bool_and_right hPre
    have hAt := List.all_eq_true.mp hGoal s (List.mem_finRange s)
    exact of_decide_eq_true hAt

private theorem checkFiniteIso_of_iso_ext {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2)
    {fS invS : Fin n → Fin n} {fA invA : Fin m → Fin m}
    (hfS : ∀ s, fS s = iso.mapState s)
    (hinvS : ∀ s, invS s = iso.invState s)
    (hfA : ∀ a, fA a = iso.mapAction a)
    (hinvA : ∀ a, invA a = iso.invAction a) :
    checkFiniteIso W1 W2 fS invS fA invA = true := by
  have hStateInv : checkStateInv fS invS = true := by
    unfold checkStateInv
    apply List.all_eq_true.mpr
    intro s _
    have hL : invS (fS s) = s := by
      rw [hfS s, hinvS (iso.mapState s), iso.leftInvState s]
    have hR : fS (invS s) = s := by
      rw [hinvS s, hfS (iso.invState s), iso.rightInvState s]
    simp [hL, hR]
  have hCur : decide (fS W1.current = W2.current) = true := by
    rw [hfS W1.current, iso.mapCurrent]
    simp
  have hGoal : ((List.finRange n).all fun s => decide (W2.desired (fS s) = W1.desired s)) = true := by
    apply List.all_eq_true.mpr
    intro s _
    rw [hfS s, iso.preserveGoal s]
    simp
  have hPre : checkStatePre W1 W2 fS invS = true := by
    unfold checkStatePre
    simp [hStateInv, hCur, hGoal]
  have hActInv : checkActionInv fA invA = true := by
    unfold checkActionInv
    apply List.all_eq_true.mpr
    intro a _
    have hL : invA (fA a) = a := by
      rw [hfA a, hinvA (iso.mapAction a), iso.leftInvAction a]
    have hR : fA (invA a) = a := by
      rw [hinvA a, hfA (iso.invAction a), iso.rightInvAction a]
    simp [hL, hR]
  have hNext : ((List.finRange n).all fun s =>
      (List.finRange m).all fun a =>
        decide (W2.graph.next (fS s) (fA a) = (W1.graph.next s a).map fS)) = true := by
    apply List.all_eq_true.mpr
    intro s _
    apply List.all_eq_true.mpr
    intro a _
    have hMapEq : (W1.graph.next s a).map fS = (W1.graph.next s a).map iso.mapState := by
      cases W1.graph.next s a with
      | none => rfl
      | some s' => simp [Option.map, hfS s']
    rw [hfS s, hfA a, hMapEq, iso.preserveNext s a]
    simp
  have hCost : ((List.finRange n).all fun s =>
      (List.finRange m).all fun a =>
        decide (W2.graph.cost (fS s) (fA a) = W1.graph.cost s a)) = true := by
    apply List.all_eq_true.mpr
    intro s _
    apply List.all_eq_true.mpr
    intro a _
    rw [hfS s, hfA a, iso.preserveCost s a]
    simp
  unfold checkFiniteIso
  simp [hPre, hActInv, hNext, hCost]

/-!
## 2. Scale-Invariant Meta-Level `DetProblem` on Staged Correspondences
-/

/-- A staged state-action correspondence prefix between finite worlds `Fin n` and `Fin m`.
    `stateImages` records images for states `0 .. stateImages.length - 1` and `actionImages`
    records images for actions `0 .. actionImages.length - 1`. -/
structure IsoSearchState (n m : Nat) where
  stateImages : List (Fin n)
  actionImages : List (Fin m)
  deriving DecidableEq

/-- Atomic move extending an `IsoSearchState` by one candidate state image or action image. -/
inductive IsoSearchMove (n m : Nat) where
  | assignState (target : Fin n)
  | assignAction (target : Fin m)
  deriving DecidableEq

/-- Totalized forward lookup from an image list (defaults to `i` when out of bounds). -/
def lookupImage {k : Nat} (xs : List (Fin k)) (i : Fin k) : Fin k :=
  match xs[i.val]? with
  | some y => y
  | none => i

private def findIndexAux {k : Nat} (y : Fin k) : List (Fin k) → Nat → Option (Fin k)
  | [], _ => none
  | x :: rest, idx =>
    if x = y then
      if h : idx < k then some ⟨idx, h⟩ else none
    else
      findIndexAux y rest (idx + 1)

/-- Totalized inverse lookup returning the index mapped to `y` in `xs` (defaults to `y`). -/
def lookupInvImage {k : Nat} (xs : List (Fin k)) (y : Fin k) : Fin k :=
  match findIndexAux y xs 0 with
  | some i => i
  | none => y

/-- Meta-level `DetGraph` for autonomous isomorphism discovery:
    extends `stateImages` first (enforcing injectivity, initial-state anchor, and goal
    compatibility), then extends `actionImages` (enforcing injectivity, transition
    equivariance, and additive cost equality). -/
def isoDiscoveryGraph {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m)) :
    DetGraph (IsoSearchState n m) (IsoSearchMove n m) where
  next st mv :=
    if hS : st.stateImages.length < n then
      match mv with
      | .assignState y =>
        let sIdx : Fin n := ⟨st.stateImages.length, hS⟩
        let curOk := if sIdx = W1.current then decide (y = W2.current) else true
        let goalOk := decide (W2.desired y = W1.desired sIdx)
        let freshOk := st.stateImages.all fun x => decide (x ≠ y)
        if freshOk && curOk && goalOk then
          some { stateImages := st.stateImages ++ [y], actionImages := st.actionImages }
        else
          none
      | .assignAction _ => none
    else if hA : st.stateImages.length = n ∧ st.actionImages.length < m then
      match mv with
      | .assignAction b =>
        let aIdx : Fin m := ⟨st.actionImages.length, hA.2⟩
        let fS := lookupImage st.stateImages
        let freshOk := st.actionImages.all fun x => decide (x ≠ b)
        let transOk := (List.finRange n).all fun s =>
          decide (W2.graph.next (fS s) b = (W1.graph.next s aIdx).map fS) &&
          decide (W2.graph.cost (fS s) b = W1.graph.cost s aIdx)
        if freshOk && transOk then
          some { stateImages := st.stateImages, actionImages := st.actionImages ++ [b] }
        else
          none
      | .assignState _ => none
    else
      none
  cost _ _ := 1

/-- Scale-invariant meta-level `DetProblem` for autonomous isomorphism discovery:
    current state is the empty correspondence, moves extend it with invariant-compatible
    state or action pairs, and the desired predicate verifies a complete `ConceptWorldIso`. -/
def isoDiscoveryProblem {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m)) :
    DetProblem (IsoSearchState n m) (IsoSearchMove n m) where
  graph := isoDiscoveryGraph W1 W2
  current := { stateImages := [], actionImages := [] }
  desired st :=
    decide (st.stateImages.length = n) &&
    decide (st.actionImages.length = m) &&
    checkFiniteIso W1 W2
      (lookupImage st.stateImages) (lookupInvImage st.stateImages)
      (lookupImage st.actionImages) (lookupInvImage st.actionImages)

/-- Constructively extract a verified `ConceptWorldIso W1 W2` from any `Solution` to the
    meta-level `isoDiscoveryProblem W1 W2`. -/
def isoOfSearchSolution {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (sol : Solution (isoDiscoveryProblem W1 W2).toProblem) :
    ConceptWorldIso W1 W2 :=
  buildIsoOfChecked W1 W2
    (lookupImage sol.target.stateImages) (lookupInvImage sol.target.stateImages)
    (lookupImage sol.target.actionImages) (lookupInvImage sol.target.actionImages)
    (by
      have hGoal : (isoDiscoveryProblem W1 W2).desired sol.target = true := sol.reachesDesired
      unfold isoDiscoveryProblem at hGoal
      dsimp only at hGoal
      exact bool_and_right hGoal)

private def prefixImages {k : Nat} (f : Fin k → Fin k) : (len : Nat) → len ≤ k → List (Fin k)
  | 0, _ => []
  | r + 1, hLe => prefixImages f r (Nat.le_of_succ_le hLe) ++ [f ⟨r, hLe⟩]

private theorem prefixImages_length {k : Nat} (f : Fin k → Fin k) :
    ∀ (len : Nat) (hLe : len ≤ k), (prefixImages f len hLe).length = len
  | 0, _ => rfl
  | r + 1, hLe => by
    unfold prefixImages
    rw [List.length_append, prefixImages_length f r (Nat.le_of_succ_le hLe)]
    rfl

private theorem prefixImages_getElem? {k : Nat} (f : Fin k → Fin k) :
    ∀ (len : Nat) (hLe : len ≤ k) (i : Nat) (hi : i < len),
      (prefixImages f len hLe)[i]? = some (f ⟨i, Nat.lt_of_lt_of_le hi hLe⟩)
  | 0, _, _, hi => by omega
  | r + 1, hLe, i, hi => by
    unfold prefixImages
    have hLen := prefixImages_length f r (Nat.le_of_succ_le hLe)
    match Nat.decLt i r with
    | isTrue hir =>
      rw [List.getElem?_append_left (by omega)]
      exact prefixImages_getElem? f r (Nat.le_of_succ_le hLe) i hir
    | isFalse hNotLt =>
      have hiEq : i = r := by omega
      subst hiEq
      rw [List.getElem?_append_right (by omega)]
      simp [hLen]

private theorem prefixImages_mem {k : Nat} (f : Fin k → Fin k) :
    ∀ (len : Nat) (hLe : len ≤ k) (y : Fin k),
      y ∈ prefixImages f len hLe → ∃ (i : Fin k), i.val < len ∧ f i = y
  | 0, _, _, hMem => by cases hMem
  | r + 1, hLe, y, hMem => by
    unfold prefixImages at hMem
    cases List.mem_append.mp hMem with
    | inl hL =>
      obtain ⟨i, hiLt, hiEq⟩ := prefixImages_mem f r (Nat.le_of_succ_le hLe) y hL
      exact ⟨i, Nat.lt_succ_of_lt hiLt, hiEq⟩
    | inr hR =>
      have hy : y = f ⟨r, hLe⟩ := List.mem_singleton.mp hR
      exact ⟨⟨r, hLe⟩, Nat.lt_succ_self r, hy.symm⟩

private theorem prefixImages_not_mem {k : Nat} (f inv : Fin k → Fin k)
    (hLeft : ∀ x, inv (f x) = x) (r : Nat) (hLt : r < k) :
    f ⟨r, hLt⟩ ∉ prefixImages f r (Nat.le_of_lt hLt) := by
  intro hMem
  obtain ⟨i, hiLt, hiEq⟩ := prefixImages_mem f r (Nat.le_of_lt hLt) (f ⟨r, hLt⟩) hMem
  have hBack := congrArg inv hiEq
  rw [hLeft i, hLeft ⟨r, hLt⟩] at hBack
  have hVal := congrArg Fin.val hBack
  dsimp only at hVal
  omega

private theorem lookupImage_prefixImages_full {k : Nat} (f : Fin k → Fin k) (i : Fin k) :
    lookupImage (prefixImages f k (Nat.le_refl k)) i = f i := by
  unfold lookupImage
  rw [prefixImages_getElem? f k (Nat.le_refl k) i.val i.isLt]

private theorem findIndexAux_of_indexed {k : Nat} (f inv : Fin k → Fin k)
    (hLeft : ∀ x, inv (f x) = x) (hRight : ∀ y, f (inv y) = y) (y : Fin k) :
    ∀ (xs : List (Fin k)) (base : Nat) (hBound : base + xs.length ≤ k),
      (∀ (off : Nat) (hOff : off < xs.length),
        xs[off]? = some (f ⟨base + off, by omega⟩)) →
      base ≤ (inv y).val →
      (inv y).val < base + xs.length →
      findIndexAux y xs base = some (inv y)
  | [], base, _, _, hGe, hLt => by
    simp only [List.length_nil, Nat.add_zero] at hLt
    omega
  | x :: rest, base, hBound, hIdx, hGe, hLt => by
    have hxEq : x = f ⟨base, by simp only [List.length_cons] at hBound; omega⟩ := by
      have h0 := hIdx 0 (by simp)
      simp only [List.getElem?_cons_zero, Nat.add_zero] at h0
      injection h0
    unfold findIndexAux
    match Nat.decEq base (inv y).val with
    | isTrue hBase =>
      have hFin : (⟨base, by simp only [List.length_cons] at hBound; omega⟩ : Fin k) = inv y :=
        Fin.ext hBase
      have hxy : x = y := by
        rw [hxEq, hFin, hRight y]
      have hBaseLt : base < k := by simp only [List.length_cons] at hBound; omega
      simp [hxy, hBaseLt, hFin]
    | isFalse hBase =>
      have hNe : x ≠ y := by
        intro hxy
        have hBack := congrArg inv (Eq.trans hxEq.symm hxy)
        rw [hLeft] at hBack
        have hVal := congrArg Fin.val hBack
        dsimp only at hVal
        exact hBase hVal
      simp only [hNe, ↓reduceIte]
      have hRestBound : base + 1 + rest.length ≤ k := by
        simp only [List.length_cons] at hBound
        omega
      apply findIndexAux_of_indexed f inv hLeft hRight y rest (base + 1) hRestBound
      · intro off hOff
        have hStep := hIdx (off + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem?_cons_succ] at hStep
        have hAdd : base + (off + 1) = base + 1 + off := by omega
        have hFinEq : (⟨base + (off + 1), by simp only [List.length_cons] at hBound; omega⟩ : Fin k) =
            ⟨base + 1 + off, by omega⟩ := Fin.ext hAdd
        rw [← hFinEq]
        exact hStep
      · omega
      · simp only [List.length_cons] at hLt
        omega

private theorem lookupInvImage_prefixImages_full {k : Nat} (f inv : Fin k → Fin k)
    (hLeft : ∀ x, inv (f x) = x) (hRight : ∀ y, f (inv y) = y) (y : Fin k) :
    lookupInvImage (prefixImages f k (Nat.le_refl k)) y = inv y := by
  unfold lookupInvImage
  have hLen := prefixImages_length f k (Nat.le_refl k)
  have hBound : 0 + (prefixImages f k (Nat.le_refl k)).length ≤ k := by omega
  have hFind : findIndexAux y (prefixImages f k (Nat.le_refl k)) 0 = some (inv y) := by
    apply findIndexAux_of_indexed f inv hLeft hRight y (prefixImages f k (Nat.le_refl k)) 0 hBound
    · intro off hOff
      have hOffK : off < k := by omega
      have hGet := prefixImages_getElem? f k (Nat.le_refl k) off hOffK
      have hZero : (⟨0 + off, by omega⟩ : Fin k) = ⟨off, hOffK⟩ := by
        apply Fin.ext
        simp
      rw [hZero]
      exact hGet
    · exact Nat.zero_le _
    · have := (inv y).isLt
      omega
  rw [hFind]

private def actionPathAppend {S A : Type} {G : ActionGraph S A} {u v w : S} :
    ActionPath G u v → ActionPath G v w → ActionPath G u w
  | .nil _, q => q
  | .cons a hStep rest, q => .cons a hStep (actionPathAppend rest q)

private theorem actionPathAppend_length {S A : Type} {G : ActionGraph S A} {u v w : S} :
    (p : ActionPath G u v) → (q : ActionPath G v w) →
    (actionPathAppend p q).length = p.length + q.length
  | .nil _, q => by
    show q.length = 0 + q.length
    omega
  | .cons _ _ rest, q => by
    show (actionPathAppend rest q).length + 1 = rest.length + 1 + q.length
    rw [actionPathAppend_length rest q]
    omega

private def isoStatePrefixPath {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2) :
    (r : Nat) → (hLe : r ≤ n) →
    ActionPath (isoDiscoveryGraph W1 W2).toActionGraph
      { stateImages := [], actionImages := [] }
      { stateImages := prefixImages iso.mapState r hLe, actionImages := [] }
  | 0, _ => .nil ({ stateImages := [], actionImages := [] } : IsoSearchState n m)
  | r + 1, hLe =>
    have hPrevLe : r ≤ n := Nat.le_of_succ_le hLe
    have hLt : r < n := hLe
    let stPrev : IsoSearchState n m := { stateImages := prefixImages iso.mapState r hPrevLe, actionImages := [] }
    let stNext : IsoSearchState n m := { stateImages := prefixImages iso.mapState (r + 1) hLe, actionImages := [] }
    let y : Fin n := iso.mapState ⟨r, hLt⟩
    have hStep : (isoDiscoveryGraph W1 W2).toActionGraph.step stPrev (.assignState y) stNext := by
      show (isoDiscoveryGraph W1 W2).next stPrev (.assignState y) = some stNext
      unfold isoDiscoveryGraph
      dsimp only
      have hLen : stPrev.stateImages.length = r := prefixImages_length iso.mapState r hPrevLe
      have hLenLt : stPrev.stateImages.length < n := by omega
      simp only [hLenLt, ↓reduceDIte]
      have hIdxEq : (⟨stPrev.stateImages.length, hLenLt⟩ : Fin n) = ⟨r, hLt⟩ := Fin.ext hLen
      have hNotMem : y ∉ stPrev.stateImages :=
        prefixImages_not_mem iso.mapState iso.invState iso.leftInvState r hLt
      have hFresh : (stPrev.stateImages.all fun x => decide (x ≠ y)) = true := by
        apply List.all_eq_true.mpr
        intro x hxMem
        exact decide_eq_true (fun hxy => hNotMem (hxy ▸ hxMem))
      have hCur : (if (⟨stPrev.stateImages.length, hLenLt⟩ : Fin n) = W1.current then
          decide (y = W2.current) else true) = true := by
        match decEq (⟨stPrev.stateImages.length, hLenLt⟩ : Fin n) W1.current with
        | isTrue hEq =>
          simp only [hEq, ↓reduceIte]
          have hRCur : (⟨r, hLt⟩ : Fin n) = W1.current := Eq.trans hIdxEq.symm hEq
          have hyCur : y = W2.current := by
            dsimp only [y]
            rw [hRCur]
            exact iso.mapCurrent
          exact decide_eq_true hyCur
        | isFalse hEq =>
          simp only [hEq, ↓reduceIte]
      have hGoal : decide (W2.desired y = W1.desired ⟨stPrev.stateImages.length, hLenLt⟩) = true := by
        rw [hIdxEq]
        dsimp only [y]
        rw [iso.preserveGoal ⟨r, hLt⟩]
        exact decide_eq_true rfl
      rw [hFresh, hCur, hGoal]
      rfl
    actionPathAppend (isoStatePrefixPath iso r hPrevLe) (.cons (.assignState y) hStep (.nil stNext))

private theorem isoStatePrefixPath_length {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2) :
    ∀ (r : Nat) (hLe : r ≤ n), (isoStatePrefixPath iso r hLe).length = r
  | 0, _ => rfl
  | r + 1, hLe => by
    unfold isoStatePrefixPath
    rw [actionPathAppend_length, isoStatePrefixPath_length iso r (Nat.le_of_succ_le hLe)]
    rfl

private def isoActionPrefixPath {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2) :
    (r : Nat) → (hLe : r ≤ m) →
    ActionPath (isoDiscoveryGraph W1 W2).toActionGraph
      { stateImages := prefixImages iso.mapState n (Nat.le_refl n), actionImages := [] }
      { stateImages := prefixImages iso.mapState n (Nat.le_refl n),
        actionImages := prefixImages iso.mapAction r hLe }
  | 0, _ =>
    .nil ({ stateImages := prefixImages iso.mapState n (Nat.le_refl n), actionImages := [] } : IsoSearchState n m)
  | r + 1, hLe =>
    have hPrevLe : r ≤ m := Nat.le_of_succ_le hLe
    have hLt : r < m := hLe
    let fullStates := prefixImages iso.mapState n (Nat.le_refl n)
    let stPrev : IsoSearchState n m :=
      { stateImages := fullStates, actionImages := prefixImages iso.mapAction r hPrevLe }
    let stNext : IsoSearchState n m :=
      { stateImages := fullStates, actionImages := prefixImages iso.mapAction (r + 1) hLe }
    let b : Fin m := iso.mapAction ⟨r, hLt⟩
    have hStep : (isoDiscoveryGraph W1 W2).toActionGraph.step stPrev (.assignAction b) stNext := by
      show (isoDiscoveryGraph W1 W2).next stPrev (.assignAction b) = some stNext
      unfold isoDiscoveryGraph
      dsimp only
      have hSLen : stPrev.stateImages.length = n := prefixImages_length iso.mapState n (Nat.le_refl n)
      have hALen : stPrev.actionImages.length = r := prefixImages_length iso.mapAction r hPrevLe
      have hNotSLt : ¬ stPrev.stateImages.length < n := by omega
      have hACond : stPrev.stateImages.length = n ∧ stPrev.actionImages.length < m :=
        ⟨hSLen, by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false hNotSLt), dite_eq_left_of_eq_true (eq_true hACond)]
      have hIdxEq : (⟨stPrev.actionImages.length, hACond.2⟩ : Fin m) = ⟨r, hLt⟩ := Fin.ext hALen
      have hNotMem : b ∉ stPrev.actionImages :=
        prefixImages_not_mem iso.mapAction iso.invAction iso.leftInvAction r hLt
      have hFresh : (stPrev.actionImages.all fun x => decide (x ≠ b)) = true := by
        apply List.all_eq_true.mpr
        intro x hxMem
        exact decide_eq_true (fun hxb => hNotMem (hxb ▸ hxMem))
      have hTrans : ((List.finRange n).all fun s =>
          decide (W2.graph.next (lookupImage stPrev.stateImages s) b =
            (W1.graph.next s ⟨stPrev.actionImages.length, hACond.2⟩).map (lookupImage stPrev.stateImages)) &&
          decide (W2.graph.cost (lookupImage stPrev.stateImages s) b =
            W1.graph.cost s ⟨stPrev.actionImages.length, hACond.2⟩)) = true := by
        apply List.all_eq_true.mpr
        intro s _
        rw [hIdxEq]
        have hfS : ∀ x : Fin n, lookupImage stPrev.stateImages x = iso.mapState x := fun x =>
          lookupImage_prefixImages_full iso.mapState x
        have hMapEq : (W1.graph.next s ⟨r, hLt⟩).map (lookupImage stPrev.stateImages) =
            (W1.graph.next s ⟨r, hLt⟩).map iso.mapState := by
          cases W1.graph.next s ⟨r, hLt⟩ with
          | none => rfl
          | some s' =>
            show some (lookupImage stPrev.stateImages s') = some (iso.mapState s')
            rw [hfS s']
        have hNextEq : W2.graph.next (lookupImage stPrev.stateImages s) b =
            (W1.graph.next s ⟨r, hLt⟩).map (lookupImage stPrev.stateImages) := by
          rw [hfS s, hMapEq]
          exact iso.preserveNext s ⟨r, hLt⟩
        have hCostEq : W2.graph.cost (lookupImage stPrev.stateImages s) b =
            W1.graph.cost s ⟨r, hLt⟩ := by
          rw [hfS s]
          exact iso.preserveCost s ⟨r, hLt⟩
        have hDec1 : decide (W2.graph.next (lookupImage stPrev.stateImages s) b =
            (W1.graph.next s ⟨r, hLt⟩).map (lookupImage stPrev.stateImages)) = true :=
          decide_eq_true hNextEq
        have hDec2 : decide (W2.graph.cost (lookupImage stPrev.stateImages s) b =
            W1.graph.cost s ⟨r, hLt⟩) = true :=
          decide_eq_true hCostEq
        rw [hDec1, hDec2]
        rfl
      rw [hFresh, hTrans]
      rfl
    actionPathAppend (isoActionPrefixPath iso r hPrevLe) (.cons (.assignAction b) hStep (.nil stNext))

private theorem isoActionPrefixPath_length {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2) :
    ∀ (r : Nat) (hLe : r ≤ m), (isoActionPrefixPath iso r hLe).length = r
  | 0, _ => rfl
  | r + 1, hLe => by
    unfold isoActionPrefixPath
    rw [actionPathAppend_length, isoActionPrefixPath_length iso r (Nat.le_of_succ_le hLe)]
    rfl

/-- Constructively lift any `ConceptWorldIso W1 W2` into a `Solution` of exact length `n + m`
    for the meta-level `isoDiscoveryProblem W1 W2`. -/
def solutionOfIso {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2) :
    Solution (isoDiscoveryProblem W1 W2).toProblem where
  target :=
    { stateImages := prefixImages iso.mapState n (Nat.le_refl n)
      actionImages := prefixImages iso.mapAction m (Nat.le_refl m) }
  path :=
    actionPathAppend
      (isoStatePrefixPath iso n (Nat.le_refl n))
      (isoActionPrefixPath iso m (Nat.le_refl m))
  reachesDesired := by
    show (isoDiscoveryProblem W1 W2).desired
      { stateImages := prefixImages iso.mapState n (Nat.le_refl n)
        actionImages := prefixImages iso.mapAction m (Nat.le_refl m) } = true
    unfold isoDiscoveryProblem
    dsimp only
    have hSLen : (prefixImages iso.mapState n (Nat.le_refl n)).length = n :=
      prefixImages_length iso.mapState n (Nat.le_refl n)
    have hALen : (prefixImages iso.mapAction m (Nat.le_refl m)).length = m :=
      prefixImages_length iso.mapAction m (Nat.le_refl m)
    have hChk : checkFiniteIso W1 W2
        (lookupImage (prefixImages iso.mapState n (Nat.le_refl n)))
        (lookupInvImage (prefixImages iso.mapState n (Nat.le_refl n)))
        (lookupImage (prefixImages iso.mapAction m (Nat.le_refl m)))
        (lookupInvImage (prefixImages iso.mapAction m (Nat.le_refl m))) = true :=
      checkFiniteIso_of_iso_ext iso
        (lookupImage_prefixImages_full iso.mapState)
        (lookupInvImage_prefixImages_full iso.mapState iso.invState iso.leftInvState iso.rightInvState)
        (lookupImage_prefixImages_full iso.mapAction)
        (lookupInvImage_prefixImages_full iso.mapAction iso.invAction iso.leftInvAction iso.rightInvAction)
    simp [hSLen, hALen, hChk]

private theorem solutionOfIso_length {n m : Nat} {W1 W2 : DetProblem (Fin n) (Fin m)}
    (iso : ConceptWorldIso W1 W2) :
    (solutionOfIso iso).path.length = n + m := by
  show (actionPathAppend (G := (isoDiscoveryGraph W1 W2).toActionGraph)
    (isoStatePrefixPath iso n (Nat.le_refl n))
    (isoActionPrefixPath iso m (Nat.le_refl m))).length = n + m
  rw [actionPathAppend_length, isoStatePrefixPath_length, isoActionPrefixPath_length]

/-!
## 3. Canonical Enumeration of All `Fin k` Bijections & Constructive Completeness
-/

/-- Involutive transposition swapping `a` and `b` on `Fin n`. -/
def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapFin_involutive {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  match decEq x a with
  | isTrue hxa =>
    subst hxa
    match decEq b x with
    | isTrue hba =>
      subst hba
      simp
    | isFalse hba =>
      simp [hba]
  | isFalse hxa =>
    match decEq x b with
    | isTrue hxb =>
      subst hxb
      simp [hxa]
    | isFalse hxb =>
      simp [hxa, hxb]

private theorem swapFin_left {n : Nat} (a b : Fin n) :
    swapFin a b a = b := by
  unfold swapFin
  simp

private theorem swapFin_right {n : Nat} (a b : Fin n) :
    swapFin a b b = a := by
  unfold swapFin
  match decEq b a with
  | isTrue hba =>
    subst hba
    simp
  | isFalse hba =>
    simp [hba]

/-- Lift a map `g : Fin k → Fin k` to `Fin (k + 1) → Fin (k + 1)` fixing `0`. -/
def liftFin {k : Nat} (g : Fin k → Fin k) : Fin (k + 1) → Fin (k + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ k⟩
  | ⟨i + 1, hi⟩ =>
    let y := g ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩

/-- Canonical enumeration of all `k!` bijections `(f, inv)` on `Fin k`. -/
def allFinBijections : (k : Nat) → List ((Fin k → Fin k) × (Fin k → Fin k))
  | 0 => [(fun x => x, fun x => x)]
  | k + 1 =>
    let zero : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    (List.finRange (k + 1)).flatMap fun y0 =>
      (allFinBijections k).map fun pair =>
        (fun x => swapFin zero y0 (liftFin pair.1 x),
         fun y => liftFin pair.2 (swapFin zero y0 y))

private theorem allFinBijections_complete :
    ∀ (k : Nat) (f inv : Fin k → Fin k),
      (∀ x, inv (f x) = x) →
      (∀ y, f (inv y) = y) →
      ∃ p ∈ allFinBijections k, (∀ x, p.1 x = f x) ∧ (∀ y, p.2 y = inv y)
  | 0, f, inv, _, _ => by
    refine ⟨(fun x => x, fun x => x), ?_, ?_, ?_⟩
    · simp [allFinBijections]
    · intro x
      exact Fin.elim0 x
    · intro y
      exact Fin.elim0 y
  | k + 1, f, inv, hLeft, hRight => by
    let zero : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    let y0 : Fin (k + 1) := f zero
    let h : Fin (k + 1) → Fin (k + 1) := fun x => swapFin zero y0 (f x)
    let invh : Fin (k + 1) → Fin (k + 1) := fun y => inv (swapFin zero y0 y)
    have hhLeft : ∀ x, invh (h x) = x := by
      intro x
      dsimp only [invh, h]
      rw [swapFin_involutive, hLeft x]
    have hhRight : ∀ y, h (invh y) = y := by
      intro y
      dsimp only [invh, h]
      rw [hRight, swapFin_involutive]
    have hhZero : h zero = zero := by
      dsimp only [h, y0]
      exact swapFin_right zero (f zero)
    have hinvhZero : invh zero = zero := by
      dsimp only [invh, y0]
      rw [swapFin_left]
      exact hLeft zero
    have hhSuccNeZero : ∀ (i : Fin k), (h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ 0 := by
      intro i hEq
      have hFinEq : h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = zero := Fin.ext hEq
      have hBack : invh (h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = invh zero :=
        congrArg invh hFinEq
      rw [hhLeft, hinvhZero] at hBack
      have hVal := congrArg Fin.val hBack
      dsimp only [zero] at hVal
      omega
    have hinvhSuccNeZero : ∀ (j : Fin k), (invh ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val ≠ 0 := by
      intro j hEq
      have hFinEq : invh ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = zero := Fin.ext hEq
      have hFwd : h (invh ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = h zero :=
        congrArg h hFinEq
      rw [hhRight, hhZero] at hFwd
      have hVal := congrArg Fin.val hFwd
      dsimp only [zero] at hVal
      omega
    let g : Fin k → Fin k := fun i =>
      ⟨(h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1, by
        have hLt := (h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt
        have hNe := hhSuccNeZero i
        omega⟩
    let invg : Fin k → Fin k := fun j =>
      ⟨(invh ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val - 1, by
        have hLt := (invh ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt
        have hNe := hinvhSuccNeZero j
        omega⟩
    have hgLift : ∀ x : Fin (k + 1), liftFin g x = h x := by
      intro x
      cases x with
      | mk xv hx =>
        cases xv with
        | zero =>
          show zero = h zero
          exact hhZero.symm
        | succ i =>
          apply Fin.ext
          dsimp only [liftFin, g]
          have hNe := hhSuccNeZero ⟨i, Nat.lt_of_succ_lt_succ hx⟩
          dsimp only at hNe
          omega
    have hinvgLift : ∀ y : Fin (k + 1), liftFin invg y = invh y := by
      intro y
      cases y with
      | mk yv hy =>
        cases yv with
        | zero =>
          show zero = invh zero
          exact hinvhZero.symm
        | succ j =>
          apply Fin.ext
          dsimp only [liftFin, invg]
          have hNe := hinvhSuccNeZero ⟨j, Nat.lt_of_succ_lt_succ hy⟩
          dsimp only at hNe
          omega
    have hgLeft : ∀ i : Fin k, invg (g i) = i := by
      intro i
      cases i with
      | mk iv hi =>
        apply Fin.ext
        have hLiftStep : liftFin invg (liftFin g ⟨iv + 1, Nat.succ_lt_succ hi⟩) =
            ⟨iv + 1, Nat.succ_lt_succ hi⟩ := by
          rw [hgLift, hinvgLift, hhLeft]
        have hVal : (invg (g ⟨iv, hi⟩)).val + 1 = iv + 1 := by
          have hRaw := congrArg Fin.val hLiftStep
          simpa only [liftFin, Fin.eta] using hRaw
        exact Nat.succ.inj hVal
    have hgRight : ∀ j : Fin k, g (invg j) = j := by
      intro j
      cases j with
      | mk jv hj =>
        apply Fin.ext
        have hLiftStep : liftFin g (liftFin invg ⟨jv + 1, Nat.succ_lt_succ hj⟩) =
            ⟨jv + 1, Nat.succ_lt_succ hj⟩ := by
          rw [hinvgLift, hgLift, hhRight]
        have hVal : (g (invg ⟨jv, hj⟩)).val + 1 = jv + 1 := by
          have hRaw := congrArg Fin.val hLiftStep
          simpa only [liftFin, Fin.eta] using hRaw
        exact Nat.succ.inj hVal
    obtain ⟨q, hqMem, hq1, hq2⟩ := allFinBijections_complete k g invg hgLeft hgRight
    let cand : (Fin (k + 1) → Fin (k + 1)) × (Fin (k + 1) → Fin (k + 1)) :=
      (fun x => swapFin zero y0 (liftFin q.1 x),
       fun y => liftFin q.2 (swapFin zero y0 y))
    have hqLift1 : ∀ x : Fin (k + 1), liftFin q.1 x = liftFin g x := by
      intro x
      cases x with
      | mk xv hx =>
        cases xv with
        | zero => rfl
        | succ i =>
          apply Fin.ext
          dsimp only [liftFin]
          rw [hq1 ⟨i, Nat.lt_of_succ_lt_succ hx⟩]
    have hqLift2 : ∀ y : Fin (k + 1), liftFin q.2 y = liftFin invg y := by
      intro y
      cases y with
      | mk yv hy =>
        cases yv with
        | zero => rfl
        | succ j =>
          apply Fin.ext
          dsimp only [liftFin]
          rw [hq2 ⟨j, Nat.lt_of_succ_lt_succ hy⟩]
    refine ⟨cand, ?_, ?_, ?_⟩
    · unfold allFinBijections
      rw [List.mem_flatMap]
      refine ⟨y0, List.mem_finRange y0, ?_⟩
      rw [List.mem_map]
      exact ⟨q, hqMem, rfl⟩
    · intro x
      dsimp only [cand]
      rw [hqLift1 x, hgLift x]
      dsimp only [h]
      exact swapFin_involutive zero y0 (f x)
    · intro y
      dsimp only [cand]
      rw [hqLift2 (swapFin zero y0 y), hinvgLift (swapFin zero y0 y)]
      dsimp only [invh]
      rw [swapFin_involutive]

/-!
## 4. Zero-Hint Autonomous Finite Isomorphism Discovery
-/

/-- Computable deterministic zero-hint search for a structural isomorphism between finite
    indexed discrete concept worlds `W1 W2 : DetProblem (Fin n) (Fin m)`. Filters candidate
    state bijections by `checkStatePre` before scanning action bijections with `checkFiniteIso`. -/
def discoverFiniteIso {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m)) :
    Option ((Fin n → Fin n) × (Fin n → Fin n) × (Fin m → Fin m) × (Fin m → Fin m)) :=
  ((allFinBijections n).filter fun pS => checkStatePre W1 W2 pS.1 pS.2).findSome? fun pS =>
    (allFinBijections m).findSome? fun pA =>
      if checkFiniteIso W1 W2 pS.1 pS.2 pA.1 pA.2 then
        some (pS.1, pS.2, pA.1, pA.2)
      else
        none

private theorem findSome_eq_some_elim {α β : Type} {f : α → Option β} {y : β} :
    ∀ {l : List α}, l.findSome? f = some y → ∃ x ∈ l, f x = some y
  | [], h => by cases h
  | a :: as, h => by
    simp only [List.findSome?] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨x, hxMem, hfx⟩ := findSome_eq_some_elim h
      exact ⟨x, List.mem_cons_of_mem a hxMem, hfx⟩
    | some b =>
      rw [hfa] at h
      injection h with hby
      subst hby
      exact ⟨a, List.mem_cons_self, hfa⟩

private theorem findSome_eq_none_elim {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.findSome? f = none → ∀ x ∈ l, f x = none
  | [], _, _, hMem => by cases hMem
  | a :: as, h, x, hMem => by
    simp only [List.findSome?] at h
    cases hfa : f a with
    | some b =>
      rw [hfa] at h
      cases h
    | none =>
      rw [hfa] at h
      cases hMem with
      | head => exact hfa
      | tail _ hTail => exact findSome_eq_none_elim h x hTail

private theorem discoverFiniteIso_sound {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
    (fS invS : Fin n → Fin n) (fA invA : Fin m → Fin m)
    (hDisc : discoverFiniteIso W1 W2 = some (fS, invS, fA, invA)) :
    checkFiniteIso W1 W2 fS invS fA invA = true := by
  unfold discoverFiniteIso at hDisc
  obtain ⟨pS, _, hInner⟩ := findSome_eq_some_elim hDisc
  obtain ⟨pA, _, hStep⟩ := findSome_eq_some_elim hInner
  cases hChk : checkFiniteIso W1 W2 pS.1 pS.2 pA.1 pA.2 with
  | true =>
    simp only [hChk, ↓reduceIte] at hStep
    injection hStep with hTuple
    have hfS : pS.1 = fS := congrArg (fun t => t.1) hTuple
    have hinvS : pS.2 = invS := congrArg (fun t => t.2.1) hTuple
    have hfA : pA.1 = fA := congrArg (fun t => t.2.2.1) hTuple
    have hinvA : pA.2 = invA := congrArg (fun t => t.2.2.2) hTuple
    rw [← hfS, ← hinvS, ← hfA, ← hinvA]
    exact hChk
  | false =>
    simp only [hChk] at hStep
    cases hStep

private theorem discoverFiniteIso_complete {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
    (hNone : discoverFiniteIso W1 W2 = none) :
    ¬ Nonempty (ConceptWorldIso W1 W2) := by
  rintro ⟨iso⟩
  obtain ⟨pS, hpSMem, hpS1, hpS2⟩ :=
    allFinBijections_complete n iso.mapState iso.invState iso.leftInvState iso.rightInvState
  obtain ⟨pA, hpAMem, hpA1, hpA2⟩ :=
    allFinBijections_complete m iso.mapAction iso.invAction iso.leftInvAction iso.rightInvAction
  have hChk : checkFiniteIso W1 W2 pS.1 pS.2 pA.1 pA.2 = true :=
    checkFiniteIso_of_iso_ext iso hpS1 hpS2 hpA1 hpA2
  have hPre : checkStatePre W1 W2 pS.1 pS.2 = true := checkFiniteIso_statePre hChk
  have hpSFiltered : pS ∈ (allFinBijections n).filter (fun p => checkStatePre W1 W2 p.1 p.2) :=
    List.mem_filter.mpr ⟨hpSMem, hPre⟩
  unfold discoverFiniteIso at hNone
  have hOuterNone := findSome_eq_none_elim hNone pS hpSFiltered
  have hInnerNone := findSome_eq_none_elim hOuterNone pA hpAMem
  simp only [hChk, ↓reduceIte] at hInnerNone
  cases hInnerNone

private theorem discoverFiniteIso_eq_none_of_not_nonempty {n m : Nat}
    (W1 W2 : DetProblem (Fin n) (Fin m))
    (hNot : ¬ Nonempty (ConceptWorldIso W1 W2)) :
    discoverFiniteIso W1 W2 = none := by
  cases hDisc : discoverFiniteIso W1 W2 with
  | none => rfl
  | some quad =>
    rcases quad with ⟨fS, invS, fA, invA⟩
    have hChk := discoverFiniteIso_sound W1 W2 fS invS fA invA hDisc
    exact False.elim (hNot ⟨buildIsoOfChecked W1 W2 fS invS fA invA hChk⟩)

/-!
## 5. Concrete 3-Stage Chain, Scrambled Twin Witness & Broken Negative Control
-/

/-- Concrete 3-stage source chain world (`n = 4` states, `m = 3` operators). -/
abbrev chain3 : DetProblem (Fin 4) (Fin 3) :=
  parametricChainWorld 3

/-- Genuinely scrambled non-identity twin of `chain3` with zero fixed states and zero fixed
    actions (`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`; actions `0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def scrambledTwin3Graph : DetGraph (Fin 4) (Fin 3) where
  next s a :=
    if s.val = 2 ∧ a.val = 1 then some ⟨0, by omega⟩
    else if s.val = 0 ∧ a.val = 2 then some ⟨3, by omega⟩
    else if s.val = 3 ∧ a.val = 0 then some ⟨1, by omega⟩
    else some s
  cost _ _ := 1

def scrambledTwin3 : DetProblem (Fin 4) (Fin 3) where
  graph := scrambledTwin3Graph
  current := ⟨2, by omega⟩
  desired s := decide (s.val = 1)

/-- Broken negative-control twin: identical to `scrambledTwin3` except the final unlock
    operator (`3 --[0]--> 1`) is rewired to a self-loop. -/
def brokenTwin3Graph : DetGraph (Fin 4) (Fin 3) where
  next s a :=
    if s.val = 2 ∧ a.val = 1 then some ⟨0, by omega⟩
    else if s.val = 0 ∧ a.val = 2 then some ⟨3, by omega⟩
    else some s
  cost _ _ := 1

def brokenTwin3 : DetProblem (Fin 4) (Fin 3) where
  graph := brokenTwin3Graph
  current := ⟨2, by omega⟩
  desired s := decide (s.val = 1)

private theorem discover_chain3_scrambledTwin3_isSome :
    (discoverFiniteIso chain3 scrambledTwin3).isSome = true := by
  rfl

private theorem discover_chain3_brokenTwin3_eq_none :
    discoverFiniteIso chain3 brokenTwin3 = none := by
  rfl

private theorem fin4_eq_one_of_goal (x : Fin 4) (hGoal : decide (x.val = 1) = true) :
    x = ⟨1, by omega⟩ := by
  apply Fin.ext
  exact of_decide_eq_true hGoal

private theorem scrambledTwin3_unique_mappings
    (iso : ConceptWorldIso chain3 scrambledTwin3) :
    iso.mapState ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧
    iso.mapState ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
    iso.mapState ⟨2, by omega⟩ = ⟨3, by omega⟩ ∧
    iso.mapState ⟨3, by omega⟩ = ⟨1, by omega⟩ ∧
    iso.mapAction ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
    iso.mapAction ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
    iso.mapAction ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
  have hS0 : iso.mapState ⟨0, by omega⟩ = ⟨2, by omega⟩ := iso.mapCurrent
  have hS3Goal : scrambledTwin3.desired (iso.mapState ⟨3, by omega⟩) = true := by
    rw [iso.preserveGoal ⟨3, by omega⟩]
    rfl
  have hS3 : iso.mapState ⟨3, by omega⟩ = ⟨1, by omega⟩ :=
    fin4_eq_one_of_goal (iso.mapState ⟨3, by omega⟩) hS3Goal
  have hStep0 : scrambledTwin3Graph.next ⟨2, by omega⟩ (iso.mapAction ⟨0, by omega⟩) =
      some (iso.mapState ⟨1, by omega⟩) := by
    have hN := iso.preserveNext ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [hS0] at hN
    exact hN
  have hS1NeS0 : iso.mapState ⟨1, by omega⟩ ≠ ⟨2, by omega⟩ := by
    intro hEq
    have hBack := congrArg iso.invState (Eq.trans hEq hS0.symm)
    rw [iso.leftInvState, iso.leftInvState] at hBack
    cases hBack
  have hA0 : iso.mapAction ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    cases hAct : iso.mapAction ⟨0, by omega⟩ with
    | mk av ha =>
      match av, ha with
      | 0, _ =>
        rw [hAct] at hStep0
        simp [scrambledTwin3Graph] at hStep0
        exact False.elim (hS1NeS0 hStep0.symm)
      | 1, _ => rfl
      | 2, _ =>
        rw [hAct] at hStep0
        simp [scrambledTwin3Graph] at hStep0
        exact False.elim (hS1NeS0 hStep0.symm)
  have hS1 : iso.mapState ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [hA0] at hStep0
    simp [scrambledTwin3Graph] at hStep0
    exact hStep0.symm
  have hStep1 : scrambledTwin3Graph.next ⟨0, by omega⟩ (iso.mapAction ⟨1, by omega⟩) =
      some (iso.mapState ⟨2, by omega⟩) := by
    have hN := iso.preserveNext ⟨1, by omega⟩ ⟨1, by omega⟩
    rw [hS1] at hN
    exact hN
  have hS2NeS1 : iso.mapState ⟨2, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro hEq
    have hBack := congrArg iso.invState (Eq.trans hEq hS1.symm)
    rw [iso.leftInvState, iso.leftInvState] at hBack
    cases hBack
  have hA1 : iso.mapAction ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    cases hAct : iso.mapAction ⟨1, by omega⟩ with
    | mk av ha =>
      match av, ha with
      | 0, _ =>
        rw [hAct] at hStep1
        simp [scrambledTwin3Graph] at hStep1
        exact False.elim (hS2NeS1 hStep1.symm)
      | 1, _ =>
        rw [hAct] at hStep1
        simp [scrambledTwin3Graph] at hStep1
        exact False.elim (hS2NeS1 hStep1.symm)
      | 2, _ => rfl
  have hS2 : iso.mapState ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
    rw [hA1] at hStep1
    simp [scrambledTwin3Graph] at hStep1
    exact hStep1.symm
  have hStep2 : scrambledTwin3Graph.next ⟨3, by omega⟩ (iso.mapAction ⟨2, by omega⟩) =
      some ⟨1, by omega⟩ := by
    have hN := iso.preserveNext ⟨2, by omega⟩ ⟨2, by omega⟩
    rw [hS2] at hN
    have hRhs : ((chain3.graph.next ⟨2, by omega⟩ ⟨2, by omega⟩).map iso.mapState) =
        some (iso.mapState ⟨3, by omega⟩) := rfl
    rw [hRhs, hS3] at hN
    exact hN
  have hA2 : iso.mapAction ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    cases hAct : iso.mapAction ⟨2, by omega⟩ with
    | mk av ha =>
      match av, ha with
      | 0, _ => rfl
      | 1, _ =>
        rw [hAct] at hStep2
        unfold scrambledTwin3Graph at hStep2
        simp only at hStep2
        injection hStep2 with hEq
        have hV := congrArg Fin.val hEq
        dsimp only at hV
        omega
      | 2, _ =>
        rw [hAct] at hStep2
        unfold scrambledTwin3Graph at hStep2
        simp only at hStep2
        injection hStep2 with hEq
        have hV := congrArg Fin.val hEq
        dsimp only at hV
        omega
  exact ⟨hS0, hS1, hS2, hS3, hA0, hA1, hA2⟩

/-!
## 6. Headline Theorem: Sound & Complete Autonomous Isomorphism Discovery
-/

/-- **Theorem (`autonomous_isomorphism_discovery_sound_and_complete`)**:
    1. *Soundness & Solution Transport*: Whenever `discoverFiniteIso W1 W2` returns
       `some (fS, invS, fA, invA)`, the candidate satisfies `checkFiniteIso = true`,
       constructively produces `iso : ConceptWorldIso W1 W2` and a meta-level
       `Solution (isoDiscoveryProblem W1 W2).toProblem` of length `n + m`, and for every
       verified `sol1 : Solution W1.toProblem`, `transferSolution iso sol1` is a valid plan
       for `W2` with identical step length and identical `detExecCost`.
    2. *Completeness & Scale-Invariant Equivalence*: For every finite `n, m` and all
       `W1 W2 : DetProblem (Fin n) (Fin m)`, `discoverFiniteIso W1 W2 = none` if and only if
       `¬ Nonempty (ConceptWorldIso W1 W2)`, and solving the meta-level `isoDiscoveryProblem W1 W2`
       is constructively equivalent to possessing a `ConceptWorldIso W1 W2`.
    3. *Concrete Zero-Hint Scrambled-Twin Discovery*: On `chain3` (`n = 4, m = 3`) and its
       derangement twin `scrambledTwin3` (zero mapping hints provided), `discoverFiniteIso`
       computably discovers `some (fS, invS, fA, invA)`, recovers the exact hidden state and
       action bijections, yields a 7-step meta-level `Solution (isoDiscoveryProblem chain3 scrambledTwin3).toProblem`,
       and transports `chainCanonicalSolution 3` to solve `scrambledTwin3` in 3 steps at cost 3.
    4. *Concrete Broken-World Fail-Closed Rejection*: On `brokenTwin3` (final unlock operator
       rewired to a self-loop), `discoverFiniteIso chain3 brokenTwin3 = none`,
       `¬ Nonempty (ConceptWorldIso chain3 brokenTwin3)`, and
       `¬ Nonempty (Solution (isoDiscoveryProblem chain3 brokenTwin3).toProblem)`. -/
theorem autonomous_isomorphism_discovery_sound_and_complete :
    (∀ {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
      (fS invS : Fin n → Fin n) (fA invA : Fin m → Fin m),
      discoverFiniteIso W1 W2 = some (fS, invS, fA, invA) →
      ∃ (hCheck : checkFiniteIso W1 W2 fS invS fA invA = true),
        let iso := buildIsoOfChecked W1 W2 fS invS fA invA hCheck
        (solutionOfIso iso).path.length = n + m ∧
        ∀ (sol1 : Solution W1.toProblem),
          let sol2 := transferSolution iso sol1
          isValidPlan W2 sol2.path.actions = true ∧
          sol2.path.length = sol1.path.length ∧
          detExecCost W2.graph W2.current sol2.path.actions =
            detExecCost W1.graph W1.current sol1.path.actions) ∧
    (∀ {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m)),
      (discoverFiniteIso W1 W2 = none ↔ ¬ Nonempty (ConceptWorldIso W1 W2)) ∧
      (Nonempty (Solution (isoDiscoveryProblem W1 W2).toProblem) ↔
        Nonempty (ConceptWorldIso W1 W2))) ∧
    (∃ (fS invS : Fin 4 → Fin 4) (fA invA : Fin 3 → Fin 3)
        (hCheck : checkFiniteIso chain3 scrambledTwin3 fS invS fA invA = true),
      discoverFiniteIso chain3 scrambledTwin3 = some (fS, invS, fA, invA) ∧
      fS ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧
      fS ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
      fS ⟨2, by omega⟩ = ⟨3, by omega⟩ ∧
      fS ⟨3, by omega⟩ = ⟨1, by omega⟩ ∧
      fA ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      fA ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
      fA ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
      let iso := buildIsoOfChecked chain3 scrambledTwin3 fS invS fA invA hCheck
      let metaSol := solutionOfIso iso
      let sol2 := transferSolution (isoOfSearchSolution metaSol) (chainCanonicalSolution 3)
      metaSol.path.length = 7 ∧
      isValidPlan scrambledTwin3 sol2.path.actions = true ∧
      sol2.path.length = 3 ∧
      detExecCost scrambledTwin3.graph scrambledTwin3.current sol2.path.actions = 3) ∧
    (discoverFiniteIso chain3 brokenTwin3 = none ∧
      ¬ Nonempty (ConceptWorldIso chain3 brokenTwin3) ∧
      ¬ Nonempty (Solution (isoDiscoveryProblem chain3 brokenTwin3).toProblem)) := by
  have hSound : ∀ {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m))
      (fS invS : Fin n → Fin n) (fA invA : Fin m → Fin m),
      discoverFiniteIso W1 W2 = some (fS, invS, fA, invA) →
      ∃ (hCheck : checkFiniteIso W1 W2 fS invS fA invA = true),
        let iso := buildIsoOfChecked W1 W2 fS invS fA invA hCheck
        (solutionOfIso iso).path.length = n + m ∧
        ∀ (sol1 : Solution W1.toProblem),
          let sol2 := transferSolution iso sol1
          isValidPlan W2 sol2.path.actions = true ∧
          sol2.path.length = sol1.path.length ∧
          detExecCost W2.graph W2.current sol2.path.actions =
            detExecCost W1.graph W1.current sol1.path.actions := by
    intro n m W1 W2 fS invS fA invA hDisc
    have hCheck := discoverFiniteIso_sound W1 W2 fS invS fA invA hDisc
    refine ⟨hCheck, ?_⟩
    dsimp only
    refine ⟨solutionOfIso_length (buildIsoOfChecked W1 W2 fS invS fA invA hCheck), ?_⟩
    intro sol1
    have hTrans := schema_isomorphic_concept_world_transfer.1
      (buildIsoOfChecked W1 W2 fS invS fA invA hCheck) sol1
    rcases hTrans with ⟨_, hLen, _, hCost, hExec, hGoal⟩
    have hValid : isValidPlan W2
        (transferSolution (buildIsoOfChecked W1 W2 fS invS fA invA hCheck) sol1).path.actions = true := by
      unfold isValidPlan
      rw [hExec]
      exact hGoal
    exact ⟨hValid, hLen, hCost⟩
  have hBi : ∀ {n m : Nat} (W1 W2 : DetProblem (Fin n) (Fin m)),
      (discoverFiniteIso W1 W2 = none ↔ ¬ Nonempty (ConceptWorldIso W1 W2)) ∧
      (Nonempty (Solution (isoDiscoveryProblem W1 W2).toProblem) ↔
        Nonempty (ConceptWorldIso W1 W2)) := by
    intro n m W1 W2
    refine ⟨⟨discoverFiniteIso_complete W1 W2, discoverFiniteIso_eq_none_of_not_nonempty W1 W2⟩, ?_⟩
    exact ⟨fun ⟨sol⟩ => ⟨isoOfSearchSolution sol⟩, fun ⟨iso⟩ => ⟨solutionOfIso iso⟩⟩
  refine ⟨hSound, hBi, ?_, ?_⟩
  · cases hDisc : discoverFiniteIso chain3 scrambledTwin3 with
    | none =>
      have hSome := discover_chain3_scrambledTwin3_isSome
      rw [hDisc] at hSome
      cases hSome
    | some quad =>
      rcases quad with ⟨fS, invS, fA, invA⟩
      obtain ⟨hCheck, hMetaLen, _⟩ := hSound chain3 scrambledTwin3 fS invS fA invA hDisc
      let iso := buildIsoOfChecked chain3 scrambledTwin3 fS invS fA invA hCheck
      let metaSol := solutionOfIso iso
      let isoFromMeta := isoOfSearchSolution metaSol
      have hMaps := scrambledTwin3_unique_mappings iso
      rcases hMaps with ⟨hS0, hS1, hS2, hS3, hA0, hA1, hA2⟩
      have hTrans := schema_isomorphic_concept_world_transfer.1 isoFromMeta (chainCanonicalSolution 3)
      rcases hTrans with ⟨_, hLen, _, hCost, hExec, hGoal⟩
      have hValid : isValidPlan scrambledTwin3
          (transferSolution isoFromMeta (chainCanonicalSolution 3)).path.actions = true := by
        unfold isValidPlan
        rw [hExec]
        exact hGoal
      have hSrcLen : (chainCanonicalSolution 3).path.length = 3 := by
        have hTwin := schema_isomorphic_concept_world_transfer.2.1 3 (by omega)
        have hIsoLen := (schema_isomorphic_concept_world_transfer.1
          (chainTwinIso 3) (chainCanonicalSolution 3)).2.1
        rw [← hIsoLen]
        exact hTwin.2.2.1
      have hSrcCost : detExecCost chain3.graph chain3.current (chainCanonicalSolution 3).path.actions = 3 := by
        have hTwin := schema_isomorphic_concept_world_transfer.2.1 3 (by omega)
        have hIsoCost := (schema_isomorphic_concept_world_transfer.1
          (chainTwinIso 3) (chainCanonicalSolution 3)).2.2.2.1
        show detExecCost (parametricChainWorld 3).graph (parametricChainWorld 3).current
          (chainCanonicalSolution 3).path.actions = 3
        rw [← hIsoCost]
        exact hTwin.2.2.2.1
      refine ⟨fS, invS, fA, invA, hCheck, rfl, hS0, hS1, hS2, hS3, hA0, hA1, hA2, hMetaLen, hValid, ?_, ?_⟩
      · exact Eq.trans hLen hSrcLen
      · exact Eq.trans hCost hSrcCost
  · have hNotIso : ¬ Nonempty (ConceptWorldIso chain3 brokenTwin3) :=
      discoverFiniteIso_complete chain3 brokenTwin3 discover_chain3_brokenTwin3_eq_none
    have hNotSol : ¬ Nonempty (Solution (isoDiscoveryProblem chain3 brokenTwin3).toProblem) := by
      rintro ⟨sol⟩
      exact hNotIso ⟨isoOfSearchSolution sol⟩
    exact ⟨discover_chain3_brokenTwin3_eq_none, hNotIso, hNotSol⟩

end Link
