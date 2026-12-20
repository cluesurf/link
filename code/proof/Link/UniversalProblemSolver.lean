import Link.NoisySensorRecovery
import Link.ResetFreeHomingProbe
import Link.RawStreamFactDiscovery
import Link.AutonomousIsomorphismDiscovery

/-!
# Link.UniversalProblemSolver: Scale-Invariant Universal Solver & Recursive Self-Specialization

This module closes Link Theory's unifying centerpiece: ONE single domain-agnostic,
fuel-metered breadth-first search engine (`universalBfsSearch`) taking ONLY an action
list `actions : List A`, a deterministic problem `P : DetProblem S A`, and an integer
expansion budget `fuel : Nat` — with zero built-in knowledge of sensors, beliefs, channel
masks, bijections, or bytecode programs — solves problems across all five scales of Link
Theory AND solves the meta-level problem of compiling its own compact specialized solver
(`specializationMetaProblem`).

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero
classical choice, and zero custom postulates.

Scope:
- Defines `universalBfsSearch`, a single domain-agnostic fuel-metered breadth-first
  search over any `DetProblem S A` requiring no typeclass constraints on `S` or `A`.
- Defines `specializationMetaProblem`, framing bounded-description-length program
  specialization over a finite candidate bytecode pool `candidates : List (SolverProgram m)`
  directly as a standard `DetProblem (Option (SolverProgram m)) (Fin candidates.length)`
  whose `graph.cost` records `programBits candidates[idx]` and whose `desired` predicate
  enforces the sealed exact-capability and `programBits ≤ B.maxDescriptionBits` verifier
  (note: unweighted `universalBfsSearch` enforces the `B.maxDescriptionBits` bound through
  `desired`, whereas the companion TypeScript Dijkstra engine `solveUniversalProblem`
  additionally minimizes `cost = descriptionBits` across multiple valid candidates).
- Proves the four-part headline theorem
  `Link.universal_solver_self_specializes_across_every_scale`:
  1. *General Soundness Across Every `DetProblem`*: For any types `S A`, any action list
     `actions`, any `P : DetProblem S A`, any `fuel`, and any returned plan `acts`,
     `universalBfsSearch actions P fuel = some acts → isValidPlan P acts = true`.
  2. *Five-Scale Universality*: The exact same `universalBfsSearch` solves concrete
     witnesses across all five scales:
     (a) object-level planning (`chain3`),
     (b) sensor-level bounded-glitch recovery (`noisyRecoveryProblem` on a 1-bit glitch
         over 3-bit repetition codewords),
     (c) belief-level reset-free viable homing (`vialHomingProblem`),
     (d) feature-abstraction discovery (`featureMaskProblem 3 xorMaskGoal`), and
     (e) structural-analogy discovery (`isoDiscoveryProblem chain3 scrambledTwin3`,
         recovering the exact 7-step derangement correspondence with zero hints).
  3. *Recursive Self-Specialization Under Tight Budget*: For every `m ≥ 4` and hidden
     `secretShift : Fin m`, running the exact same `universalBfsSearch` on
     `specializationMetaProblem` over `[.lookup (memorizedShiftTable m secretShift), .emit secretShift]`
     under tight budget `B_tight = ⟨1, 1, 2 + natBitWidth m⟩` returns `some [⟨1, _⟩]`,
     compiling `.emit secretShift` (strictly rejecting the bloated lookup table) with
     `(m - 1) / (m - 1)` capability under `B_tight` while the lookup table scores
     `0 / (m - 1)` for every fuel setting.
  4. *Fail-Closed Specialization Negative Control*: When the candidate pool contains only
     over-budget candidates (`[.lookup (memorizedShiftTable m secretShift)]` under tight
     `B_tight`), `universalBfsSearch` returns `none` for every `fuel : Nat`, refusing to
     install any unverified or over-budget specializer.

Does not prove:
- Unbounded program synthesis in polynomial time: self-specialization searches over
  explicit discrete candidate program spaces bounded by Levin
  `DL(p*) ≤ log_2(B / t(p*)) - 1` and requires incremental curricula for deep program
  leaps beyond the supplied candidate pool.
- Bypassing Rice/Gödel `∀ B` incompleteness from `Link.RecursiveKernel` or adversarial
  determinism lower bounds from `Link.GameAndPolicy`.
- Polynomial-time worst-case complexity on arbitrary unlabeled symmetric graphs or
  unfactored high-branching problems without compression or subgoal decomposition.
- Stochastic or continuous real-valued problem spaces outside Link Theory's strictly
  discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Domain-Agnostic Fuel-Metered Universal Breadth-First Search
-/

/-- Deterministically expand one frontier entry `(s, revActs)` across every admissible
    action in `actions`, prepending each taken action onto `revActs`. -/
def expandFrontierNode {S A : Type} (G : DetGraph S A) (s : S) (revActs : List A) :
    List A → List (S × List A)
  | [] => []
  | a :: rest =>
    match G.next s a with
    | none => expandFrontierNode G s revActs rest
    | some s' => (s', a :: revActs) :: expandFrontierNode G s revActs rest

/-- Fuel-metered breadth-first frontier loop over `(state, reversedActions)`. -/
def universalBfsLoop {S A : Type} (actions : List A) (P : DetProblem S A) :
    Nat → List (S × List A) → Option (List A)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, (s, revActs) :: rest =>
    if P.desired s then
      some revActs.reverse
    else
      universalBfsLoop actions P fuel (rest ++ expandFrontierNode P.graph s revActs actions)

/-- ONE single domain-agnostic, fuel-metered breadth-first search engine operating on ANY
    Link Theory `DetProblem S A`. Has zero built-in knowledge of sensors, beliefs, masks,
    bijections, or programs: takes only `actions`, `P`, and `fuel`. -/
def universalBfsSearch {S A : Type} (actions : List A) (P : DetProblem S A) (fuel : Nat) :
    Option (List A) :=
  universalBfsLoop actions P fuel [(P.current, [])]

private theorem execActions_append_single {S A : Type} (G : DetGraph S A) :
    ∀ (l : List A) (s0 s : S) (a : A),
      execActions G s0 l = some s →
      execActions G s0 (l ++ [a]) = G.next s a
  | [], s0, s, a, h => by
    simp only [execActions] at h
    injection h with hEq
    subst hEq
    simp only [List.nil_append, execActions]
    cases G.next s0 a with
    | none => rfl
    | some s' => rfl
  | b :: rest, s0, s, a, h => by
    simp only [execActions] at h
    cases hNext : G.next s0 b with
    | none =>
      rw [hNext] at h
      cases h
    | some s1 =>
      rw [hNext] at h
      simp only [List.cons_append, execActions, hNext]
      exact execActions_append_single G rest s1 s a h

private theorem expandFrontierNode_sound {S A : Type} (G : DetGraph S A)
    (s0 s : S) (revActs : List A)
    (hExec : execActions G s0 revActs.reverse = some s) :
    ∀ (actions : List A) (entry : S × List A),
      entry ∈ expandFrontierNode G s revActs actions →
      execActions G s0 entry.2.reverse = some entry.1
  | [], _, hMem => by cases hMem
  | a :: rest, entry, hMem => by
    unfold expandFrontierNode at hMem
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at hMem
      exact expandFrontierNode_sound G s0 s revActs hExec rest entry hMem
    | some s' =>
      rw [hNext] at hMem
      rcases List.mem_cons.1 hMem with rfl | hInRest
      · simp only [List.reverse_cons]
        rw [execActions_append_single G revActs.reverse s0 s a hExec]
        exact hNext
      · exact expandFrontierNode_sound G s0 s revActs hExec rest entry hInRest

private theorem universalBfsLoop_sound {S A : Type} (actions : List A) (P : DetProblem S A) :
    ∀ (fuel : Nat) (queue : List (S × List A)) (acts : List A),
      (∀ entry ∈ queue, execActions P.graph P.current entry.2.reverse = some entry.1) →
      universalBfsLoop actions P fuel queue = some acts →
      isValidPlan P acts = true
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | fuel + 1, (s, revActs) :: rest, acts, hInv, hLoop => by
    unfold universalBfsLoop at hLoop
    cases hDes : P.desired s with
    | true =>
      simp only [hDes, ↓reduceIte] at hLoop
      injection hLoop with hActs
      subst hActs
      have hHead : execActions P.graph P.current revActs.reverse = some s :=
        hInv (s, revActs) (List.mem_cons_self)
      unfold isValidPlan
      rw [hHead]
      exact hDes
    | false =>
      simp only [hDes, Bool.false_eq_true, ↓reduceIte] at hLoop
      have hHead : execActions P.graph P.current revActs.reverse = some s :=
        hInv (s, revActs) (List.mem_cons_self)
      apply universalBfsLoop_sound actions P fuel
        (rest ++ expandFrontierNode P.graph s revActs actions) acts _ hLoop
      intro entry hMem
      rcases List.mem_append.1 hMem with hInRest | hInExp
      · exact hInv entry (List.mem_cons_of_mem _ hInRest)
      · exact expandFrontierNode_sound P.graph P.current s revActs hHead actions entry hInExp

private theorem universalBfsSearch_sound {S A : Type} (actions : List A) (P : DetProblem S A)
    (fuel : Nat) (acts : List A)
    (hSearch : universalBfsSearch actions P fuel = some acts) :
    isValidPlan P acts = true := by
  apply universalBfsLoop_sound actions P fuel [(P.current, [])] acts _ hSearch
  intro entry hMem
  rcases List.mem_cons.1 hMem with rfl | hNil
  · rfl
  · cases hNil

/-!
## 2. Five-Scale Concrete Witnesses Solved by `universalBfsSearch`
-/

/-- Canonical action list for `isoDiscoveryProblem chain3 scrambledTwin3`. -/
def isoActions3 : List (IsoSearchMove 4 3) :=
  (List.finRange 4).map IsoSearchMove.assignState ++
  (List.finRange 3).map IsoSearchMove.assignAction

/-- Canonical 7-step isomorphism-discovery plan for `chain3 → scrambledTwin3`. -/
def expectedIsoPlan3 : List (IsoSearchMove 4 3) :=
  [ .assignState ⟨2, by decide⟩,
    .assignState ⟨0, by decide⟩,
    .assignState ⟨3, by decide⟩,
    .assignState ⟨1, by decide⟩,
    .assignAction ⟨1, by decide⟩,
    .assignAction ⟨2, by decide⟩,
    .assignAction ⟨0, by decide⟩ ]

private theorem universal_solves_object_chain3 :
    universalBfsSearch (List.finRange 3) chain3 32 =
      some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
  rfl

private theorem universal_solves_sensor_recovery :
    universalBfsSearch [0, 1, 2]
      (noisyRecoveryProblem [(0, repCodewordZero), (1, repCodewordOne)] [true, false, false]) 8 =
      some [0] := by
  rfl

private theorem universal_solves_belief_homing :
    universalBfsSearch [.dipIndicator, .addBase, .addAcid] vialHomingProblem 8 =
      some [.dipIndicator] := by
  rfl

private theorem universal_solves_feature_discovery :
    universalBfsSearch (List.finRange 3) (featureMaskProblem 3 xorMaskGoal) 16 =
      some [⟨0, by decide⟩, ⟨1, by decide⟩] := by
  rfl

private theorem universal_solves_iso_discovery :
    universalBfsSearch isoActions3 (isoDiscoveryProblem chain3 scrambledTwin3) 16 =
      some expectedIsoPlan3 := by
  rfl

/-!
## 3. Meta-Level Self-Specialization `DetProblem` & Fail-Closed Control
-/

/-- Meta-level `DetProblem` for recursive self-specialization over a finite candidate
    bytecode pool `candidates : List (SolverProgram m)` under tight resource budget `B`:
    - `current`: `none` (unspecialized).
    - `next none i`: installs `some candidates[i]` (cost = `programBits candidates[i]`).
    - `desired (some prog)`: sealed verifier checking BOTH `programBits prog ≤ B.maxDescriptionBits`
      AND full `(m - 1) / (m - 1)` capability of `vmToBoundedSolver prog 1` on
      `unseenShiftFamily m hmPos secretShift`. -/
def specializationMetaProblem (m : Nat) (hmPos : 0 < m) (secretShift : Fin m)
    (candidates : List (SolverProgram m)) (B : ResourceBudget) :
    DetProblem (Option (SolverProgram m)) (Fin candidates.length) where
  graph := {
    next := fun st idx =>
      match st with
      | none => some (some candidates[idx])
      | some _ => none
    cost := fun _ idx => programBits candidates[idx]
  }
  current := none
  desired := fun st =>
    match st with
    | none => false
    | some prog =>
      decide (programBits prog ≤ B.maxDescriptionBits ∧
        capabilityCount (vmToBoundedSolver prog 1) B (unseenShiftFamily m hmPos secretShift) = m - 1)

private theorem table_prog_scores_zero_under_tight_budget (m : Nat) (hm : 4 ≤ m)
    (secretShift : Fin m) (fuel : Nat) :
    let hmPos : 0 < m := by omega
    let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
    let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
    capabilityCount (vmToBoundedSolver tableProg fuel) BTight
      (unseenShiftFamily m hmPos secretShift) = 0 := by
  have hmPos : 0 < m := by omega
  have hSep := machine_metered_solver_soundness_and_dl_separation.2 m hm secretShift
  dsimp only at hSep ⊢
  rcases hSep with ⟨hCompactBits, _, hBitsLt, _, _, _⟩
  have hTableOver : ¬ (programBits (.lookup (memorizedShiftTable m secretShift)) ≤ 2 + natBitWidth m) := by
    rw [← hCompactBits]
    omega
  unfold capabilityCount
  have hAllFalse :
      ∀ P ∈ unseenShiftFamily m hmPos secretShift,
        solvesWithinBudgetBool
          (vmToBoundedSolver (.lookup (memorizedShiftTable m secretShift)) fuel)
          ⟨1, 1, 2 + natBitWidth m⟩ P = false := by
    intro P _
    cases hV : solvesWithinBudgetBool
        (vmToBoundedSolver (.lookup (memorizedShiftTable m secretShift)) fuel)
        ⟨1, 1, 2 + natBitWidth m⟩ P with
    | false => rfl
    | true =>
      have hSol := (solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV
      exact absurd hSol.1 hTableOver
  have hFilterNil :
      ∀ (L : List (DetProblem (Fin m) (Fin m))) (p : DetProblem (Fin m) (Fin m) → Bool),
        (∀ x ∈ L, p x = false) → (L.filter p).length = 0 := by
    intro L p hF
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx : p x = false := hF x (by simp)
      simp only [List.filter_cons, hx]
      exact ih (fun y hy => hF y (by simp [hy]))
  exact hFilterNil _ _ hAllFalse

private theorem universal_self_specializes_tight_budget (m : Nat) (hm : 4 ≤ m)
    (secretShift : Fin m) :
    let hmPos : 0 < m := by omega
    let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
    let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
    let compactProg : SolverProgram m := .emit secretShift
    let candidates : List (SolverProgram m) := [tableProg, compactProg]
    let metaProb := specializationMetaProblem m hmPos secretShift candidates BTight
    universalBfsSearch (List.finRange 2) metaProb 4 = some [⟨1, by decide⟩] ∧
    execActions metaProb.graph metaProb.current [⟨1, by simp [candidates]⟩] = some (some compactProg) ∧
    metaProb.desired (some tableProg) = false ∧
    metaProb.desired (some compactProg) = true ∧
    capabilityCount (vmToBoundedSolver compactProg 1) BTight (unseenShiftFamily m hmPos secretShift) = m - 1 ∧
    (∀ fuelTable : Nat,
      capabilityCount (vmToBoundedSolver tableProg fuelTable) BTight
        (unseenShiftFamily m hmPos secretShift) = 0) := by
  have hmPos : 0 < m := by omega
  have hSep := machine_metered_solver_soundness_and_dl_separation.2 m hm secretShift
  dsimp only at hSep ⊢
  rcases hSep with ⟨hCompactBits, _, hBitsLt, hCompactCap, _, _⟩
  let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
  let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
  let compactProg : SolverProgram m := .emit secretShift
  let candidates : List (SolverProgram m) := [tableProg, compactProg]
  let metaProb := specializationMetaProblem m hmPos secretShift candidates BTight
  have hTableOver : ¬ (programBits tableProg ≤ 2 + natBitWidth m) := by
    dsimp only [tableProg]
    rw [← hCompactBits]
    exact Nat.not_le_of_gt hBitsLt
  have hDesTable : metaProb.desired (some tableProg) = false := by
    show decide (programBits tableProg ≤ 2 + natBitWidth m ∧
      capabilityCount (vmToBoundedSolver tableProg 1) BTight
        (unseenShiftFamily m hmPos secretShift) = m - 1) = false
    exact decide_eq_false (fun hAnd => hTableOver hAnd.1)
  have hDesCompact : metaProb.desired (some compactProg) = true := by
    show decide (programBits compactProg ≤ 2 + natBitWidth m ∧
      capabilityCount (vmToBoundedSolver compactProg 1) BTight
        (unseenShiftFamily m hmPos secretShift) = m - 1) = true
    exact decide_eq_true ⟨by rw [hCompactBits]; exact Nat.le_refl _, hCompactCap⟩
  have hSearch : universalBfsSearch (List.finRange 2) metaProb 4 = some [⟨1, by simp⟩] := by
    unfold universalBfsSearch
    let idx0 : Fin candidates.length := ⟨0, by simp [candidates]⟩
    let idx1 : Fin candidates.length := ⟨1, by simp [candidates]⟩
    have hRange2 : (List.finRange candidates.length) = [idx0, idx1] := rfl
    change universalBfsLoop (List.finRange candidates.length) metaProb 4 [(none, [])] = some [idx1]
    rw [hRange2]
    unfold universalBfsLoop
    simp only [List.nil_append, expandFrontierNode]
    change universalBfsLoop [idx0, idx1] metaProb 3
      [(some tableProg, [idx0]), (some compactProg, [idx1])] = some [idx1]
    unfold universalBfsLoop
    simp only [hDesTable, Bool.false_eq_true, ↓reduceIte, expandFrontierNode]
    change universalBfsLoop [idx0, idx1] metaProb 2 [(some compactProg, [idx1])] = some [idx1]
    unfold universalBfsLoop
    simp only [hDesCompact, ↓reduceIte]
    rfl
  refine ⟨hSearch, rfl, hDesTable, hDesCompact, hCompactCap, ?_⟩
  intro fuelTable
  exact table_prog_scores_zero_under_tight_budget m hm secretShift fuelTable

private theorem universal_self_specialization_fail_closed (m : Nat) (hm : 4 ≤ m)
    (secretShift : Fin m) (fuel : Nat) :
    let hmPos : 0 < m := by omega
    let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
    let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
    let badMetaProb := specializationMetaProblem m hmPos secretShift [tableProg] BTight
    universalBfsSearch (List.finRange 1) badMetaProb fuel = none := by
  have hmPos : 0 < m := by omega
  have hSep := machine_metered_solver_soundness_and_dl_separation.2 m hm secretShift
  dsimp only at hSep ⊢
  rcases hSep with ⟨hCompactBits, _, hBitsLt, _, _, _⟩
  let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
  let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
  let badCandidates : List (SolverProgram m) := [tableProg]
  let badMetaProb := specializationMetaProblem m hmPos secretShift badCandidates BTight
  have hTableOver : ¬ (programBits tableProg ≤ 2 + natBitWidth m) := by
    dsimp only [tableProg]
    rw [← hCompactBits]
    exact Nat.not_le_of_gt hBitsLt
  have hDesTable : badMetaProb.desired (some tableProg) = false := by
    show decide (programBits tableProg ≤ 2 + natBitWidth m ∧
      capabilityCount (vmToBoundedSolver tableProg 1) BTight
        (unseenShiftFamily m hmPos secretShift) = m - 1) = false
    exact decide_eq_false (fun hAnd => hTableOver hAnd.1)
  let idx0 : Fin badCandidates.length := ⟨0, by simp [badCandidates]⟩
  have hRange1 : (List.finRange badCandidates.length) = [idx0] := rfl
  unfold universalBfsSearch
  change universalBfsLoop (List.finRange badCandidates.length) badMetaProb fuel [(none, [])] = none
  rw [hRange1]
  cases fuel with
  | zero => rfl
  | succ f1 =>
    unfold universalBfsLoop
    simp only [List.nil_append, expandFrontierNode]
    change universalBfsLoop [idx0] badMetaProb f1 [(some tableProg, [idx0])] = none
    cases f1 with
    | zero => rfl
    | succ f2 =>
      unfold universalBfsLoop
      simp only [hDesTable, Bool.false_eq_true, ↓reduceIte, expandFrontierNode]
      change universalBfsLoop [idx0] badMetaProb f2 [] = none
      cases f2 <;> rfl

/-!
## 4. Headline Theorem (`Link.universal_solver_self_specializes_across_every_scale`)
-/

/-- **Theorem 25 (`universal_solver_self_specializes_across_every_scale`)**:
    1. *General Soundness Across Every `DetProblem`*: For any types `S A`, any action list
       `actions`, any `P : DetProblem S A`, any `fuel : Nat`, and any plan `acts : List A`,
       `universalBfsSearch actions P fuel = some acts → isValidPlan P acts = true`.
    2. *Five-Scale Universality (ONE Single Solver Closes All Five Scales)*: The exact same
       domain-agnostic `universalBfsSearch` solves concrete witnesses at the object scale
       (`chain3`), sensor scale (`noisyRecoveryProblem` on a 1-bit glitch over 3-bit
       repetition codewords), belief scale (`vialHomingProblem`), feature-abstraction scale
       (`featureMaskProblem 3 xorMaskGoal`), and structural-analogy scale
       (`isoDiscoveryProblem chain3 scrambledTwin3`), with verified `isValidPlan = true`
       on every scale.
    3. *Recursive Self-Specialization Collapses Complexity Under Tight Budget*: For every
       `m ≥ 4` and hidden `secretShift : Fin m`, running the exact same `universalBfsSearch`
       on `specializationMetaProblem` over `[.lookup (memorizedShiftTable m secretShift), .emit secretShift]`
       under tight `B_tight = ⟨1, 1, 2 + natBitWidth m⟩` returns `some [⟨1, _⟩]`, compiling
       `.emit secretShift` (rejecting the bloated lookup table) whose `vmToBoundedSolver`
       solves `(m - 1) / (m - 1)` under `B_tight` while the lookup candidate scores
       `0 / (m - 1)` for every fuel setting.
    4. *Fail-Closed Specialization Negative Control*: When only invalid/over-budget
       candidates (`[.lookup (memorizedShiftTable m secretShift)]`) are provided under tight
       `B_tight`, `universalBfsSearch` returns `none` for every `fuel : Nat`. -/
theorem universal_solver_self_specializes_across_every_scale :
    (∀ {S A : Type} (actions : List A) (P : DetProblem S A) (fuel : Nat) (acts : List A),
      universalBfsSearch actions P fuel = some acts → isValidPlan P acts = true) ∧
    ((universalBfsSearch (List.finRange 3) chain3 32 =
        some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ∧
      isValidPlan chain3 [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] = true) ∧
     (universalBfsSearch [0, 1, 2]
        (noisyRecoveryProblem [(0, repCodewordZero), (1, repCodewordOne)] [true, false, false]) 8 =
        some [0] ∧
      isValidPlan
        (noisyRecoveryProblem [(0, repCodewordZero), (1, repCodewordOne)] [true, false, false])
        [0] = true) ∧
     (universalBfsSearch [.dipIndicator, .addBase, .addAcid] vialHomingProblem 8 =
        some [.dipIndicator] ∧
      isValidPlan vialHomingProblem [.dipIndicator] = true) ∧
     (universalBfsSearch (List.finRange 3) (featureMaskProblem 3 xorMaskGoal) 16 =
        some [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
      isValidPlan (featureMaskProblem 3 xorMaskGoal) [⟨0, by decide⟩, ⟨1, by decide⟩] = true) ∧
     (universalBfsSearch isoActions3 (isoDiscoveryProblem chain3 scrambledTwin3) 16 =
        some expectedIsoPlan3 ∧
      isValidPlan (isoDiscoveryProblem chain3 scrambledTwin3) expectedIsoPlan3 = true)) ∧
    (∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m),
      let hmPos : 0 < m := by omega
      let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
      let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
      let compactProg : SolverProgram m := .emit secretShift
      let candidates : List (SolverProgram m) := [tableProg, compactProg]
      let metaProb := specializationMetaProblem m hmPos secretShift candidates BTight
      universalBfsSearch (List.finRange 2) metaProb 4 = some [⟨1, by decide⟩] ∧
      execActions metaProb.graph metaProb.current [⟨1, by simp [candidates]⟩] = some (some compactProg) ∧
      metaProb.desired (some tableProg) = false ∧
      metaProb.desired (some compactProg) = true ∧
      capabilityCount (vmToBoundedSolver compactProg 1) BTight
        (unseenShiftFamily m hmPos secretShift) = m - 1 ∧
      (∀ fuelTable : Nat,
        capabilityCount (vmToBoundedSolver tableProg fuelTable) BTight
          (unseenShiftFamily m hmPos secretShift) = 0)) ∧
    (∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m) (fuel : Nat),
      let hmPos : 0 < m := by omega
      let BTight : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
      let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
      let badMetaProb := specializationMetaProblem m hmPos secretShift [tableProg] BTight
      universalBfsSearch (List.finRange 1) badMetaProb fuel = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S A actions P fuel acts hSearch
    exact universalBfsSearch_sound actions P fuel acts hSearch
  · refine ⟨⟨universal_solves_object_chain3,
             universalBfsSearch_sound _ _ _ _ universal_solves_object_chain3⟩,
            ⟨universal_solves_sensor_recovery,
             universalBfsSearch_sound _ _ _ _ universal_solves_sensor_recovery⟩,
            ⟨universal_solves_belief_homing,
             universalBfsSearch_sound _ _ _ _ universal_solves_belief_homing⟩,
            ⟨universal_solves_feature_discovery,
             universalBfsSearch_sound _ _ _ _ universal_solves_feature_discovery⟩,
            ⟨universal_solves_iso_discovery,
             universalBfsSearch_sound _ _ _ _ universal_solves_iso_discovery⟩⟩
  · intro m hm secretShift
    exact universal_self_specializes_tight_budget m hm secretShift
  · intro m hm secretShift fuel
    exact universal_self_specialization_fail_closed m hm secretShift fuel

end Link
