import Link.UniversalProblemSolver

/-!
# Link.RecursiveSelfSpecialization: Compositional Specialist Synthesis & Curriculum Scaling

This module upgrades `Link.UniversalProblemSolver` from choosing inside a supplied finite
candidate list to genuinely synthesizing, composing, and promoting multi-stage specialized
solvers across an unbounded procedural curriculum with true prefix-free Elias-gamma
two-part Levin-MDL description-length accounting.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero
classical choice, and zero custom postulates.

Scope:
- Defines true prefix-free Elias-gamma bit-length `eliasGammaBits n := 2 * Nat.log2 (n + 1) + 1`
  (Kraft sum `1`), the compositional specialist program DSL `SpecialistExpr A` (`atom`, `seq`,
  `repeatN`, `call`), its total structurally recursive evaluator `evalSpecialist` over an
  evolving skill library `SkillLibrary A`, exact prefix-free call-site description length
  `specialistBits`, `.atom`-tagged flat sequence bit cost `flatBits actionBits len := len * (2 + actionBits)`
  (charging the same 2-bit AST tag plus `actionBits` per primitive action as `.atom`, where
  concrete `Fin d` action sets use `actionBits ≥ natBitWidth d`), conditional call-site
  compression gate `passesMdlCompression` (`DL(expr | lib) < flatBits`), and true two-part
  unconditional MDL cost `totalMdlBits := libraryBits + specialistBits` with gate
  `passesTwoPartMdlCompression` (`DL(lib) + DL(expr | lib) < flatBits`).
- Defines monotone skill promotion `promoteSkill` and proves `evalSpecialist` invariance
  under library extension (newly promoted skills never invalidate existing specialists).
- Defines the computable compositional synthesizer `synthesizeComposedSpecialist` generating
  candidates directly from library calls, atomic actions, counted repetitions, and
  two-skill sequential compositions, accepting the first candidate that evaluates to a
  verified `isValidPlan` solution within `maxBits`.
- Defines the unbounded procedural curriculum family `curriculumChainWorld d k` for any
  block size `d` and stage repetition `k`, proving:
  - both Stage 1 and Stage `k` have non-trivial problem gaps (`desired current = false`),
  - Stage 1 is genuinely discovered by the domain-agnostic universal solver
    `universalBfsSearch (List.finRange d) (curriculumChainWorld d 1) (d + 1) = some (blockPlan d)`,
  - promoting `blockPlan d` into `lib1` enables `synthesizeComposedSpecialist` to genuinely
    discover `.repeatN k (.call 0)` for every `d ≥ 2`, `k ≥ 2` with verified `isValidPlan = true`,
    exact execution cost `k * d`, strict conditional call-site compression for all `actionBits ≥ 1`,
    and strict two-part unconditional MDL compression for all `k ≥ 3`, `actionBits ≥ 2`,
  - promoting Stage 2's plan into `lib2 := promoteSkill lib1 acts2` enables multi-stage
    `.seq (.call 1) (.call 0)` composition inside `generateSpecialistCandidates` to solve
    `curriculumChainWorld d 3` at exact cost `3 * d`.
- Directly bridges the actual synthesizer candidate pool size against open-loop flat
  action-sequence enumeration: for all `d ≥ 2` and `k ≥ 2`,
  `(generateSpecialistCandidates (List.finRange d) lib1 k).length = d + k + 2` and
  `d ^ d + (generateSpecialistCandidates (List.finRange d) lib1 k).length < d ^ (k * d)`.
- Proves fail-closed negative controls: out-of-bounds calls return `none`, a redundant
  `1×` wrapper `.repeatN 1 (.call 0)` universally fails two-part MDL for every `d ≥ 1` and
  every `actionBits` (and fails conditional MDL at `flatLen = 1, actionBits = 2`), and
  dead-end unsolvable problems (`desired := fun _ => false`) return `none` for every
  action list, library, and budget.

Does not prove:
- Separation against closed-loop pruned graph search on `curriculumChainGraph` itself:
  `d ^ (k * d)` counts the open-loop flat action-sequence synthesis space, whereas
  closed-loop pruned `universalBfsSearch` on `curriculumChainGraph` expands only
  `k * d + 1` nodes because invalid transitions return `none`.
- Polynomial-time synthesis over arbitrary unstructured or non-modular problem families
  lacking reusable sub-blocks or hierarchical curricula.
- Automatic discovery of arbitrary Turing-complete control flow (loops with data-dependent
  branching or unbounded recursion) beyond the finite compositional `SpecialistExpr` DSL.
- Bypassing Rice/Gödel `∀ B` incompleteness from `Link.RecursiveKernel` or adversarial
  determinism lower bounds from `Link.GameAndPolicy`.
- Stochastic, continuous, or real-valued optimization outside Link Theory's strictly
  discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Prefix-Free Elias-Gamma Coding, Specialist DSL & Two-Part Levin-MDL Accounting
-/

/-- True prefix-free self-delimiting Elias-gamma bit-length for natural number `n`
    (encoding positive integer `n + 1 ≥ 1` with `Nat.log2 (n + 1)` leading zeros, a `1`
    delimiter, and `Nat.log2 (n + 1)` binary suffix bits; exact Kraft sum equals `1`). -/
def eliasGammaBits (n : Nat) : Nat :=
  2 * Nat.log2 (n + 1) + 1

/-- Compositional specialist program AST over primitive action type `A`, supporting
    atomic actions, sequential composition, counted repetition, and indexed calls into
    an evolving skill library. -/
inductive SpecialistExpr (A : Type) : Type where
  | atom (a : A)
  | seq (p q : SpecialistExpr A)
  | repeatN (k : Nat) (p : SpecialistExpr A)
  | call (idx : Nat)
  deriving DecidableEq

/-- Evolving library of promoted reusable action macros. -/
abbrev SkillLibrary (A : Type) : Type := List (List A)

/-- Append a newly discovered verified plan onto the sealed monotone skill library. -/
def promoteSkill {A : Type} (lib : SkillLibrary A) (plan : List A) : SkillLibrary A :=
  lib ++ [plan]

/-- Total, structurally recursive evaluator for `SpecialistExpr A` against `lib`.
    Out-of-bounds library calls (`idx ≥ lib.length`) fail closed to `none`. -/
def evalSpecialist {A : Type} (lib : SkillLibrary A) : SpecialistExpr A → Option (List A)
  | .atom a => some [a]
  | .seq p q =>
    match evalSpecialist lib p, evalSpecialist lib q with
    | some lp, some lq => some (lp ++ lq)
    | _, _ => none
  | .repeatN k p =>
    match evalSpecialist lib p with
    | some lp => some ((List.replicate k lp).flatten)
    | none => none
  | .call idx => lib[idx]?

/-- Exact prefix-free integer call-site description length `DL(expr | lib)` in bits:
    2-bit constructor tag per AST node, `actionBits` per primitive atom, and true
    self-delimiting `eliasGammaBits` per integer operand (`k` or `idx`). -/
def specialistBits {A : Type} (actionBits : Nat) : SpecialistExpr A → Nat
  | .atom _ => 2 + actionBits
  | .seq p q => 2 + specialistBits actionBits p + specialistBits actionBits q
  | .repeatN k p => 2 + eliasGammaBits k + specialistBits actionBits p
  | .call idx => 2 + eliasGammaBits idx

/-- Exact `.atom`-tagged flat-plan bit length for spelling out `len` primitive actions
    without library reuse (`2`-bit atom tag plus `actionBits` per action). -/
def flatBits (actionBits : Nat) (len : Nat) : Nat :=
  len * (2 + actionBits)

/-- Exact prefix-free bit cost of storing one skill macro body in the library:
    an Elias-gamma length prefix plus the `.atom`-tagged flat encoding of its actions. -/
def libraryEntryBits {A : Type} (actionBits : Nat) (body : List A) : Nat :=
  eliasGammaBits body.length + flatBits actionBits body.length

/-- Total prefix-free bit cost `DL(lib)` of storing every skill macro in `lib`, charging
    one `1` continuation bit before each entry plus a `0` terminator bit (`lib.length + 1`)
    so every library-plus-program pair `(lib, expr)` is uniquely decodable with Kraft sum `≤ 1`. -/
def libraryBits {A : Type} (actionBits : Nat) (lib : SkillLibrary A) : Nat :=
  lib.length + 1 + (lib.map (libraryEntryBits actionBits)).sum

/-- Two-part unconditional Levin-MDL description length `DL(lib) + DL(expr | lib)`. -/
def totalMdlBits {A : Type} (actionBits : Nat) (lib : SkillLibrary A)
    (expr : SpecialistExpr A) : Nat :=
  libraryBits actionBits lib + specialistBits actionBits expr

/-- Conditional call-site MDL compression gate: returns `true` iff `DL(expr | lib)`
    is strictly shorter than spelling out `flatLen` primitive actions. -/
def passesMdlCompression {A : Type} (actionBits : Nat) (expr : SpecialistExpr A)
    (flatLen : Nat) : Bool :=
  decide (specialistBits actionBits expr < flatBits actionBits flatLen)

/-- Two-part unconditional Levin-MDL compression gate: returns `true` iff paying for
    BOTH the full skill library `DL(lib)` AND the call-site expression `DL(expr | lib)`
    is strictly shorter than spelling out `flatLen` primitive actions. -/
def passesTwoPartMdlCompression {A : Type} (actionBits : Nat) (lib : SkillLibrary A)
    (expr : SpecialistExpr A) (flatLen : Nat) : Bool :=
  decide (totalMdlBits actionBits lib expr < flatBits actionBits flatLen)

/-!
## 2. Monotone Library Invariance & Computable Compositional Synthesizer
-/

private theorem list_getElem?_append_left_of_some {α : Type} :
    ∀ (xs ys : List α) (idx : Nat) (v : α),
      xs[idx]? = some v → (xs ++ ys)[idx]? = some v
  | [], _, _, _, h => by simp at h
  | _ :: _, _, 0, _, h => h
  | _ :: xs, ys, idx + 1, v, h =>
    list_getElem?_append_left_of_some xs ys idx v h

private theorem list_getElem?_none_of_ge {α : Type} :
    ∀ (xs : List α) (idx : Nat),
      xs.length ≤ idx → xs[idx]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, idx + 1, h =>
    list_getElem?_none_of_ge xs idx (by simp at h; omega)

private theorem evalSpecialist_promote_preserves {A : Type}
    (lib : SkillLibrary A) (newPlan : List A) :
    ∀ (expr : SpecialistExpr A) (out : List A),
      evalSpecialist lib expr = some out →
      evalSpecialist (promoteSkill lib newPlan) expr = some out
  | .atom _, _, h => h
  | .seq p q, out, h => by
    unfold evalSpecialist at h ⊢
    cases hp : evalSpecialist lib p with
    | none =>
      rw [hp] at h
      cases h
    | some lp =>
      rw [hp] at h
      cases hq : evalSpecialist lib q with
      | none =>
        rw [hq] at h
        cases h
      | some lq =>
        rw [hq] at h
        rw [evalSpecialist_promote_preserves lib newPlan p lp hp,
            evalSpecialist_promote_preserves lib newPlan q lq hq]
        exact h
  | .repeatN k p, out, h => by
    unfold evalSpecialist at h ⊢
    cases hp : evalSpecialist lib p with
    | none =>
      rw [hp] at h
      cases h
    | some lp =>
      rw [hp] at h
      rw [evalSpecialist_promote_preserves lib newPlan p lp hp]
      exact h
  | .call idx, out, h =>
    list_getElem?_append_left_of_some lib [newPlan] idx out h

/-- Decidable verifier checking that `expr` stays within `maxBits`, evaluates safely
    against `lib`, and solves `P` (`isValidPlan P acts = true`). -/
def isValidSpecialistCandidate {S A : Type} (lib : SkillLibrary A) (P : DetProblem S A)
    (actionBits maxBits : Nat) (expr : SpecialistExpr A) : Bool :=
  if specialistBits actionBits expr ≤ maxBits then
    match evalSpecialist lib expr with
    | none => false
    | some acts => isValidPlan P acts
  else
    false

/-- Deterministic first-match scan over candidate `SpecialistExpr` programs. -/
def findFirstSpecialist {S A : Type} (lib : SkillLibrary A) (P : DetProblem S A)
    (actionBits maxBits : Nat) : List (SpecialistExpr A) → Option (SpecialistExpr A)
  | [] => none
  | expr :: rest =>
    if isValidSpecialistCandidate lib P actionBits maxBits expr then
      some expr
    else
      findFirstSpecialist lib P actionBits maxBits rest

/-- Generate compositional specialist candidates directly from `actions` and `lib`:
    1. direct library calls `.call idx`,
    2. atomic actions `.atom a`,
    3. counted repetitions `.repeatN r (.call idx)` for `1 ≤ r ≤ maxRepeat`,
    4. two-skill sequential compositions `.seq (.call i) (.call j)`. -/
def generateSpecialistCandidates {A : Type} (actions : List A) (lib : SkillLibrary A)
    (maxRepeat : Nat) : List (SpecialistExpr A) :=
  let libIndices := List.range lib.length
  let directCalls := libIndices.map SpecialistExpr.call
  let atomicCands := actions.map SpecialistExpr.atom
  let repeatCands :=
    ((List.range maxRepeat).map (· + 1)).flatMap (fun r =>
      libIndices.map (fun idx => SpecialistExpr.repeatN r (.call idx)))
  let seqCands :=
    libIndices.flatMap (fun i =>
      libIndices.map (fun j => SpecialistExpr.seq (.call i) (.call j)))
  directCalls ++ atomicCands ++ repeatCands ++ seqCands

/-- Computable compositional specialist synthesizer: enumerates generated candidates
    from `actions` and `lib` and returns the first verified solution within `maxBits`. -/
def synthesizeComposedSpecialist {S A : Type}
    (actions : List A) (lib : SkillLibrary A) (P : DetProblem S A)
    (actionBits maxRepeat maxBits : Nat) : Option (SpecialistExpr A) :=
  findFirstSpecialist lib P actionBits maxBits
    (generateSpecialistCandidates actions lib maxRepeat)

private theorem isValidSpecialistCandidate_sound {S A : Type}
    (lib : SkillLibrary A) (P : DetProblem S A)
    (actionBits maxBits : Nat) (expr : SpecialistExpr A)
    (hOk : isValidSpecialistCandidate lib P actionBits maxBits expr = true) :
    specialistBits actionBits expr ≤ maxBits ∧
    ∃ acts : List A, evalSpecialist lib expr = some acts ∧ isValidPlan P acts = true := by
  unfold isValidSpecialistCandidate at hOk
  split at hOk
  · rename_i hBits
    cases hEval : evalSpecialist lib expr with
    | none =>
      rw [hEval] at hOk
      cases hOk
    | some acts =>
      rw [hEval] at hOk
      exact ⟨hBits, acts, rfl, hOk⟩
  · cases hOk

private theorem findFirstSpecialist_sound {S A : Type}
    (lib : SkillLibrary A) (P : DetProblem S A)
    (actionBits maxBits : Nat) :
    ∀ (cands : List (SpecialistExpr A)) (expr : SpecialistExpr A),
      findFirstSpecialist lib P actionBits maxBits cands = some expr →
      specialistBits actionBits expr ≤ maxBits ∧
      ∃ acts : List A, evalSpecialist lib expr = some acts ∧ isValidPlan P acts = true
  | [], _, h => by cases h
  | c :: rest, expr, h => by
    unfold findFirstSpecialist at h
    cases hValid : isValidSpecialistCandidate lib P actionBits maxBits c with
    | true =>
      simp only [hValid, ↓reduceIte] at h
      injection h with hEq
      subst hEq
      exact isValidSpecialistCandidate_sound lib P actionBits maxBits c hValid
    | false =>
      simp only [hValid, Bool.false_eq_true, ↓reduceIte] at h
      exact findFirstSpecialist_sound lib P actionBits maxBits rest expr h

private theorem findFirstSpecialist_append_of_all_false {S A : Type}
    (lib : SkillLibrary A) (P : DetProblem S A) (actionBits maxBits : Nat) :
    ∀ (c1 c2 : List (SpecialistExpr A)),
      (∀ e ∈ c1, isValidSpecialistCandidate lib P actionBits maxBits e = false) →
      findFirstSpecialist lib P actionBits maxBits (c1 ++ c2) =
      findFirstSpecialist lib P actionBits maxBits c2
  | [], _, _ => rfl
  | c :: rest, c2, hFalse => by
    have hc : isValidSpecialistCandidate lib P actionBits maxBits c = false :=
      hFalse c (List.mem_cons_self)
    simp only [List.cons_append, findFirstSpecialist, hc, Bool.false_eq_true, ↓reduceIte]
    exact findFirstSpecialist_append_of_all_false lib P actionBits maxBits rest c2
      (fun e he => hFalse e (List.mem_cons_of_mem c he))

private theorem findFirstSpecialist_none_of_all_false {S A : Type}
    (lib : SkillLibrary A) (P : DetProblem S A) (actionBits maxBits : Nat) :
    ∀ (cands : List (SpecialistExpr A)),
      (∀ e ∈ cands, isValidSpecialistCandidate lib P actionBits maxBits e = false) →
      findFirstSpecialist lib P actionBits maxBits cands = none
  | [], _ => rfl
  | c :: rest, hFalse => by
    have hc : isValidSpecialistCandidate lib P actionBits maxBits c = false :=
      hFalse c (List.mem_cons_self)
    simp only [findFirstSpecialist, hc, Bool.false_eq_true, ↓reduceIte]
    exact findFirstSpecialist_none_of_all_false lib P actionBits maxBits rest
      (fun e he => hFalse e (List.mem_cons_of_mem c he))

/-!
## 3. Unbounded Procedural Curriculum World, Stage-1 Universal BFS & Multi-Stage Composition
-/

/-- Deterministic procedural chain world of block width `d` and repetition stage `k`:
    state `i < k * d` advances to `i + 1` at cost `1` exclusively on action `a.val = i % d`;
    every mismatched action or out-of-range transition is blocked (`none`). -/
def curriculumChainGraph (d k : Nat) : DetGraph (Fin (k * d + 1)) (Fin d) where
  next s a :=
    if hLt : s.val < k * d then
      if a.val = s.val % d then
        some ⟨s.val + 1, Nat.succ_lt_succ hLt⟩
      else
        none
    else
      none
  cost _ _ := 1

/-- Procedural curriculum problem at block size `d` and stage `k`: start at `0`,
    reach exact goal state `k * d`. -/
def curriculumChainWorld (d k : Nat) : DetProblem (Fin (k * d + 1)) (Fin d) where
  graph := curriculumChainGraph d k
  current := ⟨0, Nat.zero_lt_succ (k * d)⟩
  desired s := decide (s.val = k * d)

/-- Canonical `d`-step primitive block solving Stage 1 (`curriculumChainWorld d 1`). -/
def blockPlan (d : Nat) : List (Fin d) :=
  List.finRange d

private theorem expandFrontierNode_append {S A : Type} (G : DetGraph S A)
    (s : S) (revActs : List A) :
    ∀ (l1 l2 : List A),
      expandFrontierNode G s revActs (l1 ++ l2) =
      expandFrontierNode G s revActs l1 ++ expandFrontierNode G s revActs l2
  | [], _ => rfl
  | a :: rest, l2 => by
    simp only [List.cons_append, expandFrontierNode]
    cases G.next s a with
    | none => exact expandFrontierNode_append G s revActs rest l2
    | some s' =>
      simp only [List.cons_append]
      exact congrArg ((s', a :: revActs) :: ·) (expandFrontierNode_append G s revActs rest l2)

private theorem expandFrontierNode_nil_of_all_none {S A : Type} (G : DetGraph S A)
    (s : S) (revActs : List A) :
    ∀ (L : List A),
      (∀ a ∈ L, G.next s a = none) →
      expandFrontierNode G s revActs L = []
  | [], _ => rfl
  | a :: rest, hNone => by
    have ha : G.next s a = none := hNone a List.mem_cons_self
    simp only [expandFrontierNode, ha]
    exact expandFrontierNode_nil_of_all_none G s revActs rest
      (fun x hx => hNone x (List.mem_cons_of_mem a hx))

private theorem mem_take_finRange_lt (d i : Nat) (a : Fin d)
    (hMem : a ∈ (List.finRange d).take i) : a.val < i := by
  rcases List.mem_iff_getElem.1 hMem with ⟨j, hj, hEq⟩
  have hjTake : j < min i d := by
    rw [List.length_take, List.length_finRange] at hj
    exact hj
  have hGet : ((List.finRange d).take i)[j] = (List.finRange d)[j]'(by rw [List.length_finRange]; omega) :=
    List.getElem_take
  rw [hGet] at hEq
  have hVal : a.val = j := by
    rw [← hEq]
    simp
  omega

private theorem mem_drop_finRange_ge (d m : Nat) (a : Fin d)
    (hMem : a ∈ (List.finRange d).drop m) : m ≤ a.val := by
  rcases List.mem_iff_getElem.1 hMem with ⟨j, hj, hEq⟩
  have hjDrop : m + j < d := by
    rw [List.length_drop, List.length_finRange] at hj
    omega
  have hGet : ((List.finRange d).drop m)[j] = (List.finRange d)[m + j]'(by rw [List.length_finRange]; exact hjDrop) :=
    List.getElem_drop
  rw [hGet] at hEq
  have hVal : a.val = m + j := by
    rw [← hEq]
    simp
  omega

private theorem expandFrontierNode_stage1_unique (d i : Nat) (hi : i < d)
    (revActs : List (Fin d)) :
    expandFrontierNode (curriculumChainGraph d 1)
      ⟨i, by have : 1 * d = d := Nat.one_mul d; omega⟩ revActs (List.finRange d) =
    [(⟨i + 1, by have : 1 * d = d := Nat.one_mul d; omega⟩, ⟨i, hi⟩ :: revActs)] := by
  have hiLen : i < (List.finRange d).length := by
    rw [List.length_finRange]
    exact hi
  have hSplit :
      List.finRange d =
      (List.finRange d).take i ++ ⟨i, hi⟩ :: (List.finRange d).drop (i + 1) := by
    have hTakeDrop := (List.take_append_drop i (List.finRange d)).symm
    have hDrop : (List.finRange d).drop i = ⟨i, hi⟩ :: (List.finRange d).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hiLen]
      congr 1
      simp
    rw [hDrop] at hTakeDrop
    exact hTakeDrop
  have hMod : i % d = i := Nat.mod_eq_of_lt hi
  have h1 : 1 * d = d := Nat.one_mul d
  have hTakeNone :
      ∀ a ∈ (List.finRange d).take i,
        (curriculumChainGraph d 1).next ⟨i, by omega⟩ a = none := by
    intro a ha
    have hLt : a.val < i := mem_take_finRange_lt d i a ha
    unfold curriculumChainGraph
    dsimp only
    split
    · split
      · rename_i hEq
        rw [hMod] at hEq
        omega
      · rfl
    · rfl
  have hDropNone :
      ∀ a ∈ (List.finRange d).drop (i + 1),
        (curriculumChainGraph d 1).next ⟨i, by omega⟩ a = none := by
    intro a ha
    have hGe : i + 1 ≤ a.val := mem_drop_finRange_ge d (i + 1) a ha
    unfold curriculumChainGraph
    dsimp only
    split
    · split
      · rename_i hEq
        rw [hMod] at hEq
        omega
      · rfl
    · rfl
  have hHit :
      (curriculumChainGraph d 1).next ⟨i, by omega⟩ ⟨i, hi⟩ =
        some ⟨i + 1, by omega⟩ := by
    unfold curriculumChainGraph
    dsimp only
    split
    · split
      · rfl
      · rename_i hNe
        exact absurd hMod.symm hNe
    · rename_i hNotLt
      omega
  rw [hSplit, expandFrontierNode_append,
      expandFrontierNode_nil_of_all_none _ _ _ _ hTakeNone,
      List.nil_append]
  unfold expandFrontierNode
  rw [hHit, expandFrontierNode_nil_of_all_none _ _ _ _ hDropNone]

private theorem universalBfsLoop_stage1_step (d : Nat) :
    ∀ (rem i : Nat) (hSum : i + rem = d),
      universalBfsLoop (List.finRange d) (curriculumChainWorld d 1) (rem + 1)
        [(⟨i, by have : 1 * d = d := Nat.one_mul d; omega⟩,
          ((List.finRange d).take i).reverse)] =
        some (blockPlan d)
  | 0, i, hSum => by
    have hi : i = d := by omega
    have h1 : 1 * d = d := Nat.one_mul d
    have hDes : (curriculumChainWorld d 1).desired ⟨i, by omega⟩ = true := by
      unfold curriculumChainWorld
      dsimp only
      apply decide_eq_true
      omega
    unfold universalBfsLoop
    simp only [hDes, ↓reduceIte, List.reverse_reverse]
    congr 1
    unfold blockPlan
    rw [List.take_of_length_le]
    rw [List.length_finRange]
    omega
  | rem + 1, i, hSum => by
    have hi : i < d := by omega
    have h1 : 1 * d = d := Nat.one_mul d
    have hDes : (curriculumChainWorld d 1).desired ⟨i, by omega⟩ = false := by
      unfold curriculumChainWorld
      dsimp only
      apply decide_eq_false
      omega
    unfold universalBfsLoop
    simp only [hDes, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    change universalBfsLoop (List.finRange d) (curriculumChainWorld d 1) (rem + 1)
      (expandFrontierNode (curriculumChainGraph d 1) ⟨i, by omega⟩
        ((List.finRange d).take i).reverse (List.finRange d)) = some (blockPlan d)
    rw [expandFrontierNode_stage1_unique d i hi]
    have hTakeSucc :
        ⟨i, hi⟩ :: ((List.finRange d).take i).reverse =
        ((List.finRange d).take (i + 1)).reverse := by
      have hiLen : i < (List.finRange d).length := by
        rw [List.length_finRange]
        exact hi
      have hStep := List.take_succ_eq_append_getElem hiLen
      have hGet : (List.finRange d)[i] = ⟨i, hi⟩ := by simp
      rw [hGet] at hStep
      rw [hStep, List.reverse_append]
      rfl
    rw [hTakeSucc]
    exact universalBfsLoop_stage1_step d rem (i + 1) (by omega)

/-- Stage 1 is genuinely discovered by the domain-agnostic `universalBfsSearch`
    in exactly `d + 1` frontier pops for every `d : Nat`. -/
private theorem universalBfsSearch_discovers_stage1 (d : Nat) :
    universalBfsSearch (List.finRange d) (curriculumChainWorld d 1) (d + 1) =
      some (blockPlan d) := by
  unfold universalBfsSearch
  change universalBfsLoop (List.finRange d) (curriculumChainWorld d 1) (d + 1)
    [(⟨0, Nat.zero_lt_succ (1 * d)⟩, [])] = some (blockPlan d)
  have h := universalBfsLoop_stage1_step d d 0 (Nat.zero_add d)
  simpa only [List.take_zero, List.reverse_nil] using h

private theorem execActions_append {S A : Type} (G : DetGraph S A) :
    ∀ (l1 l2 : List A) (s : S),
      execActions G s (l1 ++ l2) =
      match execActions G s l1 with
      | none => none
      | some s' => execActions G s' l2
  | [], _, _ => rfl
  | a :: rest, l2, s => by
    simp only [List.cons_append, execActions]
    cases G.next s a with
    | none => rfl
    | some s' => exact execActions_append G rest l2 s'

private theorem detExecCost_append {S A : Type} (G : DetGraph S A) :
    ∀ (l1 l2 : List A) (s s' : S),
      execActions G s l1 = some s' →
      detExecCost G s (l1 ++ l2) = detExecCost G s l1 + detExecCost G s' l2
  | [], _, s, s', h => by
    simp only [execActions] at h
    injection h with hEq
    subst hEq
    simp [detExecCost]
  | a :: rest, l2, s, s', h => by
    simp only [execActions] at h
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at h
      cases h
    | some s1 =>
      rw [hNext] at h
      simp only [List.cons_append, detExecCost, hNext]
      rw [detExecCost_append G rest l2 s1 s' h, Nat.add_assoc]

private theorem execActions_curriculum_val (d k : Nat) :
    ∀ (acts : List (Fin d)) (s t : Fin (k * d + 1)),
      execActions (curriculumChainGraph d k) s acts = some t →
      t.val = s.val + acts.length
  | [], s, t, h => by
    simp only [execActions] at h
    injection h with hEq
    subst hEq
    simp
  | a :: rest, s, t, h => by
    simp only [execActions] at h
    cases hNext : (curriculumChainGraph d k).next s a with
    | none =>
      rw [hNext] at h
      cases h
    | some s' =>
      rw [hNext] at h
      unfold curriculumChainGraph at hNext
      dsimp only at hNext
      split at hNext
      · split at hNext
        · injection hNext with hs'
          have ih := execActions_curriculum_val d k rest s' t h
          have hValEq : s'.val = s.val + 1 := by
            rw [← hs']
          simp only [List.length_cons]
          omega
        · cases hNext
      · cases hNext

private theorem isValidPlan_curriculum_false_of_length_ne (d k : Nat) (acts : List (Fin d))
    (hNe : acts.length ≠ k * d) :
    isValidPlan (curriculumChainWorld d k) acts = false := by
  unfold isValidPlan
  cases hExec : execActions (curriculumChainWorld d k).graph (curriculumChainWorld d k).current acts with
  | none => rfl
  | some t =>
    have hVal := execActions_curriculum_val d k acts (curriculumChainWorld d k).current t hExec
    change decide (t.val = k * d) = false
    apply decide_eq_false
    change t.val = 0 + acts.length at hVal
    omega

private theorem execActions_blockPlan_drop (d k q : Nat) (hq : (q + 1) * d ≤ k * d) :
    ∀ (rem i : Nat) (hSum : i + rem = d),
      execActions (curriculumChainGraph d k)
        ⟨q * d + i, by have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm; omega⟩
        ((blockPlan d).drop i) =
        some ⟨(q + 1) * d, Nat.lt_succ_of_le hq⟩ ∧
      detExecCost (curriculumChainGraph d k)
        ⟨q * d + i, by have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm; omega⟩
        ((blockPlan d).drop i) = rem
  | 0, i, hSum => by
    have hi : i = d := by omega
    have hDrop : (blockPlan d).drop i = [] := by
      unfold blockPlan
      rw [List.drop_eq_nil_iff, List.length_finRange]
      omega
    rw [hDrop]
    refine ⟨?_, rfl⟩
    simp only [execActions]
    congr 1
    apply Fin.ext
    dsimp only
    rw [hi, Nat.succ_mul]
  | rem + 1, i, hSum => by
    have hiLt : i < d := by omega
    have hiLen : i < (List.finRange d).length := by
      rw [List.length_finRange]
      exact hiLt
    have hDrop : (blockPlan d).drop i = ⟨i, hiLt⟩ :: (blockPlan d).drop (i + 1) := by
      unfold blockPlan
      rw [List.drop_eq_getElem_cons hiLen]
      congr 1
      simp
    rw [hDrop]
    have hStepLt : q * d + i < k * d := by
      have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm
      omega
    have hMod : (q * d + i) % d = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiLt]
    have hNext :
        (curriculumChainGraph d k).next
          ⟨q * d + i, by have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm; omega⟩
          ⟨i, hiLt⟩ =
        some ⟨q * d + (i + 1), by have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm; omega⟩ := by
      unfold curriculumChainGraph
      dsimp only
      split
      · split
        · rfl
        · rename_i hNe
          exact absurd hMod.symm hNe
      · rename_i hNotLt
        exact absurd hStepLt hNotLt
    have ih := execActions_blockPlan_drop d k q hq rem (i + 1) (by omega)
    constructor
    · simp only [execActions, hNext]
      exact ih.1
    · simp only [detExecCost, hNext]
      rw [ih.2]
      change 1 + rem = rem + 1
      omega

private theorem execActions_blockPlan (d k q : Nat) (hq : (q + 1) * d ≤ k * d) :
    execActions (curriculumChainGraph d k)
      ⟨q * d, by have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm; omega⟩
      (blockPlan d) =
      some ⟨(q + 1) * d, Nat.lt_succ_of_le hq⟩ ∧
    detExecCost (curriculumChainGraph d k)
      ⟨q * d, by have hMul : q * d + d = (q + 1) * d := (Nat.succ_mul q d).symm; omega⟩
      (blockPlan d) = d := by
  have h := execActions_blockPlan_drop d k q hq d 0 (Nat.zero_add d)
  simpa only [Nat.add_zero, List.drop_zero] using h

private theorem execActions_replicate_blockPlan (d k : Nat) :
    ∀ (r q : Nat) (hQr : (q + r) * d ≤ k * d),
      execActions (curriculumChainGraph d k)
        ⟨q * d, by
          have hLe : q * d ≤ (q + r) * d := Nat.mul_le_mul_right d (Nat.le_add_right q r)
          omega⟩
        ((List.replicate r (blockPlan d)).flatten) =
        some ⟨(q + r) * d, Nat.lt_succ_of_le hQr⟩ ∧
      detExecCost (curriculumChainGraph d k)
        ⟨q * d, by
          have hLe : q * d ≤ (q + r) * d := Nat.mul_le_mul_right d (Nat.le_add_right q r)
          omega⟩
        ((List.replicate r (blockPlan d)).flatten) = r * d
  | 0, q, hQr => by
    simp only [List.replicate_zero, List.flatten_nil, execActions, detExecCost, Nat.add_zero,
      Nat.zero_mul]
    exact ⟨trivial, trivial⟩
  | r + 1, q, hQr => by
    have hq1 : (q + 1) * d ≤ k * d := by
      have hLe : (q + 1) * d ≤ (q + (r + 1)) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hStep := execActions_blockPlan d k q hq1
    have hNextQr : ((q + 1) + r) * d ≤ k * d := by
      have hEq : (q + 1) + r = q + (r + 1) := by omega
      rw [hEq]
      exact hQr
    have ih := execActions_replicate_blockPlan d k r (q + 1) hNextQr
    have hFlat :
        (List.replicate (r + 1) (blockPlan d)).flatten =
        blockPlan d ++ (List.replicate r (blockPlan d)).flatten := by
      rfl
    rw [hFlat]
    constructor
    · rw [execActions_append, hStep.1]
      dsimp only
      rw [ih.1]
      congr 1
      apply Fin.ext
      dsimp only
      have hEq : (q + 1) + r = q + (r + 1) := by omega
      rw [hEq]
    · rw [detExecCost_append _ _ _ _ _ hStep.1, hStep.2, ih.2]
      rw [Nat.succ_mul]
      omega

private theorem replicate_blockPlan_length (d r : Nat) :
    ((List.replicate r (blockPlan d)).flatten).length = r * d := by
  induction r with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    unfold blockPlan
    rw [List.length_finRange, Nat.succ_mul]
    omega

private theorem list_range_split_at (n m : Nat) (hLt : m < n) :
    List.range n = List.range m ++ m :: ((List.range (n - m - 1)).map (fun t => m + 1 + t)) := by
  induction n with
  | zero => omega
  | succ p ih =>
    by_cases hEq : m = p
    · subst hEq
      have hSub : m + 1 - m - 1 = 0 := by omega
      rw [hSub, List.range_succ]
      simp
    · have hmLt : m < p := by omega
      have hSub : p + 1 - m - 1 = (p - m - 1) + 1 := by omega
      rw [hSub, List.range_succ, ih hmLt, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append]
      have hLast : m + 1 + (p - m - 1) = p := by omega
      rw [hLast]

private theorem synthesize_discovers_repeat_stage (d k actionBits maxRepeat maxBits : Nat)
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hRep : k ≤ maxRepeat)
    (hBits : specialistBits (A := Fin d) actionBits (.repeatN k (.call 0)) ≤ maxBits)
    (actions : List (Fin d)) :
    synthesizeComposedSpecialist actions (promoteSkill [] (blockPlan d))
      (curriculumChainWorld d k) actionBits maxRepeat maxBits =
      some (.repeatN k (.call 0)) := by
  let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
  let stageK := curriculumChainWorld d k
  have hLibLen : lib1.length = 1 := rfl
  have hCall0False :
      isValidSpecialistCandidate lib1 stageK actionBits maxBits (.call 0) = false := by
    unfold isValidSpecialistCandidate
    split
    · change isValidPlan stageK (blockPlan d) = false
      apply isValidPlan_curriculum_false_of_length_ne
      unfold blockPlan
      rw [List.length_finRange]
      have hGt : d < k * d := by
        have h2 : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
        omega
      omega
    · rfl
  have hAtomsFalse :
      ∀ e ∈ actions.map SpecialistExpr.atom,
        isValidSpecialistCandidate lib1 stageK actionBits maxBits e = false := by
    intro e he
    rcases List.mem_map.1 he with ⟨a, _, rfl⟩
    unfold isValidSpecialistCandidate
    split
    · change isValidPlan stageK [a] = false
      apply isValidPlan_curriculum_false_of_length_ne
      have hGe4 : 4 ≤ k * d := by
        have h1 : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
        omega
      simp only [List.length_cons, List.length_nil]
      omega
    · rfl
  have hRepeatSplit :
      ((List.range maxRepeat).map (· + 1)).flatMap
        (fun r => (List.range lib1.length).map
          (fun idx => (SpecialistExpr.repeatN r (.call idx) : SpecialistExpr (Fin d)))) =
      ((List.range (k - 1)).map
        (fun r => (SpecialistExpr.repeatN (r + 1) (.call 0) : SpecialistExpr (Fin d)))) ++
      (SpecialistExpr.repeatN k (.call 0) : SpecialistExpr (Fin d)) ::
        (((List.range (maxRepeat - (k - 1) - 1)).map (fun t => (k - 1) + 1 + t)).map
          (fun r => (SpecialistExpr.repeatN (r + 1) (.call 0) : SpecialistExpr (Fin d)))) := by
    have hMapFlat : ∀ (L : List Nat),
        (L.map (· + 1)).flatMap
          (fun r => (List.range lib1.length).map
            (fun idx => (SpecialistExpr.repeatN r (.call idx) : SpecialistExpr (Fin d)))) =
        L.map (fun r => (SpecialistExpr.repeatN (r + 1) (.call 0) : SpecialistExpr (Fin d))) := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, List.flatMap_cons, ih]
        rw [hLibLen]
        rfl
    rw [hMapFlat, list_range_split_at maxRepeat (k - 1) (by omega), List.map_append, List.map_cons]
    have hK : k - 1 + 1 = k := by omega
    rw [hK]
  have hEarlierFalse :
      ∀ e ∈ (List.range (k - 1)).map
          (fun r => (SpecialistExpr.repeatN (r + 1) (.call 0) : SpecialistExpr (Fin d))),
        isValidSpecialistCandidate lib1 stageK actionBits maxBits e = false := by
    intro e he
    rcases List.mem_map.1 he with ⟨r, hrMem, rfl⟩
    have hrLt : r < k - 1 := List.mem_range.1 hrMem
    unfold isValidSpecialistCandidate
    split
    · change isValidPlan stageK ((List.replicate (r + 1) (blockPlan d)).flatten) = false
      apply isValidPlan_curriculum_false_of_length_ne
      rw [replicate_blockPlan_length]
      have hLt : (r + 1) * d < k * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    · rfl
  have hTargetTrue :
      isValidSpecialistCandidate lib1 stageK actionBits maxBits (.repeatN k (.call 0)) = true := by
    unfold isValidSpecialistCandidate
    simp only [hBits, ↓reduceIte]
    change isValidPlan stageK ((List.replicate k (blockPlan d)).flatten) = true
    unfold isValidPlan
    have hExec := (execActions_replicate_blockPlan d k k 0 (by simp)).1
    have hExec0 :
        execActions stageK.graph stageK.current ((List.replicate k (blockPlan d)).flatten) =
        some ⟨k * d, Nat.lt_succ_self (k * d)⟩ := by
      dsimp only [stageK, curriculumChainWorld]
      simpa only [Nat.zero_mul, Nat.zero_add] using hExec
    rw [hExec0]
    exact decide_eq_true rfl
  unfold synthesizeComposedSpecialist generateSpecialistCandidates
  change findFirstSpecialist lib1 stageK actionBits maxBits
    ((List.range lib1.length).map SpecialistExpr.call ++
      actions.map SpecialistExpr.atom ++
      ((List.range maxRepeat).map (· + 1)).flatMap
        (fun r => (List.range lib1.length).map
          (fun idx => (SpecialistExpr.repeatN r (.call idx) : SpecialistExpr (Fin d)))) ++
      (List.range lib1.length).flatMap
        (fun i => (List.range lib1.length).map
          (fun j => SpecialistExpr.seq (.call i) (.call j)))) =
    some (.repeatN k (.call 0))
  rw [hRepeatSplit]
  have hDirect : (List.range lib1.length).map (SpecialistExpr.call (A := Fin d)) = [.call 0] := by
    rw [hLibLen]; rfl
  rw [hDirect]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  unfold findFirstSpecialist
  simp only [hCall0False, Bool.false_eq_true, ↓reduceIte]
  rw [findFirstSpecialist_append_of_all_false _ _ _ _ _ _ hAtomsFalse]
  rw [findFirstSpecialist_append_of_all_false _ _ _ _ _ _ hEarlierFalse]
  simp only [findFirstSpecialist, hTargetTrue, ↓reduceIte]

private theorem multistage_seq_composition_stage3 (d actionBits maxRepeat : Nat) :
    let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
    let acts2 : List (Fin d) := (List.replicate 2 (blockPlan d)).flatten
    let lib2 : SkillLibrary (Fin d) := promoteSkill lib1 acts2
    let acts3 : List (Fin d) := (List.replicate 3 (blockPlan d)).flatten
    let seqExpr : SpecialistExpr (Fin d) := .seq (.call 1) (.call 0)
    evalSpecialist lib2 seqExpr = some acts3 ∧
    isValidPlan (curriculumChainWorld d 3) acts3 = true ∧
    detExecCost (curriculumChainWorld d 3).graph (curriculumChainWorld d 3).current acts3 = 3 * d ∧
    seqExpr ∈ generateSpecialistCandidates (List.finRange d) lib2 maxRepeat ∧
    (∀ maxBitsSeq : Nat, specialistBits actionBits seqExpr ≤ maxBitsSeq →
      isValidSpecialistCandidate lib2 (curriculumChainWorld d 3) actionBits maxBitsSeq seqExpr = true) := by
  dsimp only
  let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
  let acts2 : List (Fin d) := (List.replicate 2 (blockPlan d)).flatten
  let lib2 : SkillLibrary (Fin d) := promoteSkill lib1 acts2
  let acts3 : List (Fin d) := (List.replicate 3 (blockPlan d)).flatten
  let seqExpr : SpecialistExpr (Fin d) := .seq (.call 1) (.call 0)
  have hEval : evalSpecialist lib2 seqExpr = some acts3 := by
    change some ((blockPlan d ++ (blockPlan d ++ [])) ++ blockPlan d) =
      some (blockPlan d ++ (blockPlan d ++ (blockPlan d ++ [])))
    simp only [List.append_nil, List.append_assoc]
  have hStage3 := execActions_replicate_blockPlan d 3 3 0 (by simp)
  have hExec3 :
      execActions (curriculumChainWorld d 3).graph (curriculumChainWorld d 3).current acts3 =
      some ⟨3 * d, Nat.lt_succ_self (3 * d)⟩ := by
    dsimp only [curriculumChainWorld, acts3]
    simpa only [Nat.zero_mul, Nat.zero_add] using hStage3.1
  have hValid3 : isValidPlan (curriculumChainWorld d 3) acts3 = true := by
    unfold isValidPlan
    rw [hExec3]
    exact decide_eq_true rfl
  have hCost3 :
      detExecCost (curriculumChainWorld d 3).graph (curriculumChainWorld d 3).current acts3 = 3 * d := by
    dsimp only [curriculumChainWorld, acts3]
    simpa only [Nat.zero_mul] using hStage3.2
  have hMem : seqExpr ∈ generateSpecialistCandidates (List.finRange d) lib2 maxRepeat := by
    unfold generateSpecialistCandidates
    dsimp only
    apply List.mem_append_right
    have hLib2Len : lib2.length = 2 := rfl
    rw [hLib2Len]
    change SpecialistExpr.seq (.call 1) (.call 0) ∈
      [SpecialistExpr.seq (.call 0) (.call 0), SpecialistExpr.seq (.call 0) (.call 1),
       SpecialistExpr.seq (.call 1) (.call 0), SpecialistExpr.seq (.call 1) (.call 1)]
    simp
  refine ⟨hEval, hValid3, hCost3, hMem, ?_⟩
  intro maxBitsSeq hBitsSeq
  change (if specialistBits actionBits seqExpr ≤ maxBitsSeq then
    match evalSpecialist lib2 seqExpr with
    | none => false
    | some acts => isValidPlan (curriculumChainWorld d 3) acts
    else false) = true
  split
  · rw [hEval]
    exact hValid3
  · rename_i hNot
    exact absurd hBitsSeq hNot

/-!
## 4. Prefix-Free Elias-Gamma Bounds, Two-Part MDL & Bridged Candidate-Pool Scaling
-/

private theorem two_mul_le_two_pow (m : Nat) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r' =>
      have hTwoLe : 2 ≤ 2 ^ (r' + 1) := by
        rw [Nat.pow_succ]
        have hPos : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by decide)
        omega
      rw [Nat.pow_succ]
      omega

private theorem eliasGammaBits_le_add_two (n : Nat) : eliasGammaBits n ≤ n + 2 := by
  unfold eliasGammaBits
  have hPowLe : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
  have hMulLe : 2 * Nat.log2 (n + 1) ≤ 2 ^ Nat.log2 (n + 1) := two_mul_le_two_pow (Nat.log2 (n + 1))
  omega

private theorem repeat_call_beats_flat_conditional_mdl (d k actionBits : Nat)
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hAct : 1 ≤ actionBits) :
    specialistBits (A := Fin d) actionBits (.repeatN k (.call 0)) <
      flatBits actionBits (k * d) := by
  have hCall : specialistBits (A := Fin d) actionBits (.call 0) = 3 := rfl
  unfold specialistBits flatBits
  have hGamma : eliasGammaBits k ≤ k + 2 := eliasGammaBits_le_add_two k
  have hFlat : 6 * k ≤ (k * d) * (2 + actionBits) := by
    have h1 : k * 2 ≤ k * d := Nat.mul_le_mul_left k hd
    have h2 : (k * 2) * 3 ≤ (k * d) * (2 + actionBits) :=
      Nat.mul_le_mul h1 (by omega)
    omega
  omega

private theorem repeat_call_beats_flat_twopart_mdl (d k actionBits : Nat)
    (hd : 2 ≤ d) (hk : 3 ≤ k) (hAct : 2 ≤ actionBits) :
    totalMdlBits actionBits (promoteSkill [] (blockPlan d)) (.repeatN k (.call 0)) <
      flatBits actionBits (k * d) := by
  have hLibBits :
      libraryBits actionBits (promoteSkill [] (blockPlan d)) =
      2 + (eliasGammaBits d + d * (2 + actionBits)) := by
    unfold libraryBits promoteSkill libraryEntryBits flatBits blockPlan
    simp [List.length_finRange]
  have hExprBits :
      specialistBits (A := Fin d) actionBits (.repeatN k (.call 0)) =
      5 + eliasGammaBits k := by
    have hCall : specialistBits (A := Fin d) actionBits (.call 0) = 3 := rfl
    unfold specialistBits
    omega
  unfold totalMdlBits flatBits
  rw [hLibBits, hExprBits]
  have hGk : eliasGammaBits k ≤ k + 2 := eliasGammaBits_le_add_two k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hSplit : ((m + 3) * d) * (2 + actionBits) =
      d * (2 + actionBits) + ((m + 2) * d) * (2 + actionBits) := by
    have hMul : (m + 3) * d = d + (m + 2) * d := by
      have h1 : m + 3 = (m + 2) + 1 := by omega
      rw [h1, Nat.succ_mul]
      omega
    rw [hMul, Nat.add_mul]
  rw [hSplit]
  have hTail : 4 * ((m + 2) * d) ≤ ((m + 2) * d) * (2 + actionBits) := by
    have h1 := Nat.mul_le_mul_left ((m + 2) * d) (by omega : 4 ≤ 2 + actionBits)
    omega
  by_cases hd2 : d = 2
  · subst hd2
    have hG2 : eliasGammaBits 2 = 3 := rfl
    have hMul2 : (m + 2) * 2 = 2 * m + 4 := by omega
    omega
  · have hd3 : 3 ≤ d := by omega
    have hGd : eliasGammaBits d ≤ d + 2 := eliasGammaBits_le_add_two d
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd3
    have hProd : 3 * m + 2 * r + 6 ≤ (m + 2) * (r + 3) := by
      have hExp : (m + 2) * (r + 3) = m * r + 3 * m + 2 * r + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    omega

private theorem generateSpecialistCandidates_lib1_length (d k : Nat) :
    (generateSpecialistCandidates (List.finRange d) (promoteSkill [] (blockPlan d)) k).length =
      d + k + 2 := by
  let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
  have hLibLen : lib1.length = 1 := rfl
  have hRepeatLen :
      (((List.range k).map (· + 1)).flatMap
        (fun r => (List.range lib1.length).map
          (fun idx => (SpecialistExpr.repeatN r (.call idx) : SpecialistExpr (Fin d))))).length = k := by
    have hAux : ∀ (L : List Nat),
        (L.flatMap (fun r => (List.range lib1.length).map
          (fun idx => (SpecialistExpr.repeatN r (.call idx) : SpecialistExpr (Fin d))))).length =
        L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, ih, hLibLen]
        simp only [List.range_one, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
        omega
    rw [hAux, List.length_map, List.length_range]
  have hSeqLen :
      ((List.range lib1.length).flatMap
        (fun i => (List.range lib1.length).map
          (fun j => (SpecialistExpr.seq (.call i) (.call j) : SpecialistExpr (Fin d))))).length = 1 := by
    rw [hLibLen]
    rfl
  unfold generateSpecialistCandidates
  change ((List.range lib1.length).map (SpecialistExpr.call (A := Fin d)) ++
      (List.finRange d).map SpecialistExpr.atom ++
      ((List.range k).map (· + 1)).flatMap
        (fun r => (List.range lib1.length).map
          (fun idx => (SpecialistExpr.repeatN r (.call idx) : SpecialistExpr (Fin d)))) ++
      (List.range lib1.length).flatMap
        (fun i => (List.range lib1.length).map
          (fun j => (SpecialistExpr.seq (.call i) (.call j) : SpecialistExpr (Fin d))))).length =
    d + k + 2
  rw [List.length_append, List.length_append, List.length_append,
      hRepeatLen, hSeqLen,
      List.length_map, List.length_range, hLibLen,
      List.length_map, List.length_finRange]
  omega

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hDiff : a + (b - a) = b := Nat.add_sub_of_le h
  rw [← hDiff, Nat.pow_add]
  have hPos : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow (b - a) 2 (by decide)
  have hMul := Nat.mul_le_mul_left (2 ^ a) hPos
  simpa using hMul

private theorem staged_pool_lt_openloop_flat (d k : Nat) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    d ^ d + (d + k + 2) < d ^ (k * d) := by
  have hPow2 : 2 ^ d ≤ d ^ d := Nat.pow_le_pow_left hd d
  have hDLt : d < d ^ d := Nat.lt_of_lt_of_le (lt_two_pow d) hPow2
  have h4Le : 4 ≤ d ^ d := by
    have h4 : 2 ^ 2 ≤ 2 ^ d := two_pow_le_two_pow hd
    omega
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have hmEq : m = 1 := by omega
      subst hmEq
      have hTwoD : (1 + 1) * d = d + d := by omega
      rw [hTwoD, Nat.pow_add]
      have hFourMul : 4 * d ^ d ≤ d ^ d * d ^ d := Nat.mul_le_mul_right (d ^ d) h4Le
      omega
    · have hIh := ih (by omega)
      have hPos : 1 ≤ d ^ (m * d) := Nat.one_le_pow (m * d) d (by omega)
      have hMul : 2 * d ^ (m * d) ≤ d ^ d * d ^ (m * d) :=
        Nat.mul_le_mul_right (d ^ (m * d)) (by omega)
      have hRhs : d ^ d * d ^ (m * d) = d ^ ((m + 1) * d) := by
        rw [Nat.mul_comm, ← Nat.pow_add, Nat.succ_mul]
      omega

/-!
## 5. Headline Theorem (`Link.recursive_self_specialization_curriculum_scaling`)
-/

/-- **Theorem 26 (`recursive_self_specialization_curriculum_scaling`)**:
    1. *Synthesizer Soundness & Monotone Skill Library Invariance*:
       - Every expression returned by `synthesizeComposedSpecialist` stays within `maxBits`
         and evaluates against `lib` to a verified `isValidPlan P acts = true` plan.
       - Promoting any new skill via `promoteSkill lib newPlan` preserves `evalSpecialist`
         for every already-valid specialist expression.
    2. *Unbounded Compositional Curriculum Escalation, Stage-1 Universal BFS, True Two-Part
       Levin-MDL Compression, & Multi-Stage `.seq` Composition*:
       For every block width `d ≥ 2`, stage repetition `k ≥ 2`, `actionBits : Nat`,
       `maxRepeat ≥ k`, and `maxBits` accommodating `.repeatN k (.call 0)`:
       - Both Stage 1 (`curriculumChainWorld d 1`) and Stage `k` (`curriculumChainWorld d k`)
         have non-trivial problem gaps (`desired current = false`).
       - Stage 1 is genuinely discovered by the domain-agnostic universal solver:
         `universalBfsSearch (List.finRange d) stage1 (d + 1) = some (blockPlan d)`,
         with `isValidPlan = true` and exact `detExecCost = d`.
       - After promoting `blockPlan d` into `lib1 := promoteSkill [] (blockPlan d)`,
         `.repeatN k (.call 0)` evaluates to `(List.replicate k (blockPlan d)).flatten`,
         solves `curriculumChainWorld d k` at exact cost `k * d`, and is genuinely
         discovered by `synthesizeComposedSpecialist`.
       - Strict conditional call-site compression (`DL(expr | lib1) < flatBits`) holds
         for all `actionBits ≥ 1`, AND strict two-part unconditional Levin-MDL compression
         (`DL(lib1) + DL(expr | lib1) < flatBits`) holds for all `k ≥ 3` and `actionBits ≥ 2`.
       - Promoting Stage 2's plan into `lib2 := promoteSkill lib1 acts2` enables multi-stage
         `.seq (.call 1) (.call 0)` composition inside `generateSpecialistCandidates` to
         solve `curriculumChainWorld d 3` at exact cost `3 * d`.
    3. *Bridged Candidate-Pool Scaling vs. Open-Loop Flat Action-Sequence Space*:
       For every `d ≥ 2` and `k ≥ 2`, `(generateSpecialistCandidates (List.finRange d) lib1 k).length = d + k + 2`
       and `d ^ d + (generateSpecialistCandidates (List.finRange d) lib1 k).length < d ^ (k * d)`.
    4. *Fail-Closed Out-of-Bounds Call, Universal Two-Part Anti-Bloat, Conditional Anti-Bloat,
       & Unsolvable Negative Controls*:
       - Every out-of-bounds call (`idx ≥ lib.length`) evaluates to `none`.
       - For EVERY `d ≥ 1` and EVERY `actionBits : Nat`, the redundant `1×` wrapper
         `.repeatN 1 (.call 0)` strictly exceeds `flatBits actionBits d` under two-part
         MDL (`passesTwoPartMdlCompression = false`).
       - At `flatLen = 1, actionBits = 2`, `.repeatN 1 (.call 0)` has `specialistBits 2 = 8 > 4 = flatBits 2 1`,
         so conditional `passesMdlCompression 2 (.repeatN 1 (.call 0)) 1 = false`.
       - On any unsolvable dead-end problem (`desired := fun _ => false`),
         `synthesizeComposedSpecialist` returns `none` for every action list, library, and budget. -/
theorem recursive_self_specialization_curriculum_scaling :
    ((∀ {S A : Type} (actions : List A) (lib : SkillLibrary A) (P : DetProblem S A)
        (actionBits maxRepeat maxBits : Nat) (expr : SpecialistExpr A),
      synthesizeComposedSpecialist actions lib P actionBits maxRepeat maxBits = some expr →
      specialistBits actionBits expr ≤ maxBits ∧
      ∃ acts : List A, evalSpecialist lib expr = some acts ∧ isValidPlan P acts = true) ∧
     (∀ {A : Type} (lib : SkillLibrary A) (newPlan : List A)
        (expr : SpecialistExpr A) (out : List A),
      evalSpecialist lib expr = some out →
      evalSpecialist (promoteSkill lib newPlan) expr = some out)) ∧
    (∀ (d k actionBits maxRepeat maxBits : Nat),
      2 ≤ d → 2 ≤ k → k ≤ maxRepeat →
      let stage1 := curriculumChainWorld d 1
      let stageK := curriculumChainWorld d k
      let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
      let expr : SpecialistExpr (Fin d) := .repeatN k (.call 0)
      let acts2 : List (Fin d) := (List.replicate 2 (blockPlan d)).flatten
      let acts3 : List (Fin d) := (List.replicate 3 (blockPlan d)).flatten
      let actsK : List (Fin d) := (List.replicate k (blockPlan d)).flatten
      let lib2 : SkillLibrary (Fin d) := promoteSkill lib1 acts2
      let seqExpr : SpecialistExpr (Fin d) := .seq (.call 1) (.call 0)
      specialistBits actionBits expr ≤ maxBits →
      stage1.desired stage1.current = false ∧
      stageK.desired stageK.current = false ∧
      universalBfsSearch (List.finRange d) stage1 (d + 1) = some (blockPlan d) ∧
      isValidPlan stage1 (blockPlan d) = true ∧
      detExecCost stage1.graph stage1.current (blockPlan d) = d ∧
      evalSpecialist lib1 expr = some actsK ∧
      isValidPlan stageK actsK = true ∧
      detExecCost stageK.graph stageK.current actsK = k * d ∧
      (∀ actions : List (Fin d),
        synthesizeComposedSpecialist actions lib1 stageK actionBits maxRepeat maxBits = some expr) ∧
      (1 ≤ actionBits →
        specialistBits actionBits expr < flatBits actionBits (k * d) ∧
        passesMdlCompression actionBits expr (k * d) = true) ∧
      (3 ≤ k → 2 ≤ actionBits →
        totalMdlBits actionBits lib1 expr < flatBits actionBits (k * d) ∧
        passesTwoPartMdlCompression actionBits lib1 expr (k * d) = true) ∧
      (evalSpecialist lib2 seqExpr = some acts3 ∧
       isValidPlan (curriculumChainWorld d 3) acts3 = true ∧
       detExecCost (curriculumChainWorld d 3).graph (curriculumChainWorld d 3).current acts3 = 3 * d ∧
       seqExpr ∈ generateSpecialistCandidates (List.finRange d) lib2 maxRepeat ∧
       (∀ maxBitsSeq : Nat, specialistBits actionBits seqExpr ≤ maxBitsSeq →
         isValidSpecialistCandidate lib2 (curriculumChainWorld d 3) actionBits maxBitsSeq seqExpr = true))) ∧
    (∀ d k : Nat, 2 ≤ d → 2 ≤ k →
      let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
      (generateSpecialistCandidates (List.finRange d) lib1 k).length = d + k + 2 ∧
      d ^ d + (generateSpecialistCandidates (List.finRange d) lib1 k).length < d ^ (k * d)) ∧
    ((∀ {A : Type} (lib : SkillLibrary A) (idx : Nat),
        lib.length ≤ idx → evalSpecialist lib (.call idx) = none) ∧
     (∀ (d actionBits : Nat), 1 ≤ d →
        let lib1 : SkillLibrary (Fin d) := promoteSkill [] (blockPlan d)
        flatBits actionBits d < totalMdlBits actionBits lib1 (.repeatN 1 (.call 0)) ∧
        passesTwoPartMdlCompression actionBits lib1 (.repeatN 1 (.call 0)) d = false) ∧
     (∀ {A : Type},
        specialistBits (A := A) 2 (.repeatN 1 (.call 0)) = 8 ∧
        flatBits 2 1 = 4 ∧
        passesMdlCompression (A := A) 2 (.repeatN 1 (.call 0)) 1 = false) ∧
     (∀ {S A : Type} (G : DetGraph S A) (s0 : S) (actions : List A)
        (lib : SkillLibrary A) (actionBits maxRepeat maxBits : Nat),
        synthesizeComposedSpecialist actions lib ⟨G, s0, fun _ => false⟩
          actionBits maxRepeat maxBits = none)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro S A actions lib P actionBits maxRepeat maxBits expr hSynth
    exact findFirstSpecialist_sound lib P actionBits maxBits _ expr hSynth
  · intro A lib newPlan expr out hEval
    exact evalSpecialist_promote_preserves lib newPlan expr out hEval
  · intro d k actionBits maxRepeat maxBits hd hk hRep
    dsimp only
    intro hBits
    have hGap1 : (curriculumChainWorld d 1).desired (curriculumChainWorld d 1).current = false := by
      unfold curriculumChainWorld
      dsimp only
      apply decide_eq_false
      have h1 : 1 * d = d := Nat.one_mul d
      omega
    have hGapK : (curriculumChainWorld d k).desired (curriculumChainWorld d k).current = false := by
      unfold curriculumChainWorld
      dsimp only
      apply decide_eq_false
      have hMul : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
      omega
    have hBfs1 := universalBfsSearch_discovers_stage1 d
    have hStage1 := execActions_blockPlan d 1 0 (by simp)
    have hStage1Exec :
        execActions (curriculumChainWorld d 1).graph (curriculumChainWorld d 1).current (blockPlan d) =
        some ⟨1 * d, Nat.lt_succ_self (1 * d)⟩ := by
      dsimp only [curriculumChainWorld]
      simpa only [Nat.zero_mul, Nat.zero_add] using hStage1.1
    have hStage1Valid : isValidPlan (curriculumChainWorld d 1) (blockPlan d) = true := by
      unfold isValidPlan
      rw [hStage1Exec]
      exact decide_eq_true rfl
    have hStage1Cost :
        detExecCost (curriculumChainWorld d 1).graph (curriculumChainWorld d 1).current (blockPlan d) = d := by
      dsimp only [curriculumChainWorld]
      simpa only [Nat.zero_mul] using hStage1.2
    have hStageK := execActions_replicate_blockPlan d k k 0 (by simp)
    have hStageKExec :
        execActions (curriculumChainWorld d k).graph (curriculumChainWorld d k).current
          ((List.replicate k (blockPlan d)).flatten) =
        some ⟨k * d, Nat.lt_succ_self (k * d)⟩ := by
      dsimp only [curriculumChainWorld]
      simpa only [Nat.zero_mul, Nat.zero_add] using hStageK.1
    have hStageKValid :
        isValidPlan (curriculumChainWorld d k) ((List.replicate k (blockPlan d)).flatten) = true := by
      unfold isValidPlan
      rw [hStageKExec]
      exact decide_eq_true rfl
    have hStageKCost :
        detExecCost (curriculumChainWorld d k).graph (curriculumChainWorld d k).current
          ((List.replicate k (blockPlan d)).flatten) = k * d := by
      dsimp only [curriculumChainWorld]
      simpa only [Nat.zero_mul] using hStageK.2
    refine ⟨hGap1, hGapK, hBfs1, hStage1Valid, hStage1Cost, rfl, hStageKValid, hStageKCost,
      ?_, ?_, ?_, ?_⟩
    · intro actions
      exact synthesize_discovers_repeat_stage d k actionBits maxRepeat maxBits hd hk hRep hBits actions
    · intro hAct1
      have hCond := repeat_call_beats_flat_conditional_mdl d k actionBits hd hk hAct1
      exact ⟨hCond, decide_eq_true hCond⟩
    · intro hk3 hAct2
      have hTwo := repeat_call_beats_flat_twopart_mdl d k actionBits hd hk3 hAct2
      exact ⟨hTwo, decide_eq_true hTwo⟩
    · exact multistage_seq_composition_stage3 d actionBits maxRepeat
  · intro d k hd hk
    dsimp only
    have hLen := generateSpecialistCandidates_lib1_length d k
    refine ⟨hLen, ?_⟩
    rw [hLen]
    exact staged_pool_lt_openloop_flat d k hd hk
  · intro A lib idx hGe
    exact list_getElem?_none_of_ge lib idx hGe
  · intro d actionBits _
    dsimp only
    have hLibBits :
        libraryBits actionBits (promoteSkill [] (blockPlan d)) =
        2 + (eliasGammaBits d + flatBits actionBits d) := by
      unfold libraryBits promoteSkill libraryEntryBits blockPlan
      simp [List.length_finRange]
    have hExprBits :
        specialistBits (A := Fin d) actionBits (.repeatN 1 (.call 0)) = 8 := rfl
    have hLt :
        flatBits actionBits d <
          totalMdlBits actionBits (promoteSkill [] (blockPlan d)) (.repeatN 1 (.call 0)) := by
      unfold totalMdlBits
      rw [hLibBits, hExprBits]
      omega
    exact ⟨hLt, decide_eq_false (Nat.not_lt_of_gt hLt)⟩
  · intro A
    exact ⟨rfl, rfl, rfl⟩
  · intro S A G s0 actions lib actionBits maxRepeat maxBits
    apply findFirstSpecialist_none_of_all_false
    intro e _
    unfold isValidSpecialistCandidate
    split
    · cases evalSpecialist lib e with
      | none => rfl
      | some acts =>
        dsimp only [isValidPlan]
        cases execActions G s0 acts <;> rfl
    · rfl

end Link
