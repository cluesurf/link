import Link.UntrustedProposerFirewall
import Link.BranchingParameterizedSkills

/-!
# Link.AutonomousSkillIndexingAndBlame: Structural Signature Indexing, Honest Multi-Skill Cost Bounds, Multi-Slot Parameter Binding, and Minimal Sub-Skill Blame Localization

This module extends Link Theory's verified skill firewall (`Link.UntrustedProposerFirewall`)
and parameterized skill engine (`Link.BranchingParameterizedSkills`) along four orthogonal
dimensions required for autonomous, scalable, self-repairing skill libraries:

1. **Zero-`familyId` Structural Signature Indexing & Logarithmic BST Lookup Soundness:**
   Derives a canonical `Nat` problem signature directly from observable graph structure
   (`structuralSignature`), stores skills in an ordered binary search tree (`SkillIndexTree`),
   proves lookup soundness and `height + 1` step bounds for every ordered tree, and constructs
   a concrete balanced index `balancedIndex` of `2 ^ h - 1` distinct signatures achieving
   strict exponential separation (`indexLookupSteps ≤ h + 1 < 2 ^ h - 1`) for every `h ≥ 3`.
2. **Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Converse:**
   Bills Task-1 candidate screening and per-task lookup steps explicitly alongside execution
   steps (`honestIndexedBatchCost`, `linearScanBatchCost`, `rawBatchCost`), proving BOTH the
   exact indexed win regime (`honestIndexedBatchCost < rawBatchCost`) AND the bloat break-even
   converse showing that unindexed linear library scanning becomes strictly more expensive than
   raw proposer queries (`rawBatchCost < linearScanBatchCost`) whenever library size crosses
   the oracle-to-local-step threshold — paired with a concrete balanced-index regime witness
   exhibiting `honestIndexedBatchCost < rawBatchCost < linearScanBatchCost`.
3. **Deterministic Multi-Slot Parameter Binding (`param(0), param(1)`):**
   Constructs a two-slot parameterized workflow `[prep, param 0, mid, param 1, verify]` over
   arbitrary grid dimensions `m1 ≥ 2, m2 ≥ 2` (`Fin m1 × Fin m2`) together with a deterministic
   transition-driven binder `bindTwoSlotArgs` that discovers BOTH concrete arguments `(arg0, arg1)`
   automatically from legal graph transitions without caller-supplied hints, verifies
   `isValidPlan = true` at exact cost `5` across every `(i, j) : Fin m1 × Fin m2`, and proves
   strict two-part Kraft-McMillan MDL compression over `m1 * m2` flat plans.
4. **Minimal Sub-Skill Blame Localization vs. Whole-Chain Eviction:**
   Defines deterministic composite stage blame localization `localizeCompositeBlame` for
   two-stage sequential compositions `subA ++ subB` with intermediate postcondition `midOk`,
   proves universal soundness for `.healthy` and `.blameSecond` verdicts (preserving `subA`
   with strictly lower recovery cost than whole-chain eviction), and pairs it with a concrete
   shifted deployment witness `(deployV1World, deployV2World)`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Proves deterministic structural signature derivation (`structuralSignature`), invariance across
  structurally equivalent initial states (`structuralSignature_eq_of_structure`), concrete
  two-world zero-`familyId` signature separation + `indexInsert`/`indexLookup` retrieval, BST
  lookup correctness (`indexLookup_of_mem`, `indexLookup_insert_self`, `indexLookup_insert_other`),
  universal `indexLookupSteps ≤ indexHeight + 1` step bound, and concrete balanced-tree
  exponential separation (`nodeCount = 2 ^ h - 1`, `lookupSteps ≤ h + 1 < 2 ^ h - 1` for
  every `h ≥ 3`).
- Proves both the honest multi-skill indexed win theorem (`honestIndexedBatchCost < rawBatchCost`
  when `w.localStepWeight * lookupSteps < oraclePerTaskCost` and Task-1 overhead clears
  `(N - 1) * (oraclePerTaskCost - w.localStepWeight * lookupSteps)`) and the linear-scan bloat
  converse (`rawBatchCost < linearScanBatchCost` whenever `oraclePerTaskCost < w.localStepWeight * libSize`),
  plus a concrete `h = 5` (`31`-skill) separation witness `honestIndexedBatchCost < rawBatchCost < linearScanBatchCost`.
- Proves universal soundness of `bindTwoSlotArgs`, exact completeness on `twoSlotGridWorld m1 m2 i j`
  for all `m1 ≥ 2, m2 ≥ 2` and all `(i, j) : Fin m1 × Fin m2`, cross-instance flat-plan
  non-reuse, injective alphabet width `3 ≤ natBitWidth (m1 + m2 + 3)`, and strict two-part
  Kraft-McMillan compression over the `m1 * m2` grid for all `actionBits ≥ 2` (noting
  `twoSlotTemplate` uses `O = Unit` with zero observation-dependent nodes, and
  `branchFamilyTotalMdlBits` is prefix-free conditioned on a fixed, known family size `m1 * m2`
  supplied out-of-band, matching the fixed-`m1 * m2` flat baseline where any shared
  `eliasGammaBits (m1 * m2)` length header cancels identically on both sides).
- Proves universal soundness of `localizeCompositeBlame`, strict verified survivor-count and
  recovery-cost advantage of `minimalBlameRepair` over `wholeChainEviction` on `.blameSecond`
  (where `subA` is verified intact at `midOk sMid = true`), and a concrete two-version deployment
  world shift `(deployV1World, deployV2World)` where `deploySubA` survives intact while only
  `deploySubBv1` is evicted and replaced by `deploySubBv2`.

Does not prove:
- Cryptographic collision freedom of `structuralSignature`: `structuralSignature` is a pure-`Nat`
  structural polynomial fingerprint over observable initial state and legal action mask; hash
  collisions between distinct non-isomorphic graphs must still be disambiguated by exact plan
  verification (`isValidPlan` / `isSafeValidPlan`).
- Collision-bucket re-verification or unbilled index-maintenance overhead in `honestIndexedBatchCost`:
  `honestIndexedBatchCost` models a single indexed lookup hit per task, folding signature
  derivation and Task-1 BST insertion into `lookupSteps`/`screenSteps` without modeling
  collision-bucket re-verification cost.
- Self-balancing tree rotations (AVL or red-black rebalancing) inside Lean `indexInsert`:
  Lean proves BST ordering/lookup soundness for arbitrary ordered trees plus exact height and
  node-count bounds for the explicitly balanced `balancedIndex h` construction (while the
  paired TypeScript engine implements full deterministic AVL rotations).
- Self-delimiting variable-length invocation lists without an out-of-band family size `m1 * m2`:
  `branchFamilyTotalMdlBits` is prefix-free conditioned on a fixed, known family size `m1 * m2`
  supplied out-of-band (matching the fixed-`m1 * m2` flat baseline `(m1 * m2) * flatBits actionBits 5`,
  where any shared `eliasGammaBits (m1 * m2)` header cancels identically on both sides), and
  `twoSlotTemplate` uses `O = Unit` with no observation-dependent nodes.
- Automatic discovery of arbitrary `r`-slot nested branching programs beyond the two-slot
  sequential workflow schema `[prep, param 0, mid, param 1, verify]` formalized in Part 3.
- Verified survival of `subB` on `.blameFirst`: verified survival and strict recovery-cost
  savings are proved for `.blameSecond` (where `subA` passed `midOk`), whereas `.blameFirst`
  stops at the failed stage-0 milestone without executing `subB` from a corrupted state and
  provisionally retains unreached `subB` pending re-verification after `subA` is repaired.
- Blame localization when no decidable intermediate stage postcondition `midOk` is observable,
  or when an environment shifts nondeterministically between verification and execution.
- Stochastic, continuous, or floating-point indexing or cost models outside Link Theory's
  strictly discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Zero-`familyId` Structural Signature Indexing & Sorted-BST Logarithmic Lookup
-/

/-- Canonical `Nat` structural signature derived solely from initial observation code,
    action alphabet length, and the bitmask of actions legal at `s0` (zero manual `familyId`). -/
def structuralSignature {S A : Type} (G : DetGraph S A) (obsCode : S → Nat)
    (actions : List A) (s0 : S) : Nat :=
  let legalMask := actions.foldl (fun acc a =>
    acc * 2 + match G.next s0 a with | some _ => 1 | none => 0) 0
  digestStep (digestStep 41 (obsCode s0)) (digestStep actions.length legalMask)

private theorem legalMask_foldl_eq {S1 S2 A : Type}
    (G1 : DetGraph S1 A) (G2 : DetGraph S2 A) (s1 : S1) (s2 : S2) :
    ∀ (actions : List A) (acc : Nat),
      (∀ a, a ∈ actions → (G1.next s1 a).isSome = (G2.next s2 a).isSome) →
      actions.foldl (fun acc a =>
        acc * 2 + match G1.next s1 a with | some _ => 1 | none => 0) acc =
      actions.foldl (fun acc a =>
        acc * 2 + match G2.next s2 a with | some _ => 1 | none => 0) acc
  | [], _, _ => rfl
  | a :: rest, acc, hAgree => by
    simp only [List.foldl_cons]
    have hHead := hAgree a List.mem_cons_self
    have hBit :
        (match G1.next s1 a with | some _ => 1 | none => 0) =
        (match G2.next s2 a with | some _ => 1 | none => 0) := by
      cases h1 : G1.next s1 a <;> cases h2 : G2.next s2 a <;>
        simp [h1, h2] at hHead ⊢
    rw [hBit]
    exact legalMask_foldl_eq G1 G2 s1 s2 rest _
      (fun b hb => hAgree b (List.mem_cons_of_mem a hb))

private theorem structuralSignature_eq_of_structure {S1 S2 A : Type}
    (G1 : DetGraph S1 A) (G2 : DetGraph S2 A)
    (obs1 : S1 → Nat) (obs2 : S2 → Nat)
    (actions : List A) (s1 : S1) (s2 : S2)
    (hObs : obs1 s1 = obs2 s2)
    (hLegal : ∀ a, a ∈ actions → (G1.next s1 a).isSome = (G2.next s2 a).isSome) :
    structuralSignature G1 obs1 actions s1 = structuralSignature G2 obs2 actions s2 := by
  unfold structuralSignature
  rw [hObs, legalMask_foldl_eq G1 G2 s1 s2 actions 0 hLegal]

/-- Concrete witness world Alpha on `Fin 2`: action `0` transitions `0 → 1`. -/
def sigGraphAlpha : DetGraph (Fin 2) (Fin 2) where
  next s a := if s.val = 0 ∧ a.val = 0 then some ⟨1, by decide⟩ else none
  cost _ _ := 1

/-- Concrete witness world Beta on `Fin 2`: action `1` transitions `0 → 1`. -/
def sigGraphBeta : DetGraph (Fin 2) (Fin 2) where
  next s a := if s.val = 0 ∧ a.val = 1 then some ⟨1, by decide⟩ else none
  cost _ _ := 1

/-- Derived zero-`familyId` structural signature of `sigGraphAlpha` at state `0`. -/
def sigAlphaKey : Nat :=
  structuralSignature sigGraphAlpha Fin.val (List.finRange 2) ⟨0, by decide⟩

/-- Derived zero-`familyId` structural signature of `sigGraphBeta` at state `0`. -/
def sigBetaKey : Nat :=
  structuralSignature sigGraphBeta Fin.val (List.finRange 2) ⟨0, by decide⟩

/-- Ordered binary search tree mapping `Nat` structural signatures to stored skill values `V`. -/
inductive SkillIndexTree (V : Type) : Type where
  | leaf
  | node (sig : Nat) (val : V) (left right : SkillIndexTree V)
  deriving DecidableEq

/-- Exact node count (number of indexed skills) in a `SkillIndexTree`. -/
def indexNodeCount {V : Type} : SkillIndexTree V → Nat
  | .leaf => 0
  | .node _ _ l r => 1 + indexNodeCount l + indexNodeCount r

/-- Exact height of a `SkillIndexTree` (`leaf` has height `0`). -/
def indexHeight {V : Type} : SkillIndexTree V → Nat
  | .leaf => 0
  | .node _ _ l r => 1 + max (indexHeight l) (indexHeight r)

/-- Exact binary search lookup by `Nat` signature key. -/
def indexLookup {V : Type} : SkillIndexTree V → Nat → Option V
  | .leaf, _ => none
  | .node s v l r, k =>
    if k = s then some v
    else if k < s then indexLookup l k
    else indexLookup r k

/-- Exact local comparison step count for `indexLookup` (charging `1` per visited node or leaf). -/
def indexLookupSteps {V : Type} : SkillIndexTree V → Nat → Nat
  | .leaf, _ => 1
  | .node s _ l r, k =>
    if k = s then 1
    else if k < s then 1 + indexLookupSteps l k
    else 1 + indexLookupSteps r k

/-- Pure functional BST insertion (updating value on duplicate signature key). -/
def indexInsert {V : Type} (k : Nat) (v : V) : SkillIndexTree V → SkillIndexTree V
  | .leaf => .node k v .leaf .leaf
  | .node s w l r =>
    if k = s then .node s v l r
    else if k < s then .node s w (indexInsert k v l) r
    else .node s w l (indexInsert k v r)

/-- Ordered skill index populated strictly by derived `structuralSignature` keys (zero `familyId`). -/
def sigWitnessTree : SkillIndexTree (List (Fin 2)) :=
  indexInsert sigBetaKey [⟨1, by decide⟩]
    (indexInsert sigAlphaKey [⟨0, by decide⟩] .leaf)

/-- Predicate stating that every key stored in `t` satisfies `P`. -/
def AllKeys {V : Type} (P : Nat → Prop) : SkillIndexTree V → Prop
  | .leaf => True
  | .node s _ l r => P s ∧ AllKeys P l ∧ AllKeys P r

/-- Strict binary search tree ordering invariant on `SkillIndexTree`. -/
def IsBstOrdered {V : Type} : SkillIndexTree V → Prop
  | .leaf => True
  | .node s _ l r =>
    AllKeys (fun k => k < s) l ∧ AllKeys (fun k => s < k) r ∧
    IsBstOrdered l ∧ IsBstOrdered r

/-- Structural membership of a `(key, value)` pair at some node of a `SkillIndexTree`. -/
def TreeMem {V : Type} (k : Nat) (v : V) : SkillIndexTree V → Prop
  | .leaf => False
  | .node s w l r => (k = s ∧ v = w) ∨ TreeMem k v l ∨ TreeMem k v r

private theorem indexLookupSteps_le_height_succ {V : Type} :
    ∀ (t : SkillIndexTree V) (k : Nat),
      indexLookupSteps t k ≤ indexHeight t + 1
  | .leaf, _ => Nat.le_refl 1
  | .node s _ l r, k => by
    unfold indexLookupSteps indexHeight
    rcases Decidable.em (k = s) with hEq | hEq
    · simp only [hEq, ↓reduceIte]
      omega
    · rcases Decidable.em (k < s) with hLt | hLt
      · simp only [hEq, hLt, ↓reduceIte]
        have ih := indexLookupSteps_le_height_succ l k
        have hMax : indexHeight l ≤ max (indexHeight l) (indexHeight r) := Nat.le_max_left _ _
        omega
      · simp only [hEq, hLt, ↓reduceIte]
        have ih := indexLookupSteps_le_height_succ r k
        have hMax : indexHeight r ≤ max (indexHeight l) (indexHeight r) := Nat.le_max_right _ _
        omega

private theorem allKeys_imp {V : Type} {P Q : Nat → Prop} (hImp : ∀ k, P k → Q k) :
    ∀ {t : SkillIndexTree V}, AllKeys P t → AllKeys Q t
  | .leaf, _ => trivial
  | .node s _ _ _, ⟨hs, hl, hr⟩ =>
    ⟨hImp s hs, allKeys_imp hImp hl, allKeys_imp hImp hr⟩

private theorem allKeys_mem {V : Type} {P : Nat → Prop} :
    ∀ {t : SkillIndexTree V} {k : Nat} {v : V}, AllKeys P t → TreeMem k v t → P k
  | .leaf, _, _, _, hMem => False.elim hMem
  | .node s _ _ _, _, _, ⟨hs, hl, hr⟩, hMem => by
    rcases hMem with ⟨rfl, _⟩ | hL | hR
    · exact hs
    · exact allKeys_mem hl hL
    · exact allKeys_mem hr hR

private theorem indexLookup_of_mem {V : Type} :
    ∀ {t : SkillIndexTree V} {k : Nat} {v : V},
      IsBstOrdered t → TreeMem k v t → indexLookup t k = some v
  | .leaf, _, _, _, hMem => False.elim hMem
  | .node s w l r, k, v, ⟨hAllL, hAllR, hOrdL, hOrdR⟩, hMem => by
    unfold indexLookup
    rcases hMem with ⟨hKs, hVw⟩ | hL | hR
    · subst hKs; subst hVw
      simp only [↓reduceIte]
    · have hLt : k < s := allKeys_mem (P := fun x => x < s) hAllL hL
      have hNe : k ≠ s := Nat.ne_of_lt hLt
      simp only [hNe, hLt, ↓reduceIte]
      exact indexLookup_of_mem hOrdL hL
    · have hGt : s < k := allKeys_mem (P := fun x => s < x) hAllR hR
      have hNe : k ≠ s := Nat.ne_of_gt hGt
      have hNotLt : ¬ k < s := Nat.not_lt_of_gt hGt
      simp only [hNe, hNotLt, ↓reduceIte]
      exact indexLookup_of_mem hOrdR hR

private theorem allKeys_insert {V : Type} {P : Nat → Prop} (k : Nat) (v : V) (hk : P k) :
    ∀ {t : SkillIndexTree V}, AllKeys P t → AllKeys P (indexInsert k v t)
  | .leaf, _ => ⟨hk, trivial, trivial⟩
  | .node s w l r, ⟨hs, hl, hr⟩ => by
    unfold indexInsert
    rcases Decidable.em (k = s) with hEq | hEq
    · simp only [hEq, ↓reduceIte]
      exact ⟨hs, hl, hr⟩
    · rcases Decidable.em (k < s) with hLt | hLt
      · simp only [hEq, hLt, ↓reduceIte]
        exact ⟨hs, allKeys_insert k v hk hl, hr⟩
      · simp only [hEq, hLt, ↓reduceIte]
        exact ⟨hs, hl, allKeys_insert k v hk hr⟩

private theorem indexInsert_preserves_bst {V : Type} (k : Nat) (v : V) :
    ∀ {t : SkillIndexTree V}, IsBstOrdered t → IsBstOrdered (indexInsert k v t)
  | .leaf, _ => ⟨trivial, trivial, trivial, trivial⟩
  | .node s w l r, ⟨hAllL, hAllR, hOrdL, hOrdR⟩ => by
    unfold indexInsert
    rcases Decidable.em (k = s) with hEq | hEq
    · simp only [hEq, ↓reduceIte]
      exact ⟨hAllL, hAllR, hOrdL, hOrdR⟩
    · rcases Decidable.em (k < s) with hLt | hLt
      · simp only [hEq, hLt, ↓reduceIte]
        exact ⟨allKeys_insert k v hLt hAllL, hAllR, indexInsert_preserves_bst k v hOrdL, hOrdR⟩
      · have hGt : s < k := by omega
        simp only [hEq, hLt, ↓reduceIte]
        exact ⟨hAllL, allKeys_insert k v hGt hAllR, hOrdL, indexInsert_preserves_bst k v hOrdR⟩

private theorem indexLookup_insert_self {V : Type} (k : Nat) (v : V) :
    ∀ (t : SkillIndexTree V), indexLookup (indexInsert k v t) k = some v
  | .leaf => by simp [indexInsert, indexLookup]
  | .node s w l r => by
    unfold indexInsert
    rcases Decidable.em (k = s) with hEq | hEq
    · simp only [hEq, ↓reduceIte, indexLookup]
    · rcases Decidable.em (k < s) with hLt | hLt
      · simp only [hEq, hLt, ↓reduceIte, indexLookup]
        exact indexLookup_insert_self k v l
      · simp only [hEq, hLt, ↓reduceIte, indexLookup]
        exact indexLookup_insert_self k v r

private theorem indexLookup_insert_other {V : Type} (k q : Nat) (v : V) (hNe : k ≠ q) :
    ∀ (t : SkillIndexTree V), indexLookup (indexInsert k v t) q = indexLookup t q
  | .leaf => by
    have hNe' : q ≠ k := Ne.symm hNe
    rcases Decidable.em (q < k) with hLt | hLt
    · simp [indexInsert, indexLookup, hNe', hLt]
    · simp [indexInsert, indexLookup, hNe', hLt]
  | .node s w l r => by
    unfold indexInsert
    rcases Decidable.em (k = s) with hEqK | hEqK
    · subst hEqK
      have hNeQ : q ≠ k := Ne.symm hNe
      simp only [↓reduceIte, indexLookup, hNeQ]
    · rcases Decidable.em (k < s) with hLtK | hLtK
      · simp only [hEqK, hLtK, ↓reduceIte, indexLookup]
        rcases Decidable.em (q = s) with hEqQ | hEqQ
        · simp only [hEqQ, ↓reduceIte]
        · rcases Decidable.em (q < s) with hLtQ | hLtQ
          · simp only [hEqQ, hLtQ, ↓reduceIte]
            exact indexLookup_insert_other k q v hNe l
          · simp only [hEqQ, hLtQ, ↓reduceIte]
      · simp only [hEqK, hLtK, ↓reduceIte, indexLookup]
        rcases Decidable.em (q = s) with hEqQ | hEqQ
        · simp only [hEqQ, ↓reduceIte]
        · rcases Decidable.em (q < s) with hLtQ | hLtQ
          · simp only [hEqQ, hLtQ, ↓reduceIte]
          · simp only [hEqQ, hLtQ, ↓reduceIte]
            exact indexLookup_insert_other k q v hNe r

/-- Complete balanced BST containing all `2 ^ h - 1` keys strictly between `lo` and `lo + 2 ^ h`. -/
def balancedIndexAux {V : Type} (valFn : Nat → V) : Nat → Nat → SkillIndexTree V
  | 0, _ => .leaf
  | h + 1, lo =>
    let mid := lo + 2 ^ h
    .node mid (valFn mid)
      (balancedIndexAux valFn h lo)
      (balancedIndexAux valFn h mid)

/-- Complete balanced BST of height `h` storing all `2 ^ h - 1` signature keys `1 .. 2 ^ h - 1`. -/
def balancedIndex {V : Type} (valFn : Nat → V) (h : Nat) : SkillIndexTree V :=
  balancedIndexAux valFn h 0

private theorem two_pow_pos (h : Nat) : 1 ≤ 2 ^ h := by
  induction h with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem balancedIndexAux_height {V : Type} (valFn : Nat → V) :
    ∀ (h lo : Nat), indexHeight (balancedIndexAux valFn h lo) = h
  | 0, _ => rfl
  | h + 1, lo => by
    unfold balancedIndexAux indexHeight
    rw [balancedIndexAux_height valFn h lo, balancedIndexAux_height valFn h (lo + 2 ^ h)]
    simp only [Nat.max_self]
    omega

private theorem balancedIndexAux_nodeCount {V : Type} (valFn : Nat → V) :
    ∀ (h lo : Nat), indexNodeCount (balancedIndexAux valFn h lo) = 2 ^ h - 1
  | 0, _ => rfl
  | h + 1, lo => by
    unfold balancedIndexAux indexNodeCount
    rw [balancedIndexAux_nodeCount valFn h lo, balancedIndexAux_nodeCount valFn h (lo + 2 ^ h)]
    have hPos : 1 ≤ 2 ^ h := two_pow_pos h
    rw [Nat.pow_succ]
    omega

private theorem balancedIndexAux_allKeys_bounds {V : Type} (valFn : Nat → V) :
    ∀ (h lo : Nat),
      AllKeys (fun k => lo < k ∧ k < lo + 2 ^ h) (balancedIndexAux valFn h lo)
  | 0, _ => trivial
  | h + 1, lo => by
    unfold balancedIndexAux AllKeys
    have hPos : 1 ≤ 2 ^ h := two_pow_pos h
    have hPow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
      rw [Nat.pow_succ]
      omega
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · exact allKeys_imp (fun k hk => ⟨hk.1, by omega⟩) (balancedIndexAux_allKeys_bounds valFn h lo)
    · exact allKeys_imp (fun k hk => ⟨by omega, by omega⟩)
        (balancedIndexAux_allKeys_bounds valFn h (lo + 2 ^ h))

private theorem balancedIndexAux_bst {V : Type} (valFn : Nat → V) :
    ∀ (h lo : Nat), IsBstOrdered (balancedIndexAux valFn h lo)
  | 0, _ => trivial
  | h + 1, lo => by
    unfold balancedIndexAux IsBstOrdered
    refine ⟨?_, ?_, balancedIndexAux_bst valFn h lo, balancedIndexAux_bst valFn h (lo + 2 ^ h)⟩
    · exact allKeys_imp (fun _ hk => hk.2) (balancedIndexAux_allKeys_bounds valFn h lo)
    · exact allKeys_imp (fun _ hk => hk.1) (balancedIndexAux_allKeys_bounds valFn h (lo + 2 ^ h))

private theorem balancedIndexAux_lookup {V : Type} (valFn : Nat → V)
    (h lo k : Nat) (hLo : lo < k) (hHi : k < lo + 2 ^ h) :
    indexLookup (balancedIndexAux valFn h lo) k = some (valFn k) := by
  induction h generalizing lo k with
  | zero => exact False.elim (by omega)
  | succ h ih =>
    unfold balancedIndexAux indexLookup
    have hPow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
      rw [Nat.pow_succ]
      omega
    rcases Decidable.em (k = lo + 2 ^ h) with hEq | hEq
    · simp only [hEq, ↓reduceIte]
    · rcases Decidable.em (k < lo + 2 ^ h) with hLt | hLt
      · simp only [hEq, hLt, ↓reduceIte]
        exact ih lo k hLo hLt
      · simp only [hEq, hLt, ↓reduceIte]
        exact ih (lo + 2 ^ h) k (by omega) (by omega)

private theorem height_succ_lt_two_pow_sub_one :
    ∀ (h : Nat), 3 ≤ h → h + 1 < 2 ^ h - 1
  | 0, hGe => by omega
  | 1, hGe => by omega
  | 2, hGe => by omega
  | 3, _ => by decide
  | h + 4, _ => by
    have ih : (h + 3) + 1 < 2 ^ (h + 3) - 1 := height_succ_lt_two_pow_sub_one (h + 3) (by omega)
    have hPow : 2 ^ (h + 4) = 2 ^ (h + 3) * 2 := Nat.pow_succ 2 (h + 3)
    omega

/-!
## 2. Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Converse
-/

/-- Remote proposer per-task oracle plus token billing cost. -/
def oraclePerTaskCost (w : JointCostWeights) (tokensPerCall : Nat) : Nat :=
  w.oracleCallWeight + w.tokenWeight * tokensPerCall

/-- Raw proposer batch cost: calling the proposer freshly on every task plus executing `planSteps`. -/
def rawBatchCost (w : JointCostWeights) (numTasks tokensPerCall planSteps : Nat) : Nat :=
  numTasks * (oraclePerTaskCost w tokensPerCall + w.localStepWeight * planSteps)

/-- Honest indexed multi-skill batch cost:
    - Task 1 bills `1` oracle call + `tokensPerCall` tokens + `screenSteps` screening steps +
      `lookupSteps` initial lookup steps + `planSteps` execution steps;
    - Tasks `2 .. numTasks` bill `0` oracle calls + `0` tokens + `lookupSteps` indexed lookup
      steps + `planSteps` execution steps. -/
def honestIndexedBatchCost
    (w : JointCostWeights) (numTasks tokensPerCall planSteps screenSteps lookupSteps : Nat) : Nat :=
  oraclePerTaskCost w tokensPerCall +
    w.localStepWeight * screenSteps +
    numTasks * (w.localStepWeight * (lookupSteps + planSteps))

/-- Unindexed linear-scan multi-skill batch cost: identical to `honestIndexedBatchCost` except
    every task linearly scans all `libSize` skills in the library instead of doing an indexed lookup. -/
def linearScanBatchCost
    (w : JointCostWeights) (numTasks tokensPerCall planSteps screenSteps libSize : Nat) : Nat :=
  oraclePerTaskCost w tokensPerCall +
    w.localStepWeight * screenSteps +
    numTasks * (w.localStepWeight * (libSize + planSteps))

private theorem honestIndexedBatchCost_lt_rawBatchCost
    (w : JointCostWeights) (N tokensPerCall planSteps screenSteps lookupSteps : Nat)
    (hN : 2 ≤ N)
    (hStepCheap : w.localStepWeight * lookupSteps < oraclePerTaskCost w tokensPerCall)
    (hAmort :
      w.localStepWeight * (screenSteps + lookupSteps) <
        (N - 1) * (oraclePerTaskCost w tokensPerCall - w.localStepWeight * lookupSteps)) :
    honestIndexedBatchCost w N tokensPerCall planSteps screenSteps lookupSteps <
      rawBatchCost w N tokensPerCall planSteps := by
  unfold honestIndexedBatchCost rawBatchCost
  let O := oraclePerTaskCost w tokensPerCall
  let L := w.localStepWeight * lookupSteps
  let S := w.localStepWeight * screenSteps
  let P := w.localStepWeight * planSteps
  have hDist : w.localStepWeight * (lookupSteps + planSteps) = L + P := Nat.mul_add _ _ _
  have hDistSL : w.localStepWeight * (screenSteps + lookupSteps) = S + L := Nat.mul_add _ _ _
  rw [hDist]
  rw [hDistSL] at hAmort
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hSub : k + 2 - 1 = k + 1 := by omega
  rw [hSub] at hAmort
  change S + L < (k + 1) * (O - L) at hAmort
  have hMulSub : (k + 1) * (O - L) + (k + 1) * L = (k + 1) * O := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hStepCheap)]
  have hLhs : (k + 2) * (L + P) = (k + 1) * L + L + (k + 2) * P := by
    rw [Nat.mul_add, Nat.succ_mul]
  have hRhs : (k + 2) * (O + P) = (k + 1) * O + O + (k + 2) * P := by
    rw [Nat.mul_add, Nat.succ_mul]
  change O + S + (k + 2) * (L + P) < (k + 2) * (O + P)
  rw [hLhs, hRhs]
  omega

private theorem rawBatchCost_lt_linearScanBatchCost
    (w : JointCostWeights) (N tokensPerCall planSteps screenSteps libSize : Nat)
    (hN : 2 ≤ N)
    (hBloat : oraclePerTaskCost w tokensPerCall < w.localStepWeight * libSize) :
    rawBatchCost w N tokensPerCall planSteps <
      linearScanBatchCost w N tokensPerCall planSteps screenSteps libSize := by
  unfold rawBatchCost linearScanBatchCost
  let O := oraclePerTaskCost w tokensPerCall
  let B := w.localStepWeight * libSize
  let S := w.localStepWeight * screenSteps
  let P := w.localStepWeight * planSteps
  have hDist : w.localStepWeight * (libSize + planSteps) = B + P := Nat.mul_add _ _ _
  rw [hDist]
  change N * (O + P) < O + S + N * (B + P)
  rw [Nat.mul_add, Nat.mul_add]
  have hStrict : N * O < N * B := Nat.mul_lt_mul_of_pos_left hBloat (by omega)
  omega

private theorem balanced_regime_three_way_separation (valFn : Nat → Nat) (k N : Nat) (hN : 2 ≤ N) :
    let tree := balancedIndex valFn 5
    let w : JointCostWeights := ⟨10, 1, 1⟩
    indexNodeCount tree = 31 ∧
    indexLookupSteps tree k ≤ 6 ∧
    honestIndexedBatchCost w N 10 5 4 (indexLookupSteps tree k) <
      rawBatchCost w N 10 5 ∧
    rawBatchCost w N 10 5 <
      linearScanBatchCost w N 10 5 4 (indexNodeCount tree) := by
  have hCount : indexNodeCount (balancedIndex valFn 5) = 31 := by
    unfold balancedIndex
    rw [balancedIndexAux_nodeCount valFn 5 0]
  have hHeight : indexHeight (balancedIndex valFn 5) = 5 := by
    unfold balancedIndex
    exact balancedIndexAux_height valFn 5 0
  have hSteps : indexLookupSteps (balancedIndex valFn 5) k ≤ 6 := by
    have hLe := indexLookupSteps_le_height_succ (balancedIndex valFn 5) k
    omega
  refine ⟨hCount, hSteps, ?_, ?_⟩
  · apply honestIndexedBatchCost_lt_rawBatchCost ⟨10, 1, 1⟩ N 10 5 4
      (indexLookupSteps (balancedIndex valFn 5) k) hN
    · unfold oraclePerTaskCost
      dsimp only
      omega
    · unfold oraclePerTaskCost
      dsimp only
      have hMul :
          1 * (10 + 1 * 10 - 1 * indexLookupSteps (balancedIndex valFn 5) k) ≤
            (N - 1) * (10 + 1 * 10 - 1 * indexLookupSteps (balancedIndex valFn 5) k) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · apply rawBatchCost_lt_linearScanBatchCost ⟨10, 1, 1⟩ N 10 5 4
      (indexNodeCount (balancedIndex valFn 5)) hN
    unfold oraclePerTaskCost
    dsimp only
    omega

/-!
## 3. Deterministic Multi-Slot Parameter Binding (`param(0), param(1)`)
-/

/-- Shared `prep` action `m1 + m2` inside `Fin (m1 + m2 + 3)`. -/
def gridPrepAction (m1 m2 : Nat) : Fin (m1 + m2 + 3) :=
  ⟨m1 + m2, by omega⟩

/-- Shared `mid` action `m1 + m2 + 1` inside `Fin (m1 + m2 + 3)`. -/
def gridMidAction (m1 m2 : Nat) : Fin (m1 + m2 + 3) :=
  ⟨m1 + m2 + 1, by omega⟩

/-- Shared `verify` action `m1 + m2 + 2` inside `Fin (m1 + m2 + 3)`. -/
def gridVerifyAction (m1 m2 : Nat) : Fin (m1 + m2 + 3) :=
  ⟨m1 + m2 + 2, by omega⟩

/-- Concrete slot-0 parameter action for coordinate `i : Fin m1`. -/
def slot0Action {m1 m2 : Nat} (i : Fin m1) : Fin (m1 + m2 + 3) :=
  ⟨i.val, by omega⟩

/-- Concrete slot-1 parameter action for coordinate `j : Fin m2`. -/
def slot1Action {m1 m2 : Nat} (j : Fin m2) : Fin (m1 + m2 + 3) :=
  ⟨m1 + j.val, by omega⟩

/-- Deterministic 5-step two-slot task graph on `Fin 6`:
    `0 -prep-> 1 -slot0(i)-> 2 -mid-> 3 -slot1(j)-> 4 -verify-> 5`. -/
def twoSlotGridGraph (m1 m2 : Nat) (i : Fin m1) (j : Fin m2) :
    DetGraph (Fin 6) (Fin (m1 + m2 + 3)) where
  next s a :=
    match s.val with
    | 0 => if a = gridPrepAction m1 m2 then some ⟨1, by decide⟩ else none
    | 1 => if a = slot0Action i then some ⟨2, by decide⟩ else none
    | 2 => if a = gridMidAction m1 m2 then some ⟨3, by decide⟩ else none
    | 3 => if a = slot1Action j then some ⟨4, by decide⟩ else none
    | 4 => if a = gridVerifyAction m1 m2 then some ⟨5, by decide⟩ else none
    | _ => none
  cost _ _ := 1

/-- Concrete two-slot problem for grid coordinates `(i, j) : Fin m1 × Fin m2`. -/
def twoSlotGridWorld (m1 m2 : Nat) (i : Fin m1) (j : Fin m2) :
    DetProblem (Fin 6) (Fin (m1 + m2 + 3)) where
  graph := twoSlotGridGraph m1 m2 i j
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 5)

/-- Generic two-slot workflow template `[prep, param 0, mid, param 1, verify]`. -/
def twoSlotWorkflowExpr {A : Type} (prep mid verify : A) : BranchSkillExpr Unit A :=
  .seq (.atom prep)
    (.seq (.param 0)
      (.seq (.atom mid)
        (.seq (.param 1) (.atom verify))))

/-- Concrete two-slot workflow template for `Fin (m1 + m2 + 3)`. -/
def twoSlotTemplate (m1 m2 : Nat) : BranchSkillExpr Unit (Fin (m1 + m2 + 3)) :=
  twoSlotWorkflowExpr (gridPrepAction m1 m2) (gridMidAction m1 m2) (gridVerifyAction m1 m2)

/-- Concrete 5-step plan for grid cell `(i, j)`. -/
def twoSlotPlan (m1 m2 : Nat) (i : Fin m1) (j : Fin m2) : List (Fin (m1 + m2 + 3)) :=
  [gridPrepAction m1 m2, slot0Action i, gridMidAction m1 m2, slot1Action j, gridVerifyAction m1 m2]

/-- Automatic deterministic two-slot parameter binder: discovers `(arg0, arg1)` directly from
    legal transitions over the action alphabet `actions` with zero manual candidate hints. -/
def bindTwoSlotArgs {S A : Type} (P : DetProblem S A) (actions : List A)
    (prep mid verify : A) : Option (A × A) :=
  match P.graph.next P.current prep with
  | none => none
  | some s1 =>
    actions.findSome? fun a0 =>
      match P.graph.next s1 a0 with
      | none => none
      | some s2 =>
        match P.graph.next s2 mid with
        | none => none
        | some s3 =>
          actions.findSome? fun a1 =>
            match P.graph.next s3 a1 with
            | none => none
            | some s4 =>
              match P.graph.next s4 verify with
              | none => none
              | some s5 =>
                if P.desired s5 then some (a0, a1) else none

private theorem list_findSome_eq_some_exists {α β : Type} :
    ∀ (xs : List α) (f : α → Option β) (b : β),
      xs.findSome? f = some b → ∃ x, x ∈ xs ∧ f x = some b
  | [], _, _, h => by simp [List.findSome?] at h
  | x :: xs, f, b, h => by
    unfold List.findSome? at h
    cases hFx : f x with
    | none =>
      rw [hFx] at h
      rcases list_findSome_eq_some_exists xs f b h with ⟨y, hMem, hFy⟩
      exact ⟨y, List.mem_cons_of_mem x hMem, hFy⟩
    | some b' =>
      rw [hFx] at h
      cases h
      exact ⟨x, List.mem_cons_self, hFx⟩

private theorem list_findSome_unique {α β : Type} [DecidableEq α] :
    ∀ (xs : List α) (f : α → Option β) (x0 : α) (b : β),
      x0 ∈ xs → f x0 = some b → (∀ x, x ≠ x0 → f x = none) →
      xs.findSome? f = some b
  | [], _, _, _, hMem, _, _ => by cases hMem
  | x :: xs, f, x0, b, hMem, hHit, hOthers => by
    unfold List.findSome?
    rcases Decidable.em (x = x0) with hEq | hEq
    · subst hEq
      rw [hHit]
    · rw [hOthers x hEq]
      cases hMem with
      | head => exact False.elim (hEq rfl)
      | tail _ hTail => exact list_findSome_unique xs f x0 b hTail hHit hOthers

private theorem bindTwoSlotArgs_sound {S A : Type}
    (P : DetProblem S A) (actions : List A) (prep mid verify a0 a1 : A)
    (hBind : bindTwoSlotArgs P actions prep mid verify = some (a0, a1)) :
    isValidPlan P [prep, a0, mid, a1, verify] = true ∧
    ∃ sFinal : S,
      execBranchSkill P.graph (fun _ => ()) [twoSlotWorkflowExpr prep mid verify]
        [a0, a1] 2 (.call 0) P.current = some (sFinal, [prep, a0, mid, a1, verify]) ∧
      P.desired sFinal = true := by
  unfold bindTwoSlotArgs at hBind
  cases hPrep : P.graph.next P.current prep with
  | none =>
    simp only [hPrep] at hBind
    cases hBind
  | some s1 =>
    simp only [hPrep] at hBind
    rcases list_findSome_eq_some_exists actions _ (a0, a1) hBind with ⟨x0, _, hInner0⟩
    cases hA0 : P.graph.next s1 x0 with
    | none =>
      simp only [hA0] at hInner0
      cases hInner0
    | some s2 =>
      simp only [hA0] at hInner0
      cases hMid : P.graph.next s2 mid with
      | none =>
        simp only [hMid] at hInner0
        cases hInner0
      | some s3 =>
        simp only [hMid] at hInner0
        rcases list_findSome_eq_some_exists actions _ (a0, a1) hInner0 with ⟨x1, _, hInner1⟩
        cases hA1 : P.graph.next s3 x1 with
        | none =>
          simp only [hA1] at hInner1
          cases hInner1
        | some s4 =>
          simp only [hA1] at hInner1
          cases hVer : P.graph.next s4 verify with
          | none =>
            simp only [hVer] at hInner1
            cases hInner1
          | some s5 =>
            simp only [hVer] at hInner1
            cases hDes : P.desired s5 with
            | false =>
              simp only [hDes] at hInner1
              cases hInner1
            | true =>
              simp only [hDes, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hInner1
              rcases hInner1 with ⟨rfl, rfl⟩
              refine ⟨?_, s5, ?_, hDes⟩
              · simp only [isValidPlan, execActions, hPrep, hA0, hMid, hA1, hVer, hDes]
              · simp only [execBranchSkill, execBranchSkillAux, twoSlotWorkflowExpr,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, hPrep, hA0, hMid, hA1, hVer,
                  List.cons_append, List.nil_append]

private theorem bindTwoSlotArgs_grid_complete (m1 m2 : Nat) (i : Fin m1) (j : Fin m2) :
    bindTwoSlotArgs (twoSlotGridWorld m1 m2 i j) (List.finRange (m1 + m2 + 3))
      (gridPrepAction m1 m2) (gridMidAction m1 m2) (gridVerifyAction m1 m2) =
      some (slot0Action i, slot1Action j) := by
  unfold bindTwoSlotArgs
  have hPrep : (twoSlotGridGraph m1 m2 i j).next ⟨0, by decide⟩ (gridPrepAction m1 m2) =
      some ⟨1, by decide⟩ := by
    simp [twoSlotGridGraph]
  simp only [twoSlotGridWorld, hPrep]
  apply list_findSome_unique (List.finRange (m1 + m2 + 3)) _ (slot0Action i)
    (slot0Action i, slot1Action j)
  · exact List.mem_finRange (slot0Action i)
  · have hA0 : (twoSlotGridGraph m1 m2 i j).next ⟨1, by decide⟩ (slot0Action i) =
        some ⟨2, by decide⟩ := by
      simp [twoSlotGridGraph]
    have hMid : (twoSlotGridGraph m1 m2 i j).next ⟨2, by decide⟩ (gridMidAction m1 m2) =
        some ⟨3, by decide⟩ := by
      simp [twoSlotGridGraph]
    simp only [hA0, hMid]
    apply list_findSome_unique (List.finRange (m1 + m2 + 3)) _ (slot1Action j)
      (slot0Action i, slot1Action j)
    · exact List.mem_finRange (slot1Action j)
    · simp only [twoSlotGridGraph, ↓reduceIte]
      rfl
    · intro a1 hNe1
      simp only [twoSlotGridGraph, hNe1, ↓reduceIte]
  · intro a0 hNe0
    simp only [twoSlotGridGraph, hNe0, ↓reduceIte]

private theorem twoSlotTemplate_solves_grid (m1 m2 : Nat) (i : Fin m1) (j : Fin m2) :
    execBranchSkill (twoSlotGridGraph m1 m2 i j) (fun _ => ()) [twoSlotTemplate m1 m2]
      [slot0Action i, slot1Action j] 2 (.call 0) ⟨0, by decide⟩ =
      some (⟨5, by decide⟩, twoSlotPlan m1 m2 i j) := by
  simp only [execBranchSkill, execBranchSkillAux, twoSlotTemplate, twoSlotWorkflowExpr,
    twoSlotGridGraph, twoSlotPlan, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.cons_append, List.nil_append]

private theorem twoSlotPlan_cost_five (m1 m2 : Nat) (i : Fin m1) (j : Fin m2) :
    detExecCost (twoSlotGridGraph m1 m2 i j) ⟨0, by decide⟩ (twoSlotPlan m1 m2 i j) = 5 := by
  simp only [twoSlotPlan, detExecCost, twoSlotGridGraph, ↓reduceIte]

private theorem twoSlotPlan_distinct_fails (m1 m2 : Nat)
    (i1 i2 : Fin m1) (j1 j2 : Fin m2) (hNe : i1 ≠ i2 ∨ j1 ≠ j2) :
    execActions (twoSlotGridGraph m1 m2 i2 j2) ⟨0, by decide⟩ (twoSlotPlan m1 m2 i1 j1) = none := by
  cases hNe with
  | inl hI =>
    have hActNe : slot0Action (m2 := m2) i1 ≠ slot0Action (m2 := m2) i2 := by
      intro hEq
      apply hI
      apply Fin.ext
      exact congrArg (Fin.val (n := m1 + m2 + 3)) hEq
    simp only [twoSlotPlan, execActions, twoSlotGridGraph, ↓reduceIte, hActNe]
  | inr hJ =>
    rcases Decidable.em (slot0Action (m2 := m2) i1 = slot0Action (m2 := m2) i2) with hI | hI
    · have hActNe : slot1Action (m1 := m1) j1 ≠ slot1Action (m1 := m1) j2 := by
        intro hEq
        apply hJ
        apply Fin.ext
        have hVal := congrArg (Fin.val (n := m1 + m2 + 3)) hEq
        dsimp only [slot1Action] at hVal
        omega
      simp only [twoSlotPlan, execActions, twoSlotGridGraph, ↓reduceIte, hI, hActNe]
    · simp only [twoSlotPlan, execActions, twoSlotGridGraph, ↓reduceIte, hI]

private theorem natBitWidth_grid_ge_three (m1 m2 : Nat) (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) :
    3 ≤ natBitWidth (m1 + m2 + 3) := by
  unfold natBitWidth
  have hNot : ¬ m1 + m2 + 3 ≤ 1 := by omega
  simp only [hNot, ↓reduceIte]
  have hLe : 2 ^ 2 ≤ m1 + m2 + 3 - 1 := by omega
  have hLog : 2 ≤ Nat.log2 (m1 + m2 + 3 - 1) := (Nat.le_log2 (by omega)).2 hLe
  omega

private theorem twoSlot_mdl_replicate (actionBits obsBits : Nat) (m1 m2 : Nat) :
    branchFamilyTotalMdlBits actionBits obsBits [twoSlotTemplate m1 m2]
        (List.replicate (m1 * m2) (0, 2)) =
      branchLibBits actionBits obsBits [twoSlotTemplate m1 m2] +
        (m1 * m2) * branchInvocationBits actionBits 0 2 := by
  unfold branchFamilyTotalMdlBits
  congr 1
  generalize m1 * m2 = n
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.succ_mul]
    omega

private theorem twoSlotTemplate_beats_flat_grid (m1 m2 actionBits obsBits : Nat)
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hAct : 2 ≤ actionBits) :
    branchLibBits actionBits obsBits [twoSlotTemplate m1 m2] +
        (m1 * m2) * branchInvocationBits actionBits 0 2 <
      (m1 * m2) * flatBits actionBits 5 := by
  have hLib :
      branchLibBits actionBits obsBits [twoSlotTemplate m1 m2] = 26 + 3 * actionBits := by
    have hG0 : eliasGammaBits 0 = 1 := rfl
    have hG1 : eliasGammaBits 1 = 3 := rfl
    simp only [branchLibBits, branchLibEntryBits, twoSlotTemplate, twoSlotWorkflowExpr,
      branchExprBits, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hG0, hG1]
    omega
  have hInv : branchInvocationBits actionBits 0 2 = 7 + 2 * actionBits := by
    have hG0 : eliasGammaBits 0 = 1 := rfl
    have hG2 : eliasGammaBits 2 = 3 := by decide
    unfold branchInvocationBits
    rw [hG0, hG2]
  have hFlat : flatBits actionBits 5 = 10 + 5 * actionBits := by
    unfold flatBits
    omega
  rw [hLib, hInv, hFlat]
  have hM : 4 ≤ m1 * m2 := by
    have h1 : 2 * 2 ≤ m1 * 2 := Nat.mul_le_mul_right 2 hm1
    have h2 : m1 * 2 ≤ m1 * m2 := Nat.mul_le_mul_left m1 hm2
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hM
  rw [hr]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hAct
  have hLhsMul : (r + 4) * (7 + 2 * (b + 2)) = 2 * (r * b) + 11 * r + 8 * b + 44 := by
    have hRight : 7 + 2 * (b + 2) = 2 * b + 11 := by omega
    rw [hRight, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hAssoc : r * (2 * b) = 2 * (r * b) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
    omega
  have hRhsMul : (r + 4) * (10 + 5 * (b + 2)) = 5 * (r * b) + 20 * r + 20 * b + 80 := by
    have hRight : 10 + 5 * (b + 2) = 5 * b + 20 := by omega
    rw [hRight, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hAssoc : r * (5 * b) = 5 * (r * b) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r 5, Nat.mul_assoc]
    omega
  omega

/-!
## 4. Minimal Sub-Skill Blame Localization vs. Whole-Chain Eviction
-/

/-- Deterministic verdict classifying which stage(s) of a two-stage composite skill
    `seq(subA, subB)` failed relative to intermediate postcondition `midOk` and goal `desired`. -/
inductive BlameVerdict : Type where
  | healthy
  | blameFirst
  | blameSecond
  | blameBoth
  deriving DecidableEq

/-- Localize failure in a two-stage composite skill `subA ++ subB` using decidable
    intermediate stage postcondition `midOk` and terminal goal predicate `desired`.
    Halts at stage 0 whenever `subA` fails or violates `midOk` (never running `subB`
    from a corrupted intermediate state), aligning with `localizeCompositeSkillBlame`. -/
def localizeCompositeBlame {S A : Type}
    (G : DetGraph S A) (midOk desired : S → Bool) (s0 : S)
    (subA subB : List A) : BlameVerdict :=
  match execActions G s0 subA with
  | none => .blameFirst
  | some sMid =>
    if midOk sMid then
      match execActions G sMid subB with
      | none => .blameSecond
      | some sGoal => if desired sGoal then .healthy else .blameSecond
    else
      .blameFirst

/-- Minimal blame-driven repair: evict only the blamed stage(s), preserving verified-healthy
    `subA` on `.blameSecond` and provisionally retaining unreached `subB` on `.blameFirst`
    pending re-verification after `subA` is repaired. -/
def minimalBlameRepair {A : Type} (subA subB : List A) : BlameVerdict → List (List A)
  | .healthy => [subA, subB]
  | .blameFirst => [subB]
  | .blameSecond => [subA]
  | .blameBoth => []

/-- Coarse whole-chain eviction baseline: wipe both sub-skills whenever the composite fails. -/
def wholeChainEviction {A : Type} (subA subB : List A) : BlameVerdict → List (List A)
  | .healthy => [subA, subB]
  | .blameFirst => []
  | .blameSecond => []
  | .blameBoth => []

/-- Exact re-discovery cost under minimal blame-localized repair. -/
def minimalRepairCost (rediscoverA rediscoverB : Nat) : BlameVerdict → Nat
  | .healthy => 0
  | .blameFirst => rediscoverA
  | .blameSecond => rediscoverB
  | .blameBoth => rediscoverA + rediscoverB

/-- Exact re-discovery cost under whole-chain eviction. -/
def wholeChainRecoveryCost (rediscoverA rediscoverB : Nat) : BlameVerdict → Nat
  | .healthy => 0
  | _ => rediscoverA + rediscoverB

private theorem execActions_append_asi {S A : Type} (G : DetGraph S A) :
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
    | some s' => exact execActions_append_asi G rest l2 s'

private theorem localizeCompositeBlame_healthy_sound {S A : Type}
    (G : DetGraph S A) (midOk desired : S → Bool) (s0 : S) (subA subB : List A)
    (hH : localizeCompositeBlame G midOk desired s0 subA subB = .healthy) :
    ∃ sMid sGoal : S,
      execActions G s0 subA = some sMid ∧
      midOk sMid = true ∧
      execActions G sMid subB = some sGoal ∧
      execActions G s0 (subA ++ subB) = some sGoal ∧
      desired sGoal = true := by
  unfold localizeCompositeBlame at hH
  cases hA : execActions G s0 subA with
  | none =>
    simp only [hA] at hH
    cases hH
  | some sMid =>
    simp only [hA] at hH
    cases hMid : midOk sMid with
    | false =>
      simp only [hMid, Bool.false_eq_true, ↓reduceIte] at hH
      cases hH
    | true =>
      simp only [hMid, ↓reduceIte] at hH
      cases hB : execActions G sMid subB with
      | none =>
        simp only [hB] at hH
        cases hH
      | some sGoal =>
        simp only [hB] at hH
        cases hDes : desired sGoal with
        | false =>
          simp only [hDes, Bool.false_eq_true, ↓reduceIte] at hH
          cases hH
        | true =>
          refine ⟨sMid, sGoal, rfl, hMid, hB, ?_, hDes⟩
          rw [execActions_append_asi, hA]
          exact hB

private theorem localizeCompositeBlame_blameSecond_sound {S A : Type}
    (G : DetGraph S A) (midOk desired : S → Bool) (s0 sMid : S) (subA subB : List A)
    (hA : execActions G s0 subA = some sMid)
    (hMid : midOk sMid = true)
    (hBFail : ∀ sGoal : S, execActions G sMid subB = some sGoal → desired sGoal = false) :
    localizeCompositeBlame G midOk desired s0 subA subB = .blameSecond ∧
    minimalBlameRepair subA subB .blameSecond = [subA] ∧
    (minimalBlameRepair subA subB .blameSecond).length = 1 ∧
    (wholeChainEviction subA subB .blameSecond).length = 0 ∧
    ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
      minimalRepairCost rediscoverA rediscoverB .blameSecond <
        wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond := by
  have hVerdict : localizeCompositeBlame G midOk desired s0 subA subB = .blameSecond := by
    unfold localizeCompositeBlame
    simp only [hA, hMid, ↓reduceIte]
    cases hB : execActions G sMid subB with
    | none => rfl
    | some sGoal =>
      have hDes := hBFail sGoal hB
      simp only [hDes, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hVerdict, rfl, rfl, rfl, ?_⟩
  intro rediscoverA rediscoverB hPos
  simp only [minimalRepairCost, wholeChainRecoveryCost]
  omega

/-- Concrete two-stage deployment action alphabet (`v1` vs shifted `v2` deploy stage). -/
inductive DeployAction : Type where
  | build
  | test
  | deployV1
  | healthV1
  | deployV2
  | healthV2
  deriving DecidableEq

/-- Intermediate stage postcondition: artifact is built and tested (`state = 2`). -/
def deployMidOk (s : Fin 5) : Bool :=
  decide (s.val = 2)

/-- Terminal goal predicate: service is deployed and healthy (`state = 4`). -/
def deployDesired (s : Fin 5) : Bool :=
  decide (s.val = 4)

/-- Stage-1 sub-skill `build -> test` (invariant across `v1` and `v2`). -/
def deploySubA : List DeployAction :=
  [.build, .test]

/-- Stage-2 sub-skill for deployment regime `v1`. -/
def deploySubBv1 : List DeployAction :=
  [.deployV1, .healthV1]

/-- Replacement Stage-2 sub-skill for shifted deployment regime `v2`. -/
def deploySubBv2 : List DeployAction :=
  [.deployV2, .healthV2]

/-- Deployment graph under regime `v1`: `0 -build-> 1 -test-> 2 -deployV1-> 3 -healthV1-> 4`. -/
def deployV1Graph : DetGraph (Fin 5) DeployAction where
  next s a :=
    match s.val, a with
    | 0, .build => some ⟨1, by decide⟩
    | 1, .test => some ⟨2, by decide⟩
    | 2, .deployV1 => some ⟨3, by decide⟩
    | 3, .healthV1 => some ⟨4, by decide⟩
    | _, _ => none
  cost _ _ := 1

/-- Shifted deployment graph under regime `v2`: Stage 1 (`build -> test`) stays intact while
    Stage 2 requires `deployV2 -> healthV2` (`deployV1` fails closed). -/
def deployV2Graph : DetGraph (Fin 5) DeployAction where
  next s a :=
    match s.val, a with
    | 0, .build => some ⟨1, by decide⟩
    | 1, .test => some ⟨2, by decide⟩
    | 2, .deployV2 => some ⟨3, by decide⟩
    | 3, .healthV2 => some ⟨4, by decide⟩
    | _, _ => none
  cost _ _ := 1

/-- Deployment problem under regime `v1`. -/
def deployV1World : DetProblem (Fin 5) DeployAction where
  graph := deployV1Graph
  current := ⟨0, by decide⟩
  desired := deployDesired

/-- Shifted deployment problem under regime `v2`. -/
def deployV2World : DetProblem (Fin 5) DeployAction where
  graph := deployV2Graph
  current := ⟨0, by decide⟩
  desired := deployDesired

/-!
## 5. Headline Theorem (`Link.autonomous_skill_indexing_multislot_and_blame_sound`)
-/

/-- **Theorem 31 (`autonomous_skill_indexing_multislot_and_blame_sound`)**:
    1. *Zero-`familyId` Structural Signature Indexing & Logarithmic BST Lookup Soundness*:
       - `structuralSignature` is invariant across structurally equivalent initial states
         (agreeing on `obsCode` and legal action masks), separates concrete distinct worlds
         `sigGraphAlpha` and `sigGraphBeta` (`sigAlphaKey ≠ sigBetaKey`), and indexes both into
         BST-ordered `sigWitnessTree` with exact `indexLookup` retrieval (zero manual `familyId`).
       - For every `SkillIndexTree V` and signature key `k`, `indexLookupSteps t k ≤ indexHeight t + 1`.
       - For every BST-ordered tree `t`, any member `(k, v)` resolves via `indexLookup t k = some v`,
         `indexInsert k v t` preserves `IsBstOrdered`, looks up `k` to `some v`, and leaves every
         distinct key `q ≠ k` unchanged.
       - For every `h ≥ 3` and every `valFn : Nat → V`, `balancedIndex valFn h` is BST-ordered
         with `indexNodeCount = 2 ^ h - 1`, `indexHeight = h`, exact lookup `some (valFn k)` for
         every `1 ≤ k ≤ 2 ^ h - 1`, and strict exponential step separation
         `indexLookupSteps (balancedIndex valFn h) k ≤ h + 1 < 2 ^ h - 1`.
    2. *Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Converse*:
       - Indexed Win Regime: whenever `2 ≤ N`, `w.localStepWeight * lookupSteps < oraclePerTaskCost`,
         and Task-1 screening + lookup overhead clears `(N - 1) * (oraclePerTaskCost - w.localStepWeight * lookupSteps)`,
         `honestIndexedBatchCost < rawBatchCost`.
       - Bloat Converse: whenever `2 ≤ N` and `oraclePerTaskCost < w.localStepWeight * libSize`,
         unindexed linear scanning is strictly worse than querying the raw proposer on every task
         (`rawBatchCost < linearScanBatchCost`).
       - Concrete 31-skill (`h = 5`) balanced-index witness simultaneously achieving
         `honestIndexedBatchCost < rawBatchCost < linearScanBatchCost` for every `N ≥ 2` and every `k`.
    3. *Deterministic Multi-Slot Parameter Binding (`param(0), param(1)`)*:
       - Universal soundness of `bindTwoSlotArgs`: any discovered `(a0, a1)` yields a verified
         5-step `isValidPlan` and live `execBranchSkill` execution reaching a desired goal state.
       - For every `m1 ≥ 2, m2 ≥ 2`, `3 ≤ natBitWidth (m1 + m2 + 3)`, and for EVERY `(i, j) : Fin m1 × Fin m2`,
         `bindTwoSlotArgs` discovers `(slot0Action i, slot1Action j)` automatically from `List.finRange`
         (zero caller hints), `twoSlotTemplate m1 m2` solves `twoSlotGridWorld m1 m2 i j` at exact
         `detExecCost = 5` and `isValidPlan = true`, distinct grid cells' flat plans fail on each
         other, and conditioned on fixed out-of-band family size `m1 * m2` (matching the fixed-`m1 * m2`
         flat baseline where any shared `eliasGammaBits (m1 * m2)` header cancels identically, and
         noting `twoSlotTemplate` uses `O = Unit` with zero observation-dependent nodes), storing
         the single 2-slot template plus `m1 * m2` invocations strictly beats `m1 * m2` flat plans
         under exact two-part Kraft-McMillan MDL for all `actionBits ≥ 2`.
    4. *Minimal Sub-Skill Blame Localization vs. Whole-Chain Eviction*:
       - Universal soundness for `.healthy` (implies composite `subA ++ subB` reaches `desired`)
         and `.blameSecond` (where `subA` is verified intact at `midOk sMid = true`, preserving
         `subA` with `1` surviving skill vs `0` for whole-chain eviction and strictly lower recovery
         cost for every `rediscoverA ≥ 1`; on `.blameFirst`, localization halts at the failed
         stage-0 milestone without executing `subB` from a corrupted state and provisionally retains
         unreached `subB` pending re-verification after `subA` is repaired).
       - Concrete shifted deployment witness `(deployV1World, deployV2World)` proving `.healthy`
         on `v1`, `.blameSecond` on `v2` preserving `deploySubA` intact (`execActions = some 2`,
         `deployMidOk 2 = true`), and restored `.healthy` + `isValidPlan = true` after replacing
         only Stage 2 with `deploySubBv2`. -/
theorem autonomous_skill_indexing_multislot_and_blame_sound :
    (((∀ {S1 S2 A : Type} (G1 : DetGraph S1 A) (G2 : DetGraph S2 A)
          (obs1 : S1 → Nat) (obs2 : S2 → Nat) (actions : List A) (s1 : S1) (s2 : S2),
          obs1 s1 = obs2 s2 →
          (∀ a, a ∈ actions → (G1.next s1 a).isSome = (G2.next s2 a).isSome) →
          structuralSignature G1 obs1 actions s1 = structuralSignature G2 obs2 actions s2) ∧
       (sigAlphaKey ≠ sigBetaKey ∧
        IsBstOrdered sigWitnessTree ∧
        indexLookup sigWitnessTree sigAlphaKey = some [⟨0, by decide⟩] ∧
        indexLookup sigWitnessTree sigBetaKey = some [⟨1, by decide⟩])) ∧
     (∀ {V : Type} (t : SkillIndexTree V) (k : Nat),
        indexLookupSteps t k ≤ indexHeight t + 1) ∧
     (∀ {V : Type} (t : SkillIndexTree V) (k : Nat) (v : V),
        IsBstOrdered t →
        (TreeMem k v t → indexLookup t k = some v) ∧
        IsBstOrdered (indexInsert k v t) ∧
        indexLookup (indexInsert k v t) k = some v ∧
        (∀ q : Nat, k ≠ q → indexLookup (indexInsert k v t) q = indexLookup t q)) ∧
     (∀ {V : Type} (valFn : Nat → V) (h : Nat), 3 ≤ h →
        IsBstOrdered (balancedIndex valFn h) ∧
        indexNodeCount (balancedIndex valFn h) = 2 ^ h - 1 ∧
        indexHeight (balancedIndex valFn h) = h ∧
        h + 1 < 2 ^ h - 1 ∧
        (∀ k : Nat, indexLookupSteps (balancedIndex valFn h) k ≤ h + 1 ∧
          indexLookupSteps (balancedIndex valFn h) k < indexNodeCount (balancedIndex valFn h)) ∧
        (∀ k : Nat, 1 ≤ k → k ≤ 2 ^ h - 1 →
          indexLookup (balancedIndex valFn h) k = some (valFn k)))) ∧
    ((∀ (w : JointCostWeights) (N tokensPerCall planSteps screenSteps lookupSteps : Nat),
        2 ≤ N →
        w.localStepWeight * lookupSteps < oraclePerTaskCost w tokensPerCall →
        w.localStepWeight * (screenSteps + lookupSteps) <
          (N - 1) * (oraclePerTaskCost w tokensPerCall - w.localStepWeight * lookupSteps) →
        honestIndexedBatchCost w N tokensPerCall planSteps screenSteps lookupSteps <
          rawBatchCost w N tokensPerCall planSteps) ∧
     (∀ (w : JointCostWeights) (N tokensPerCall planSteps screenSteps libSize : Nat),
        2 ≤ N →
        oraclePerTaskCost w tokensPerCall < w.localStepWeight * libSize →
        rawBatchCost w N tokensPerCall planSteps <
          linearScanBatchCost w N tokensPerCall planSteps screenSteps libSize) ∧
     (∀ (valFn : Nat → Nat) (k N : Nat), 2 ≤ N →
        let tree := balancedIndex valFn 5
        let w : JointCostWeights := ⟨10, 1, 1⟩
        indexNodeCount tree = 31 ∧
        indexLookupSteps tree k ≤ 6 ∧
        honestIndexedBatchCost w N 10 5 4 (indexLookupSteps tree k) < rawBatchCost w N 10 5 ∧
        rawBatchCost w N 10 5 < linearScanBatchCost w N 10 5 4 (indexNodeCount tree))) ∧
    ((∀ {S A : Type} (P : DetProblem S A) (actions : List A) (prep mid verify a0 a1 : A),
        bindTwoSlotArgs P actions prep mid verify = some (a0, a1) →
        isValidPlan P [prep, a0, mid, a1, verify] = true ∧
        ∃ sFinal : S,
          execBranchSkill P.graph (fun _ => ()) [twoSlotWorkflowExpr prep mid verify]
            [a0, a1] 2 (.call 0) P.current = some (sFinal, [prep, a0, mid, a1, verify]) ∧
          P.desired sFinal = true) ∧
     (∀ (m1 m2 : Nat), 2 ≤ m1 → 2 ≤ m2 →
        3 ≤ natBitWidth (m1 + m2 + 3) ∧
        (∀ (i : Fin m1) (j : Fin m2),
          (twoSlotGridWorld m1 m2 i j).desired (twoSlotGridWorld m1 m2 i j).current = false ∧
          bindTwoSlotArgs (twoSlotGridWorld m1 m2 i j) (List.finRange (m1 + m2 + 3))
            (gridPrepAction m1 m2) (gridMidAction m1 m2) (gridVerifyAction m1 m2) =
            some (slot0Action i, slot1Action j) ∧
          execBranchSkill (twoSlotGridGraph m1 m2 i j) (fun _ => ()) [twoSlotTemplate m1 m2]
            [slot0Action i, slot1Action j] 2 (.call 0) ⟨0, by decide⟩ =
            some (⟨5, by decide⟩, twoSlotPlan m1 m2 i j) ∧
          isValidPlan (twoSlotGridWorld m1 m2 i j) (twoSlotPlan m1 m2 i j) = true ∧
          detExecCost (twoSlotGridGraph m1 m2 i j) ⟨0, by decide⟩ (twoSlotPlan m1 m2 i j) = 5) ∧
        (∀ (i1 i2 : Fin m1) (j1 j2 : Fin m2), i1 ≠ i2 ∨ j1 ≠ j2 →
          execActions (twoSlotGridGraph m1 m2 i2 j2) ⟨0, by decide⟩ (twoSlotPlan m1 m2 i1 j1) = none) ∧
        (∀ (actionBits obsBits : Nat), 2 ≤ actionBits →
          branchFamilyTotalMdlBits actionBits obsBits [twoSlotTemplate m1 m2]
            (List.replicate (m1 * m2) (0, 2)) =
            branchLibBits actionBits obsBits [twoSlotTemplate m1 m2] +
              (m1 * m2) * branchInvocationBits actionBits 0 2 ∧
          branchLibBits actionBits obsBits [twoSlotTemplate m1 m2] +
              (m1 * m2) * branchInvocationBits actionBits 0 2 <
            (m1 * m2) * flatBits actionBits 5))) ∧
    ((∀ {S A : Type} (G : DetGraph S A) (midOk desired : S → Bool) (s0 : S)
        (subA subB : List A),
        localizeCompositeBlame G midOk desired s0 subA subB = .healthy →
        ∃ sMid sGoal : S,
          execActions G s0 subA = some sMid ∧
          midOk sMid = true ∧
          execActions G sMid subB = some sGoal ∧
          execActions G s0 (subA ++ subB) = some sGoal ∧
          desired sGoal = true) ∧
     (∀ {S A : Type} (G : DetGraph S A) (midOk desired : S → Bool) (s0 sMid : S)
        (subA subB : List A),
        execActions G s0 subA = some sMid →
        midOk sMid = true →
        (∀ sGoal : S, execActions G sMid subB = some sGoal → desired sGoal = false) →
        localizeCompositeBlame G midOk desired s0 subA subB = .blameSecond ∧
        minimalBlameRepair subA subB .blameSecond = [subA] ∧
        (minimalBlameRepair subA subB .blameSecond).length = 1 ∧
        (wholeChainEviction subA subB .blameSecond).length = 0 ∧
        ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
          minimalRepairCost rediscoverA rediscoverB .blameSecond <
            wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond) ∧
     (localizeCompositeBlame deployV1Graph deployMidOk deployDesired ⟨0, by decide⟩
        deploySubA deploySubBv1 = .healthy ∧
      isValidPlan deployV1World (deploySubA ++ deploySubBv1) = true ∧
      localizeCompositeBlame deployV2Graph deployMidOk deployDesired ⟨0, by decide⟩
        deploySubA deploySubBv1 = .blameSecond ∧
      minimalBlameRepair deploySubA deploySubBv1 .blameSecond = [deploySubA] ∧
      (minimalBlameRepair deploySubA deploySubBv1 .blameSecond).length = 1 ∧
      (wholeChainEviction deploySubA deploySubBv1 .blameSecond).length = 0 ∧
      execActions deployV2Graph ⟨0, by decide⟩ deploySubA = some ⟨2, by decide⟩ ∧
      deployMidOk ⟨2, by decide⟩ = true ∧
      localizeCompositeBlame deployV2Graph deployMidOk deployDesired ⟨0, by decide⟩
        deploySubA deploySubBv2 = .healthy ∧
      isValidPlan deployV2World (deploySubA ++ deploySubBv2) = true ∧
      ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
        minimalRepairCost rediscoverA rediscoverB .blameSecond <
          wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond)) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro S1 S2 A G1 G2 obs1 obs2 actions s1 s2 hObs hLegal
    exact structuralSignature_eq_of_structure G1 G2 obs1 obs2 actions s1 s2 hObs hLegal
  · refine ⟨by decide, ?_, by decide, by decide⟩
    exact indexInsert_preserves_bst sigBetaKey ([⟨1, by decide⟩] : List (Fin 2))
      (indexInsert_preserves_bst sigAlphaKey ([⟨0, by decide⟩] : List (Fin 2))
        (t := (.leaf : SkillIndexTree (List (Fin 2)))) trivial)
  · intro V t k
    exact indexLookupSteps_le_height_succ t k
  · intro V t k v hOrd
    refine ⟨fun hMem => indexLookup_of_mem hOrd hMem, indexInsert_preserves_bst k v hOrd,
      indexLookup_insert_self k v t, fun q hNe => indexLookup_insert_other k q v hNe t⟩
  · intro V valFn h hGe
    have hOrd : IsBstOrdered (balancedIndex valFn h) := balancedIndexAux_bst valFn h 0
    have hCount : indexNodeCount (balancedIndex valFn h) = 2 ^ h - 1 :=
      balancedIndexAux_nodeCount valFn h 0
    have hHeight : indexHeight (balancedIndex valFn h) = h :=
      balancedIndexAux_height valFn h 0
    have hSep : h + 1 < 2 ^ h - 1 := height_succ_lt_two_pow_sub_one h hGe
    refine ⟨hOrd, hCount, hHeight, hSep, ?_, ?_⟩
    · intro k
      have hSteps : indexLookupSteps (balancedIndex valFn h) k ≤ h + 1 := by
        have hLe := indexLookupSteps_le_height_succ (balancedIndex valFn h) k
        omega
      exact ⟨hSteps, by omega⟩
    · intro k hLo hHi
      have hPos : 1 ≤ 2 ^ h := two_pow_pos h
      exact balancedIndexAux_lookup valFn h 0 k (by omega) (by omega)
  · intro w N tokensPerCall planSteps screenSteps lookupSteps hN hStepCheap hAmort
    exact honestIndexedBatchCost_lt_rawBatchCost w N tokensPerCall planSteps screenSteps lookupSteps
      hN hStepCheap hAmort
  · intro w N tokensPerCall planSteps screenSteps libSize hN hBloat
    exact rawBatchCost_lt_linearScanBatchCost w N tokensPerCall planSteps screenSteps libSize
      hN hBloat
  · intro valFn k N hN
    exact balanced_regime_three_way_separation valFn k N hN
  · intro S A P actions prep mid verify a0 a1 hBind
    exact bindTwoSlotArgs_sound P actions prep mid verify a0 a1 hBind
  · intro m1 m2 hm1 hm2
    refine ⟨natBitWidth_grid_ge_three m1 m2 hm1 hm2, ?_, ?_, ?_⟩
    · intro i j
      have hBind := bindTwoSlotArgs_grid_complete m1 m2 i j
      have hExec := twoSlotTemplate_solves_grid m1 m2 i j
      have hValid : isValidPlan (twoSlotGridWorld m1 m2 i j) (twoSlotPlan m1 m2 i j) = true :=
        (bindTwoSlotArgs_sound (twoSlotGridWorld m1 m2 i j) (List.finRange (m1 + m2 + 3))
          (gridPrepAction m1 m2) (gridMidAction m1 m2) (gridVerifyAction m1 m2)
          (slot0Action i) (slot1Action j) hBind).1
      exact ⟨rfl, hBind, hExec, hValid, twoSlotPlan_cost_five m1 m2 i j⟩
    · intro i1 i2 j1 j2 hNe
      exact twoSlotPlan_distinct_fails m1 m2 i1 i2 j1 j2 hNe
    · intro actionBits obsBits hAct
      exact ⟨twoSlot_mdl_replicate actionBits obsBits m1 m2,
        twoSlotTemplate_beats_flat_grid m1 m2 actionBits obsBits hm1 hm2 hAct⟩
  · intro S A G midOk desired s0 subA subB hH
    exact localizeCompositeBlame_healthy_sound G midOk desired s0 subA subB hH
  · intro S A G midOk desired s0 sMid subA subB hA hMid hBFail
    exact localizeCompositeBlame_blameSecond_sound G midOk desired s0 sMid subA subB hA hMid hBFail
  · refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide,
      by decide, ?_⟩
    intro rediscoverA rediscoverB hPos
    simp only [minimalRepairCost, wholeChainRecoveryCost]
    omega

end Link
