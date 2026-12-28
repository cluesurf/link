import Link.UnifiedClosedLoopIntelligence

/-!
# Link.CurriculumComplexityAndDynamicPaging: Coupled Curriculum Complexity, Unguided Non-Stagnation & Dynamic Library Paging

This module unites constructive resolutions of three structural open problems in Link Theory
into a single kernel-checked headline theorem
(`Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`):

1. **Coupled Curriculum DAG Scheduling & Exact Set-Cover Reduction (Open Problem 2):**
   - Formalizes a coupled prerequisite DAG (`CoupledCurriculumDag`) where acquiring prerequisite
     skills unlocks downstream shortcuts (`coupledDagCost`), reducing conditional discovery cost
     from `rawCost` to `unlockedCost`.
   - *Topological Unlock Separation*: on the parameterized coupled dependency chain
     `coupledChainDag m` (`m ≥ 2`), dependency-respecting topological scheduling
     (`topoChainOrder m`) pays linear cost `m`, whereas myopic reverse scheduling
     (`reverseChainOrder m`) pays exponential cost `2 ^ (m + 1) - 3` (`≥ 2 ^ m > m`), with
     even its first target alone costing `2 ^ m`.
   - *Exact Karp-Style Reduction from Finite Set Cover*: defines `SetCoverInstance u`,
     `IsValidSetCover`, `CoupledCurriculumSelection`, `CurriculumUnlocksAll`, and
     `setCoverToCurriculum`, proving exact constructive equivalence for every universe size `u`,
     every instance `inst`, every subset choice `chosen`, and every budget `k`:
     - `CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k ↔ IsValidSetCover inst chosen k`,
     - `(∃ chosen, CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k) ↔ (∃ chosen, IsValidSetCover inst chosen k)`,
     - exact cost-threshold equivalence under `selectionTotalCost` (`≤ k + u` iff all targets unlock),
     plus a concrete 4-element witness separating optimal selection (`k = 2`) from infeasible `k = 1`.

2. **Unguided Non-Stagnation via Genuine Prefix-Free Enumeration & Sharp Percolation Threshold (Open Problem 3):**
   - Upgrades Theorem 33's hand-exhibited `coupledStageExpr k` to a genuine unguided deterministic
     enumerator `enumerateStageCandidateExprs (libLen : Nat)` scanning ALL `libLen * libLen` pairs
     `.seq (.call i []) (.call j [])` (`0 ≤ i, j < libLen`) with zero hardcoded knowledge of which
     library indices solve `coupledStageWorld d (k + 1)`.
   - Proves for EVERY `d ≥ 2`, EVERY `k ≥ 1`, and EVERY `actionBits ≥ 2`:
     - Exact polynomial candidate count `(enumerateStageCandidateExprs (coupledCurriculumLib d k).length).length = k * k`,
     - `unguidedFindStageSolver d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) = some (coupledStageExpr k)`,
       genuinely recovering the exact valid solver (`paramSkillBits = stageDlBudget k`,
       `isValidPlan = true`, exact horizon `2 ^ k * d`, capability `= 1` at every stage `k ≥ 1`),
     - Unrolled unguided bootstrapping `unguidedCurriculumLib d actionBits k = coupledCurriculumLib d k`
       for every `k ≥ 1`,
     - *Sharp Universal Percolation Threshold Converse*: for EVERY `ParamSkillExpr` `e` (arbitrary
       AST depth and nesting of `.atom`, `.seq`, `.param`, `.call`) with
       `paramSkillBits actionBits e < stageDlBudget k`, and EVERY future stage `m ≥ k + 1`,
       executing `e` over `coupledCurriculumLib d k` cannot reach `coupledStageWorld d m`'s goal
       (`desired sEnd = false`, trace length `< 2 ^ k * d ≤ 2 ^ (m - 1) * d`), causing
       `unguidedFindStageSolver` under any sub-threshold budget `< stageDlBudget k` to return `none`
       and permanently plateau across all subsequent stages `m ≥ k + 1`.

3. **Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4):**
   - Formalizes arbitrary stateful deterministic online capacity-`K` paging policies
     (`OnlinePagingPolicy K` with internal state `State : Type` and set-preserving hit semantics),
     concrete LRU skill caching (`runLruCache K`, `lruMisses K`, and explicit inhabitant
     `lruOnlinePolicy K hK : OnlinePagingPolicy K`), and arbitrary clairvoyant offline
     demand-paging executions (`ValidPagingTrace K`).
   - *Exact Deterministic Lower Bound (Adversarial Cyclic Resurfacing of `K + 1` Skills)*:
     for EVERY `K ≥ 1`, EVERY stateful deterministic online policy `pol : OnlinePagingPolicy K`,
     and EVERY phase count `P ≥ 1`, the constructive cruel adversary
     `adversarialSeq pol (P * K) (List.range K)` generates a resurfacing sequence over `{0, ..., K}`
     of length `P * K` on which:
     - `pol` misses on EVERY step (`onlineMisses = P * K`),
     - there exists a clairvoyant offline trace `ValidPagingTrace K (List.range K) seq optMisses`
       with `optMisses ≤ P` and `K * optMisses ≤ onlineMisses` (exact tight `K`-competitive
       deterministic lower bound).
   - *Matching Sleator-Tarjan `K`-Competitive Upper Bound for LRU*:
     for EVERY `K ≥ 1`, EVERY non-stationary request stream `seq : List Nat`, EVERY valid initial
     LRU cache (`cLru0.Nodup ∧ cLru0.length ≤ K`), EVERY offline initial cache (`cOpt0.length ≤ K`),
     and EVERY offline trace `ValidPagingTrace K cOpt0 seq optMisses`:
     - `(runOnlinePolicy (lruOnlinePolicy K hK) cLru0 seq).1 = lruMisses K cLru0 seq` (confirming
       LRU directly inhabits the generalized `OnlinePagingPolicy K` lower-bound class),
     - `ValidPagingTrace K cLru0 seq (lruMisses K cLru0 seq)` (LRU is a valid capacity-`K` policy),
     - `lruMisses K cLru0 seq ≤ K * optMisses + K` (universal `K`-competitive bound for arbitrary
       initial caches),
     - `lruMisses K [] seq ≤ K * optMisses` (strict zero-slack `K`-competitive bound from empty cache).

All proofs are 100% constructive and kernel-checked using only foundational Lean rules
(`propext`, `Quot.sound`) with zero unproven gaps and zero classical choice.

Scope:
- Proves exact topological-vs-myopic exponential separation (`m` vs `2 ^ (m + 1) - 3`) on the
  coupled dependency chain `coupledChainDag m` (`m ≥ 2`), and an exact polynomial-time Karp-style
  logical reduction `setCoverToCurriculum` showing that optimal minimum-cost coupled prerequisite
  selection is at least as hard as finite Set Cover (`CurriculumUnlocksAll ↔ IsValidSetCover`).
  Explicitly notes that `setCoverToCurriculum` reduces Set Cover to the disjunctive-unlocker
  selection model `CoupledCurriculumSelection` (where acquiring any single unlocker in
  `unlockers t` unlocks target `t`), which is distinct from `CoupledCurriculumDag`'s conjunctive
  `.all` prerequisite semantics.
- Proves genuine unguided `O(k ^ 2)` deterministic enumeration non-stagnation across all stages
  `k ≥ 1` on `coupledStageWorld d (k + 1)` together with the sharp universal percolation threshold
  blocking EVERY `ParamSkillExpr` of bit length `< stageDlBudget k` across all future stages
  `m ≥ k + 1`. Explicitly notes that `enumerateStageCandidateExprs` scans the binary two-call
  schema `.seq (.call i []) (.call j [])` (`O(k ^ 2)`) on `coupledStageWorld`, rather than
  general arbitrary-AST / arbitrary-arity prefix-free enumeration over all `ParamSkillExpr` or
  arbitrary uncoupled infinite hierarchies.
- Proves exact matching `K`-competitive lower and upper bounds for stateful deterministic online
  skill paging over arbitrary non-stationary resurfacing task streams (cruel adversary over
  `K + 1` skills vs clairvoyant farthest-in-future offline trace; Sleator-Tarjan phase-partition
  proof for deterministic LRU, witnessed via `lruOnlinePolicy K hK : OnlinePagingPolicy K`).
  Explicitly notes that paging models fixed slot capacity `K` and uniform unit-cost cache misses
  (`1` per miss) over opaque `Nat` skill identifiers without variable-size skill bit-lengths
  (weighted caching) or Kraft/Levin re-synthesis cost weighting.

Does not prove:
- Complexity-class separations such as `P ≠ NP` (the Set-Cover reduction proves exact decision
  equivalence establishing NP-hardness-style reducibility, not a Turing-machine lower bound),
  nor a reduction directly into conjunctive-prerequisite `CoupledCurriculumDag` scheduling.
- General arbitrary-AST / arbitrary-arity prefix-free enumeration across all `ParamSkillExpr`,
  or unguided polynomial-time synthesis on arbitrary uncoupled or adversarial curricula lacking
  bounded conditional description length relative to previously unlocked skills.
- Weighted or variable-size skill caching (where different skills consume different bit capacities
  or incur Kraft/Levin re-synthesis miss costs), randomized paging algorithms (e.g., `O(log K)`
  randomized marking against an oblivious adversary), continuous weights, or stochastic arrival
  processes outside Link Theory's strictly discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 0. Shared Constructive List & Arithmetic Helpers
-/

private theorem list_contains_eq_true_iff {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (l : List α) (x : α) :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons y ys ih =>
    change (match x == y with | true => true | false => ys.contains x) = true ↔ x ∈ y :: ys
    by_cases hEq : x = y
    · subst hEq
      have hBeq : (x == x) = true := beq_iff_eq.mpr rfl
      rw [hBeq]
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · have hBeq : (x == y) = false := beq_false_of_ne hEq
      rw [hBeq]
      dsimp only
      constructor
      · intro h
        exact List.mem_cons_of_mem y (ih.mp h)
      · intro h
        rcases List.mem_cons.mp h with hX | hTl
        · exact False.elim (hEq hX)
        · exact ih.mpr hTl

private theorem nodup_singleton_local {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨(fun h => by cases h), List.nodup_nil⟩

private theorem nodup_filter_local {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hNd => by
    have hPair := List.nodup_cons.mp hNd
    have ih := nodup_filter_local p xs hPair.2
    simp only [List.filter_cons]
    cases p a with
    | false => exact ih
    | true =>
      exact List.nodup_cons.mpr ⟨fun hMem => hPair.1 (List.mem_filter.mp hMem).1, ih⟩

private theorem nodup_take_local {α : Type} :
    ∀ (k : Nat) (l : List α), l.Nodup → (l.take k).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, [], _ => List.nodup_nil
  | k + 1, a :: xs, hNd => by
    have hPair := List.nodup_cons.mp hNd
    have ih := nodup_take_local k xs hPair.2
    simp only [List.take_succ_cons]
    exact List.nodup_cons.mpr ⟨fun hMem => hPair.1 (List.mem_of_mem_take hMem), ih⟩

private theorem nodup_not_mem_erase_local (a : Nat) :
    ∀ (l : List Nat), l.Nodup → a ∉ l.erase a
  | [], _ => List.not_mem_nil
  | b :: bs, hNd => by
    have hPair := List.nodup_cons.mp hNd
    by_cases hEq : b = a
    · subst hEq
      have hEr : (b :: bs).erase b = bs := by simp
      rw [hEr]
      exact hPair.1
    · have hBeq : (b == a) = false := beq_false_of_ne hEq
      have hEr : (b :: bs).erase a = b :: bs.erase a := by simp [hBeq]
      rw [hEr]
      intro hM
      rcases List.mem_cons.mp hM with hBA | hIn
      · exact hEq hBA.symm
      · exact nodup_not_mem_erase_local a bs hPair.2 hIn

private theorem length_erase_of_mem_local (a : Nat) :
    ∀ (l : List Nat), a ∈ l → (l.erase a).length + 1 = l.length
  | [], h => by cases h
  | b :: bs, hIn => by
    by_cases hEq : b = a
    · subst hEq
      have hEr : (b :: bs).erase b = bs := by simp
      rw [hEr]
      rfl
    · have hBeq : (b == a) = false := beq_false_of_ne hEq
      have hEr : (b :: bs).erase a = b :: bs.erase a := by simp [hBeq]
      rw [hEr]
      rcases List.mem_cons.mp hIn with hAB | hTl
      · exact False.elim (hEq hAB.symm)
      · have ih := length_erase_of_mem_local a bs hTl
        simp only [List.length_cons]
        omega

private theorem mem_erase_of_ne_local {x a : Nat} (hNe : x ≠ a) :
    ∀ (l : List Nat), x ∈ l → x ∈ l.erase a
  | [], h => by cases h
  | b :: bs, hIn => by
    by_cases hEq : b = a
    · subst hEq
      have hEr : (b :: bs).erase b = bs := by simp
      rw [hEr]
      rcases List.mem_cons.mp hIn with hXB | hTl
      · exact False.elim (hNe hXB)
      · exact hTl
    · have hBeq : (b == a) = false := beq_false_of_ne hEq
      have hEr : (b :: bs).erase a = b :: bs.erase a := by simp [hBeq]
      rw [hEr]
      rcases List.mem_cons.mp hIn with rfl | hTl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (mem_erase_of_ne_local hNe bs hTl)

private theorem nodup_append_singleton_local {α : Type} :
    ∀ (l : List α) (x : α), l.Nodup → x ∉ l → (l ++ [x]).Nodup
  | [], _, _, _ => nodup_singleton_local _
  | a :: xs, x, hNd, hNotIn => by
    have hPair := List.nodup_cons.mp hNd
    have hAx : a ≠ x := fun hEq => hNotIn (hEq ▸ List.mem_cons_self)
    have hXNotXs : x ∉ xs := fun hM => hNotIn (List.mem_cons_of_mem a hM)
    have ih := nodup_append_singleton_local xs x hPair.2 hXNotXs
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hM
    rcases List.mem_append.mp hM with hInXs | hInSing
    · exact hPair.1 hInXs
    · exact hAx (List.mem_singleton.mp hInSing)

private theorem nodup_range_local : ∀ (n : Nat), (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    refine nodup_append_singleton_local (List.range n) n (nodup_range_local n) ?_
    intro hIn
    have hLt := List.mem_range.mp hIn
    omega

private theorem log2_mono {a b : Nat} (hLe : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a' =>
    have hbPos : b ≠ 0 := by omega
    have haPow : 2 ^ Nat.log2 (a' + 1) ≤ a' + 1 :=
      (Nat.le_log2 (Nat.succ_ne_zero a')).1 (Nat.le_refl _)
    have hbPow : 2 ^ Nat.log2 (a' + 1) ≤ b := Nat.le_trans haPow hLe
    exact (Nat.le_log2 hbPos).2 hbPow

private theorem pow2_split_pred (k : Nat) (hk : 1 ≤ k) :
    2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ kp =>
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    omega

private theorem pow2_lt_pow2 {a b : Nat} (hLt : a < b) : 2 ^ a < 2 ^ b := by
  have hLe : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hLt
  have hSucc : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by
    rw [Nat.pow_succ]
    omega
  have hPos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

/-!
## 1. Coupled Curriculum DAG Scheduling & Exact Set-Cover Reduction (Open Problem 2)
-/

/-- A coupled curriculum DAG over tasks `0 .. numTasks - 1`:
    solving all prerequisite tasks in `prereqs t` unlocks a shortcut dropping task `t`'s
    discovery cost from `rawCost t` to `unlockedCost t`. -/
structure CoupledCurriculumDag where
  numTasks : Nat
  prereqs : Nat → List Nat
  rawCost : Nat → Nat
  unlockedCost : Nat → Nat

/-- Whether every prerequisite of task `t` is already in the solved library `solved`. -/
def prereqsSatisfied (dag : CoupledCurriculumDag) (solved : List Nat) (t : Nat) : Bool :=
  (dag.prereqs t).all (fun p => solved.contains p)

/-- Conditional discovery cost of task `t` given previously solved task list `solved`. -/
def taskConditionalCost (dag : CoupledCurriculumDag) (solved : List Nat) (t : Nat) : Nat :=
  if prereqsSatisfied dag solved t then dag.unlockedCost t else dag.rawCost t

/-- Cumulative coupled discovery cost of executing `order` starting from solved set `solved`. -/
def coupledDagCostAux (dag : CoupledCurriculumDag) : List Nat → List Nat → Nat
  | _, [] => 0
  | solved, t :: rest =>
    taskConditionalCost dag solved t + coupledDagCostAux dag (t :: solved) rest

/-- Total coupled curriculum cost of schedule `order` starting from an empty skill library. -/
def coupledDagCost (dag : CoupledCurriculumDag) (order : List Nat) : Nat :=
  coupledDagCostAux dag [] order

/-- Parameterized coupled dependency chain of length `m`:
    - Task `0` has no prerequisites and unit cost `1`.
    - Each task `t + 1` depends on prerequisite `t`, costing `1` once `t` is solved and
      exponential raw cost `2 ^ (t + 2)` if attempted myopically before `t`. -/
def coupledChainDag (m : Nat) : CoupledCurriculumDag where
  numTasks := m
  prereqs := fun t => if t = 0 then [] else [t - 1]
  rawCost := fun t => if t = 0 then 1 else 2 ^ (t + 1)
  unlockedCost := fun _ => 1

/-- Dependency-respecting topological schedule `[0, 1, ..., m - 1]`. -/
def topoChainOrder (m : Nat) : List Nat :=
  List.range m

/-- Myopic reverse schedule `[m - 1, m - 2, ..., 0]` tackling the highest task first. -/
def reverseChainOrder (m : Nat) : List Nat :=
  (List.range m).reverse

private theorem list_range_rev_aux (n : Nat) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem topoChain_cost_from (m : Nat) :
    ∀ (k : Nat) (solved : List Nat),
      (∀ t, t < k → t ∈ solved) →
      ∀ (rem : Nat),
        coupledDagCostAux (coupledChainDag m) solved ((List.range rem).map (fun i => k + i)) = rem
  | _, _, _, 0 => rfl
  | k, solved, hCov, rem + 1 => by
    have hMap :
        (List.range (rem + 1)).map (fun i => k + i) =
          k :: (List.range rem).map (fun i => (k + 1) + i) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro x _
      dsimp only [Function.comp]
      omega
    rw [hMap]
    unfold coupledDagCostAux
    have hSat : prereqsSatisfied (coupledChainDag m) solved k = true := by
      unfold prereqsSatisfied coupledChainDag
      cases k with
      | zero => rfl
      | succ p =>
        have hNe : p + 1 ≠ 0 := Nat.succ_ne_zero p
        simp only [hNe, ↓reduceIte, Nat.add_sub_cancel, List.all_cons, List.all_nil, Bool.and_true]
        exact (list_contains_eq_true_iff solved p).mpr (hCov p (Nat.lt_succ_self p))
    have hTask : taskConditionalCost (coupledChainDag m) solved k = 1 := by
      unfold taskConditionalCost
      rw [hSat]
      rfl
    rw [hTask]
    have hCovNext : ∀ t, t < k + 1 → t ∈ k :: solved := by
      intro t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hLt | hEq
      · exact List.mem_cons_of_mem k (hCov t hLt)
      · rw [hEq]
        exact List.mem_cons_self
    rw [topoChain_cost_from m (k + 1) (k :: solved) hCovNext rem]
    omega

private theorem coupledChainDag_topo_cost (m : Nat) :
    coupledDagCost (coupledChainDag m) (topoChainOrder m) = m := by
  unfold coupledDagCost topoChainOrder
  have hId : List.range m = (List.range m).map (fun i => 0 + i) := by
    have hFun : (fun i : Nat => 0 + i) = id := by
      funext i
      exact Nat.zero_add i
    rw [hFun, List.map_id]
  rw [hId]
  exact topoChain_cost_from m 0 [] (fun _ h => False.elim (Nat.not_lt_zero _ h)) m

private theorem reverseChain_cost_from (m : Nat) :
    ∀ (k : Nat) (solved : List Nat),
      (∀ t, t ∈ solved → k ≤ t) →
      coupledDagCostAux (coupledChainDag m) solved (List.range k).reverse =
        if k = 0 then 0 else if k = 1 then 1 else 2 ^ (k + 1) - 3
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | k + 2, solved, hAbove => by
    rw [list_range_rev_aux (k + 1)]
    unfold coupledDagCostAux
    have hNotIn : k ∉ solved := by
      intro hMem
      have hGe := hAbove k hMem
      omega
    have hSatFalse : prereqsSatisfied (coupledChainDag m) solved (k + 1) = false := by
      unfold prereqsSatisfied coupledChainDag
      have hNe : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hNe, ↓reduceIte, Nat.add_sub_cancel, List.all_cons, List.all_nil, Bool.and_true]
      cases hC : solved.contains k with
      | false => rfl
      | true =>
        exact False.elim (hNotIn ((list_contains_eq_true_iff solved k).mp hC))
    have hTask : taskConditionalCost (coupledChainDag m) solved (k + 1) = 2 ^ (k + 2) := by
      unfold taskConditionalCost
      rw [hSatFalse]
      unfold coupledChainDag
      have hNe : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [Bool.false_eq_true, ↓reduceIte, hNe]
    rw [hTask]
    have hAboveNext : ∀ t, t ∈ (k + 1) :: solved → k + 1 ≤ t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hOld
      · exact Nat.le_refl _
      · have hGe := hAbove t hOld
        omega
    rw [reverseChain_cost_from m (k + 1) ((k + 1) :: solved) hAboveNext]
    cases k with
    | zero => decide
    | succ r =>
      have hNe0 : r + 2 ≠ 0 := by omega
      have hNe1 : r + 2 ≠ 1 := by omega
      have hNe0' : r + 3 ≠ 0 := by omega
      have hNe1' : r + 3 ≠ 1 := by omega
      simp only [hNe0, hNe1, hNe0', hNe1', ↓reduceIte]
      have hPow : 2 ^ (r + 4) = 2 ^ (r + 3) + 2 ^ (r + 3) := by
        rw [Nat.pow_succ]
        omega
      have hGe4 : 4 ≤ 2 ^ (r + 3) := by
        have h2 : 2 ^ 2 ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans (by decide) h2
      have hEq1 : r + 1 + 2 = r + 3 := by omega
      have hEq2 : r + 1 + 2 + 1 = r + 4 := by omega
      have hEq3 : r + 1 + 1 + 1 = r + 3 := by omega
      rw [hEq1, hEq2, hEq3]
      omega

private theorem coupledChainDag_reverse_cost (m : Nat) (hm : 2 ≤ m) :
    coupledDagCost (coupledChainDag m) (reverseChainOrder m) = 2 ^ (m + 1) - 3 ∧
    2 ^ m < coupledDagCost (coupledChainDag m) (reverseChainOrder m) ∧
    m < 2 ^ m := by
  have hCost : coupledDagCost (coupledChainDag m) (reverseChainOrder m) = 2 ^ (m + 1) - 3 := by
    unfold coupledDagCost reverseChainOrder
    rw [reverseChain_cost_from m m [] (fun _ h => by cases h)]
    have hNe0 : m ≠ 0 := by omega
    have hNe1 : m ≠ 1 := by omega
    simp only [hNe0, hNe1, ↓reduceIte]
  have hPowSucc : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
    rw [Nat.pow_succ]
    omega
  have hGe4 : 4 ≤ 2 ^ m := by
    have h2 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    exact Nat.le_trans (by decide) h2
  have hLin : m < 2 ^ m := by
    clear hm hCost hPowSucc hGe4
    induction m with
    | zero => exact Nat.zero_lt_one
    | succ r ih =>
      have hP : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
        rw [Nat.pow_succ]
        omega
      have hPos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
  refine ⟨hCost, ?_, hLin⟩
  omega

/-- Finite Set-Cover instance over universe `Fin u` with subset family `sets`. -/
structure SetCoverInstance (u : Nat) where
  sets : List (List (Fin u))

/-- A list of subset indices `chosen` is a valid set cover of `inst` of size `≤ k`. -/
def IsValidSetCover {u : Nat} (inst : SetCoverInstance u) (chosen : List Nat) (k : Nat) : Prop :=
  chosen.length ≤ k ∧
  (∀ i, i ∈ chosen → i < inst.sets.length) ∧
  (∀ x : Fin u, ∃ i, i ∈ chosen ∧ ∃ s, inst.sets[i]? = some s ∧ x ∈ s)

/-- A coupled curriculum selection instance with `numPrereqs` selectable prerequisite tasks
    and `numTargets` downstream target tasks. Acquiring any prerequisite `i ∈ unlockers t`
    unlocks target `t`. -/
structure CoupledCurriculumSelection (numTargets : Nat) where
  numPrereqs : Nat
  prereqCost : Nat → Nat
  unlockers : Fin numTargets → List Nat

/-- Total cost of acquiring prerequisite selection `chosen`. -/
def selectionPrereqCost {numTargets : Nat} (prob : CoupledCurriculumSelection numTargets)
    (chosen : List Nat) : Nat :=
  (chosen.map prob.prereqCost).sum

/-- Prerequisite selection `chosen` unlocks every downstream target within prerequisite
    budget `budget`. -/
def CurriculumUnlocksAll {numTargets : Nat} (prob : CoupledCurriculumSelection numTargets)
    (chosen : List Nat) (budget : Nat) : Prop :=
  selectionPrereqCost prob chosen ≤ budget ∧
  (∀ i, i ∈ chosen → i < prob.numPrereqs) ∧
  (∀ t : Fin numTargets, ∃ i, i ∈ chosen ∧ i ∈ prob.unlockers t)

/-- Discovery cost of target `t` given selected prerequisites `chosen`:
    `1` when unlocked by at least one prerequisite in `chosen`, otherwise `rawPenalty`. -/
def targetDiscoveryCost {numTargets : Nat} (prob : CoupledCurriculumSelection numTargets)
    (chosen : List Nat) (rawPenalty : Nat) (t : Fin numTargets) : Nat :=
  if (prob.unlockers t).any (fun i => chosen.contains i) then 1 else rawPenalty

/-- Total curriculum cost: prerequisite acquisition cost plus downstream target costs. -/
def selectionTotalCost {numTargets : Nat} (prob : CoupledCurriculumSelection numTargets)
    (chosen : List Nat) (rawPenalty : Nat) : Nat :=
  selectionPrereqCost prob chosen +
    ((List.finRange numTargets).map (targetDiscoveryCost prob chosen rawPenalty)).sum

/-- Exact Karp-style reduction mapping any `SetCoverInstance u` to a
    `CoupledCurriculumSelection u`: prerequisite `i` corresponds to subset `inst.sets[i]`
    at unit cost `1`, and target `x : Fin u` is unlocked by all indices `i` whose subset
    contains `x`. -/
def setCoverToCurriculum {u : Nat} (inst : SetCoverInstance u) : CoupledCurriculumSelection u where
  numPrereqs := inst.sets.length
  prereqCost := fun _ => 1
  unlockers := fun x =>
    (List.range inst.sets.length).filter (fun i =>
      match inst.sets[i]? with
      | none => false
      | some s => s.any (fun y => decide (y.val = x.val)))

private theorem sum_map_const_one {α : Type} :
    ∀ (l : List α), (l.map (fun _ => (1 : Nat))).sum = l.length
  | [] => rfl
  | _ :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const_one xs]
    omega

private theorem mem_unlockers_setCoverToCurriculum {u : Nat} (inst : SetCoverInstance u)
    (x : Fin u) (i : Nat) :
    i ∈ (setCoverToCurriculum inst).unlockers x ↔
      i < inst.sets.length ∧ ∃ s, inst.sets[i]? = some s ∧ x ∈ s := by
  unfold setCoverToCurriculum
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hLt, hMatch⟩
    refine ⟨hLt, ?_⟩
    cases hGet : inst.sets[i]? with
    | none =>
      rw [hGet] at hMatch
      cases hMatch
    | some s =>
      rw [hGet] at hMatch
      rcases List.any_eq_true.mp hMatch with ⟨y, hyS, hyEq⟩
      have hFin : y = x := Fin.ext (of_decide_eq_true hyEq)
      subst hFin
      exact ⟨s, rfl, hyS⟩
  · rintro ⟨hLt, s, hGet, hMem⟩
    refine ⟨hLt, ?_⟩
    rw [hGet]
    exact List.any_eq_true.mpr ⟨x, hMem, decide_eq_true rfl⟩

private theorem setCoverToCurriculum_equiv {u : Nat} (inst : SetCoverInstance u)
    (chosen : List Nat) (k : Nat) :
    CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k ↔
      IsValidSetCover inst chosen k := by
  unfold CurriculumUnlocksAll IsValidSetCover selectionPrereqCost
  have hCost : (chosen.map (setCoverToCurriculum inst).prereqCost).sum = chosen.length :=
    sum_map_const_one chosen
  rw [hCost]
  constructor
  · rintro ⟨hLen, hValid, hUnl⟩
    refine ⟨hLen, hValid, ?_⟩
    intro x
    rcases hUnl x with ⟨i, hiCh, hiUnl⟩
    have hM := (mem_unlockers_setCoverToCurriculum inst x i).mp hiUnl
    exact ⟨i, hiCh, hM.2⟩
  · rintro ⟨hLen, hValid, hCov⟩
    refine ⟨hLen, hValid, ?_⟩
    intro x
    rcases hCov x with ⟨i, hiCh, s, hGet, hxS⟩
    refine ⟨i, hiCh, (mem_unlockers_setCoverToCurriculum inst x i).mpr ⟨hValid i hiCh, s, hGet, hxS⟩⟩

private theorem list_sum_map_ge_of_pointwise {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ a, a ∈ l → f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | a :: xs, hLe => by
    simp only [List.map_cons, List.sum_cons]
    have hHead := hLe a List.mem_cons_self
    have hTail := list_sum_map_ge_of_pointwise f g xs (fun b hb => hLe b (List.mem_cons_of_mem a hb))
    omega

private theorem list_sum_map_ge_with_spike {α : Type} (f : α → Nat) (spikeVal : Nat) :
    ∀ (l : List α) (x : α),
      x ∈ l →
      spikeVal ≤ f x →
      (∀ a, a ∈ l → 1 ≤ f a) →
      spikeVal + (l.length - 1) ≤ (l.map f).sum
  | [], _, hMem, _, _ => by cases hMem
  | a :: xs, x, hMem, hSpike, hAll => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.mp hMem with hEq | hInXs
    · subst hEq
      have hTail : xs.length ≤ (xs.map f).sum := by
        have h1 := list_sum_map_ge_of_pointwise (fun _ => 1) f xs (fun b hb => hAll b (List.mem_cons_of_mem x hb))
        rw [sum_map_const_one] at h1
        exact h1
      omega
    · have hA : 1 ≤ f a := hAll a List.mem_cons_self
      have hTail := list_sum_map_ge_with_spike f spikeVal xs x hInXs hSpike
        (fun b hb => hAll b (List.mem_cons_of_mem a hb))
      have hPos : 1 ≤ xs.length := List.length_pos_of_mem hInXs
      omega

private theorem selectionTotalCost_iff_unlocksAll {numTargets : Nat}
    (prob : CoupledCurriculumSelection numTargets) (chosen : List Nat) (budget : Nat)
    (hValid : ∀ i, i ∈ chosen → i < prob.numPrereqs) :
    selectionTotalCost prob chosen (budget + 2) ≤ budget + numTargets ↔
      CurriculumUnlocksAll prob chosen budget := by
  constructor
  · intro hTotal
    have hPreLe : selectionPrereqCost prob chosen ≤ budget := by
      have hTargetsGe : numTargets ≤
          ((List.finRange numTargets).map (targetDiscoveryCost prob chosen (budget + 2))).sum := by
        have h1 := list_sum_map_ge_of_pointwise (fun _ => 1)
          (targetDiscoveryCost prob chosen (budget + 2)) (List.finRange numTargets)
          (fun t _ => by
            unfold targetDiscoveryCost
            cases (prob.unlockers t).any (fun i => chosen.contains i) <;> simp <;> omega)
        rw [sum_map_const_one, List.length_finRange] at h1
        exact h1
      unfold selectionTotalCost at hTotal
      omega
    refine ⟨hPreLe, hValid, ?_⟩
    intro t
    cases hAny : (prob.unlockers t).any (fun i => chosen.contains i) with
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨i, hiUnl, hiCont⟩
      exact ⟨i, (list_contains_eq_true_iff chosen i).mp hiCont, hiUnl⟩
    | false =>
      exfalso
      have hSpike : budget + 2 ≤ targetDiscoveryCost prob chosen (budget + 2) t := by
        unfold targetDiscoveryCost
        rw [hAny]
        exact Nat.le_refl _
      have hAllOne : ∀ x, x ∈ List.finRange numTargets →
          1 ≤ targetDiscoveryCost prob chosen (budget + 2) x := by
        intro x _
        unfold targetDiscoveryCost
        cases (prob.unlockers x).any (fun i => chosen.contains i) <;> simp <;> omega
      have hSumGe := list_sum_map_ge_with_spike (targetDiscoveryCost prob chosen (budget + 2))
        (budget + 2) (List.finRange numTargets) t (List.mem_finRange t) hSpike hAllOne
      rw [List.length_finRange] at hSumGe
      have hPosT : 1 ≤ numTargets := by
        have hLt := t.isLt
        omega
      unfold selectionTotalCost at hTotal
      omega
  · rintro ⟨hPreLe, _, hUnl⟩
    unfold selectionTotalCost
    have hTargetsEq :
        ((List.finRange numTargets).map (targetDiscoveryCost prob chosen (budget + 2))).sum =
          numTargets := by
      have hMapEq :
          (List.finRange numTargets).map (targetDiscoveryCost prob chosen (budget + 2)) =
            (List.finRange numTargets).map (fun _ => 1) := by
        apply List.map_congr_left
        intro t _
        rcases hUnl t with ⟨i, hiCh, hiUnl⟩
        have hAny : (prob.unlockers t).any (fun j => chosen.contains j) = true :=
          List.any_eq_true.mpr ⟨i, hiUnl, (list_contains_eq_true_iff chosen i).mpr hiCh⟩
        unfold targetDiscoveryCost
        rw [hAny]
        rfl
      rw [hMapEq, sum_map_const_one, List.length_finRange]
    rw [hTargetsEq]
    omega

/-- Concrete 4-element Set-Cover witness:
    universe `{0, 1, 2, 3}`, subsets `{0, 1, 2}`, `{0, 1}`, `{2, 3}`, `{3}`.
    Subsets `[1, 2]` (`{0, 1}`, `{2, 3}`) achieve exact optimal size `2`, and NO single subset
    (`k = 1`) covers all 4 elements. -/
def witnessSetCover4 : SetCoverInstance 4 where
  sets := [
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
    [⟨0, by decide⟩, ⟨1, by decide⟩],
    [⟨2, by decide⟩, ⟨3, by decide⟩],
    [⟨3, by decide⟩]
  ]

private theorem witnessSetCover4_properties :
    CurriculumUnlocksAll (setCoverToCurriculum witnessSetCover4) [1, 2] 2 ∧
    selectionTotalCost (setCoverToCurriculum witnessSetCover4) [1, 2] 4 = 6 ∧
    (∀ chosen : List Nat, ¬ CurriculumUnlocksAll (setCoverToCurriculum witnessSetCover4) chosen 1) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [setCoverToCurriculum_equiv]
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hTl
      · decide
      · rcases List.mem_cons.mp hTl with rfl | hNil
        · decide
        · cases hNil
    · intro x
      rcases x with ⟨xv, hlt⟩
      match xv with
      | 0 => exact ⟨1, List.mem_cons_self, [⟨0, by decide⟩, ⟨1, by decide⟩], rfl, List.mem_cons_self⟩
      | 1 => exact ⟨1, List.mem_cons_self, [⟨0, by decide⟩, ⟨1, by decide⟩], rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | 2 => exact ⟨2, List.mem_cons_of_mem _ List.mem_cons_self, [⟨2, by decide⟩, ⟨3, by decide⟩], rfl, List.mem_cons_self⟩
      | 3 => exact ⟨2, List.mem_cons_of_mem _ List.mem_cons_self, [⟨2, by decide⟩, ⟨3, by decide⟩], rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · intro chosen hUnl
    have hCov := (setCoverToCurriculum_equiv witnessSetCover4 chosen 1).mp hUnl
    rcases hCov with ⟨hLen, hValid, hAll⟩
    cases chosen with
    | nil =>
      rcases hAll ⟨0, by decide⟩ with ⟨_, hMem, _⟩
      cases hMem
    | cons i rest =>
      have hRestNil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ =>
          simp only [List.length_cons] at hLen
          omega
      subst hRestNil
      have hiLt : i < 4 := hValid i List.mem_cons_self
      have hCoverAll : ∀ x : Fin 4, ∃ s, witnessSetCover4.sets[i]? = some s ∧ x ∈ s := by
        intro x
        rcases hAll x with ⟨j, hjMem, s, hGet, hxS⟩
        have hjEq : j = i := List.mem_singleton.mp hjMem
        subst hjEq
        exact ⟨s, hGet, hxS⟩
      match i with
      | 0 =>
        rcases hCoverAll ⟨3, by decide⟩ with ⟨s, hGet, hIn⟩
        injection hGet with hs
        subst hs
        simp at hIn
      | 1 =>
        rcases hCoverAll ⟨3, by decide⟩ with ⟨s, hGet, hIn⟩
        injection hGet with hs
        subst hs
        simp at hIn
      | 2 =>
        rcases hCoverAll ⟨0, by decide⟩ with ⟨s, hGet, hIn⟩
        injection hGet with hs
        subst hs
        simp at hIn
      | 3 =>
        rcases hCoverAll ⟨0, by decide⟩ with ⟨s, hGet, hIn⟩
        injection hGet with hs
        subst hs
        simp at hIn
      | _ + 4 =>
        omega

/-!
## 2. Unguided Non-Stagnation via Genuine Prefix-Free Enumeration & Sharp Percolation Threshold (Open Problem 3)
-/

/-- Unguided deterministic enumeration of ALL two-skill sequential compositions
    `.seq (.call i []) (.call j [])` over library indices `0 ≤ i, j < libLen`.
    Carries zero hardcoded knowledge of which library indices solve the target stage. -/
def enumerateStageCandidateExprs (libLen : Nat) : List ParamSkillExpr :=
  (List.range libLen).flatMap fun i =>
    (List.range libLen).map fun j =>
      .seq (.call i []) (.call j [])

/-- Verifier predicate testing whether candidate expression `e` fits within prefix-free bit
    budget `maxBits` and solves `coupledStageWorld d (k + 1)` over library `lib`. -/
def isAcceptedStageCandidate (d k actionBits maxBits : Nat) (lib : List ParamSkillExpr)
    (e : ParamSkillExpr) : Bool :=
  decide (paramSkillBits actionBits e ≤ maxBits) &&
    match execParamSkill (coupledStageWorld d (k + 1)).graph lib [] k e
        (coupledStageWorld d (k + 1)).current with
    | none => false
    | some (sEnd, _) => (coupledStageWorld d (k + 1)).desired sEnd

/-- Genuine unguided deterministic stage solver scanning `enumerateStageCandidateExprs lib.length`
    and returning the first candidate accepted under bit budget `maxBits`. -/
def unguidedFindStageSolver (d k actionBits maxBits : Nat) (lib : List ParamSkillExpr) :
    Option ParamSkillExpr :=
  (enumerateStageCandidateExprs lib.length).find?
    (isAcceptedStageCandidate d k actionBits maxBits lib)

/-- Unrolled unguided bootstrapped library: starts with base block `[blockExpr d]` at stage `1`,
    then at every subsequent stage `k + 1` runs `unguidedFindStageSolver` under `stageDlBudget k`
    and promotes whatever solver it discovers (never hardcoding `coupledStageExpr k`). -/
def unguidedCurriculumLib (d actionBits : Nat) : Nat → List ParamSkillExpr
  | 0 => []
  | 1 => [blockExpr d]
  | k + 2 =>
    let prev := unguidedCurriculumLib d actionBits (k + 1)
    match unguidedFindStageSolver d (k + 1) actionBits (stageDlBudget (k + 1)) prev with
    | none => prev
    | some e => prev ++ [e]

private theorem execParamSkill_atom_eq {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (args : List Nat) (depth a : Nat) (s : S) :
    execParamSkill G lib args depth (.atom a) s =
      match G.next s a with
      | none => none
      | some s' => some (s', [a]) := by
  cases depth <;> rfl

private theorem execParamSkill_seq_local {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (args : List Nat) (depth : Nat)
    (p q : ParamSkillExpr) (s : S) :
    execParamSkill G lib args depth (.seq p q) s =
      match execParamSkill G lib args depth p s with
      | none => none
      | some (s1, tr1) =>
        match execParamSkill G lib args depth q s1 with
        | none => none
        | some (s2, tr2) => some (s2, tr1 ++ tr2) := by
  cases depth <;> rfl

private theorem execParamSkill_param_nil_eq {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (depth slot : Nat) (s : S) :
    execParamSkill G lib [] depth (.param slot) s = none := by
  cases depth <;> rfl

private theorem list_flatMap_map_length {α β γ : Type} (l1 : List α) (l2 : List β) (f : α → β → γ) :
    (l1.flatMap (fun a => l2.map (fun b => f a b))).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]
    omega

private theorem enumerateStageCandidateExprs_length (libLen : Nat) :
    (enumerateStageCandidateExprs libLen).length = libLen * libLen := by
  unfold enumerateStageCandidateExprs
  rw [list_flatMap_map_length, List.length_range]

private theorem coupledCurriculumLib_length_local (d : Nat) :
    ∀ k : Nat, (coupledCurriculumLib d k).length = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [coupledCurriculumLib, List.length_append, List.length_singleton,
      coupledCurriculumLib_length_local d (k + 1)]

private theorem coupledCurriculumLib_getElem?_zero_local (d : Nat) :
    ∀ k : Nat, 1 ≤ k → (coupledCurriculumLib d k)[0]? = some (blockExpr d)
  | 0, h => False.elim (Nat.not_le_of_gt Nat.zero_lt_one h)
  | 1, _ => rfl
  | k + 2, _ => by
    unfold coupledCurriculumLib
    have hLen : 0 < (coupledCurriculumLib d (k + 1)).length := by
      rw [coupledCurriculumLib_length_local]
      omega
    rw [List.getElem?_append_left hLen]
    exact coupledCurriculumLib_getElem?_zero_local d (k + 1) (by omega)

private theorem coupledCurriculumLib_getElem?_succ_local (d : Nat) :
    ∀ (k j : Nat), j + 1 < k →
      (coupledCurriculumLib d k)[j + 1]? = some (coupledStageExpr (j + 1))
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | 1, j, h => False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ h))
  | k + 2, j, h => by
    unfold coupledCurriculumLib
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hLt | hEq
    · have hLen : j + 1 < (coupledCurriculumLib d (k + 1)).length := by
        rw [coupledCurriculumLib_length_local]
        exact hLt
      rw [List.getElem?_append_left hLen]
      exact coupledCurriculumLib_getElem?_succ_local d (k + 1) j hLt
    · have hLen : (coupledCurriculumLib d (k + 1)).length = j + 1 := by
        rw [coupledCurriculumLib_length_local]
        omega
      have hGe : (coupledCurriculumLib d (k + 1)).length ≤ j + 1 := by omega
      rw [List.getElem?_append_right hGe, hLen, Nat.sub_self]
      have hJK : j = k := by omega
      subst hJK
      rfl

private theorem coupledStageGraph_exec_delta (d horizon : Nat) :
    ∀ (acts : List Nat) (s0 sEnd : Fin (horizon + 1)),
      execActions (coupledStageGraph d horizon) s0 acts = some sEnd →
      sEnd.val = s0.val + acts.length
  | [], s0, sEnd, hExec => by
    simp only [execActions] at hExec
    injection hExec with hEq
    subst hEq
    exact (Nat.add_zero s0.val).symm
  | a :: rest, s0, sEnd, hExec => by
    match Nat.decLt s0.val horizon with
    | isTrue hLt =>
      match Nat.decEq a (s0.val % d) with
      | isTrue hAct =>
        have hStep : (coupledStageGraph d horizon).next s0 a = some ⟨s0.val + 1, by omega⟩ := by
          unfold coupledStageGraph
          simp only [hLt, ↓reduceDIte, hAct, ↓reduceIte]
        simp only [execActions, hStep] at hExec
        have ih := coupledStageGraph_exec_delta d horizon rest ⟨s0.val + 1, by omega⟩ sEnd hExec
        dsimp only at ih
        simp only [List.length_cons]
        omega
      | isFalse hAct =>
        have hNone : (coupledStageGraph d horizon).next s0 a = none := by
          unfold coupledStageGraph
          simp only [hLt, ↓reduceDIte, hAct, ↓reduceIte]
        simp only [execActions, hNone] at hExec
        cases hExec
    | isFalse hLt =>
      have hNone : (coupledStageGraph d horizon).next s0 a = none := by
        unfold coupledStageGraph
        simp only [hLt, ↓reduceDIte]
      simp only [execActions, hNone] at hExec
      cases hExec

private theorem blockExprFrom_exec_len (d horizon : Nat) :
    ∀ (rem start : Nat) (lib : List ParamSkillExpr) (args : List Nat) (depth : Nat)
      (s0 sEnd : Fin (horizon + 1)) (tr : List Nat),
      execParamSkill (coupledStageGraph d horizon) lib args depth
        (blockExprFrom rem start) s0 = some (sEnd, tr) →
      tr.length = rem + 1
  | 0, start, lib, args, depth, s0, sEnd, tr, hExec => by
    simp only [blockExprFrom] at hExec
    rw [execParamSkill_atom_eq] at hExec
    cases hN : (coupledStageGraph d horizon).next s0 start with
    | none => rw [hN] at hExec; cases hExec
    | some s' =>
      rw [hN] at hExec
      injection hExec with hPair
      have hT : [start] = tr := congrArg Prod.snd hPair
      subst hT
      rfl
  | rem + 1, start, lib, args, depth, s0, sEnd, tr, hExec => by
    simp only [blockExprFrom] at hExec
    rw [execParamSkill_seq_local] at hExec
    cases h1 : execParamSkill (coupledStageGraph d horizon) lib args depth (.atom start) s0 with
    | none => rw [h1] at hExec; cases hExec
    | some r1 =>
      rcases r1 with ⟨s1, tr1⟩
      rw [h1] at hExec
      dsimp only at hExec
      cases h2 : execParamSkill (coupledStageGraph d horizon) lib args depth
          (blockExprFrom rem (start + 1)) s1 with
      | none => rw [h2] at hExec; cases hExec
      | some r2 =>
        rcases r2 with ⟨s2, tr2⟩
        rw [h2] at hExec
        dsimp only at hExec
        injection hExec with hPair
        have hT : tr1 ++ tr2 = tr := congrArg Prod.snd hPair
        subst hT
        have hL1 := blockExprFrom_exec_len d horizon 0 start lib args depth s0 s1 tr1 h1
        have hL2 := blockExprFrom_exec_len d horizon rem (start + 1) lib args depth s1 s2 tr2 h2
        rw [List.length_append, hL1, hL2]
        omega

private theorem blockExpr_exec_len (d horizon : Nat) (hd : 1 ≤ d)
    (lib : List ParamSkillExpr) (args : List Nat) (depth : Nat)
    (s0 sEnd : Fin (horizon + 1)) (tr : List Nat)
    (hExec : execParamSkill (coupledStageGraph d horizon) lib args depth (blockExpr d) s0 =
      some (sEnd, tr)) :
    tr.length = d := by
  cases d with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hd)
  | succ m =>
    unfold blockExpr at hExec
    exact blockExprFrom_exec_len (m + 1) horizon m 0 lib args depth s0 sEnd tr hExec

private theorem coupledCurriculumLib_call_exact_len (d horizon k : Nat) (hd : 1 ≤ d) :
    ∀ (idx : Nat), idx < k →
      ∀ (depth : Nat) (args callArgs : List Nat) (s0 sEnd : Fin (horizon + 1)) (tr : List Nat),
        execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) args depth
          (.call idx callArgs) s0 = some (sEnd, tr) →
        tr.length = 2 ^ idx * d
  | 0, _, 0, _, _, _, _, _, hExec => by
    simp only [execParamSkill, execParamSkillAux] at hExec
    cases hExec
  | 0, hLt, depth + 1, _, callArgs, s0, sEnd, tr, hExec => by
    have hGet := coupledCurriculumLib_getElem?_zero_local d k (by omega)
    change (match (coupledCurriculumLib d k)[0]? with
      | none => none
      | some body => execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k)
          callArgs depth body s0) = some (sEnd, tr) at hExec
    rw [hGet] at hExec
    dsimp only at hExec
    have hL := blockExpr_exec_len d horizon hd (coupledCurriculumLib d k) callArgs depth s0 sEnd tr hExec
    rw [Nat.pow_zero, Nat.one_mul]
    exact hL
  | _ + 1, _, 0, _, _, _, _, _, hExec => by
    simp only [execParamSkill, execParamSkillAux] at hExec
    cases hExec
  | idx + 1, hLt, depth + 1, _, callArgs, s0, sEnd, tr, hExec => by
    have hGet := coupledCurriculumLib_getElem?_succ_local d k idx hLt
    change (match (coupledCurriculumLib d k)[idx + 1]? with
      | none => none
      | some body => execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k)
          callArgs depth body s0) = some (sEnd, tr) at hExec
    rw [hGet] at hExec
    dsimp only [coupledStageExpr] at hExec
    rw [Nat.add_sub_cancel, execParamSkill_seq_local] at hExec
    cases h1 : execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) callArgs depth
        (.call idx []) s0 with
    | none => rw [h1] at hExec; cases hExec
    | some r1 =>
      rcases r1 with ⟨s1, tr1⟩
      rw [h1] at hExec
      dsimp only at hExec
      cases h2 : execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) callArgs depth
          (.call idx []) s1 with
      | none => rw [h2] at hExec; cases hExec
      | some r2 =>
        rcases r2 with ⟨s2, tr2⟩
        rw [h2] at hExec
        dsimp only at hExec
        injection hExec with hPair
        have hT : tr1 ++ tr2 = tr := congrArg Prod.snd hPair
        subst hT
        have hL1 := coupledCurriculumLib_call_exact_len d horizon k hd idx (by omega) depth callArgs [] s0 s1 tr1 h1
        have hL2 := coupledCurriculumLib_call_exact_len d horizon k hd idx (by omega) depth callArgs [] s1 s2 tr2 h2
        rw [List.length_append, hL1, hL2]
        have hPow : 2 ^ (idx + 1) = 2 ^ idx + 2 ^ idx := by
          rw [Nat.pow_succ]
          omega
        rw [hPow, Nat.add_mul]

/-- Collect leaf indices of any `ParamSkillExpr` (`.atom` and `.param` map to `0`, `.call i _` maps to `i`). -/
def exprLeafIndices : ParamSkillExpr → List Nat
  | .atom _ => [0]
  | .seq p q => exprLeafIndices p ++ exprLeafIndices q
  | .param _ => [0]
  | .call idx _ => [idx]

private theorem exprLeafIndices_pos (e : ParamSkillExpr) : 1 ≤ (exprLeafIndices e).length := by
  induction e with
  | atom _ => exact Nat.le_refl 1
  | seq _ _ ihp ihq =>
    simp only [exprLeafIndices, List.length_append]
    omega
  | param _ => exact Nat.le_refl 1
  | call _ _ => exact Nat.le_refl 1

private theorem eliasGammaBits_pos (n : Nat) : 1 ≤ eliasGammaBits n := by
  unfold eliasGammaBits
  omega

private theorem eliasGammaBits_mono {a b : Nat} (hLe : a ≤ b) :
    eliasGammaBits a ≤ eliasGammaBits b := by
  unfold eliasGammaBits
  have hLog : Nat.log2 (a + 1) ≤ Nat.log2 (b + 1) := log2_mono (by omega)
  omega

private theorem exprLeafIndices_exec_and_cost_bounds (d horizon k actionBits : Nat)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hAct : 2 ≤ actionBits) :
    ∀ (e : ParamSkillExpr) (depth : Nat) (s0 sEnd : Fin (horizon + 1)) (tr : List Nat),
      execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) [] depth e s0 =
        some (sEnd, tr) →
      (∀ i, i ∈ exprLeafIndices e → i < k) ∧
      tr.length ≤ ((exprLeafIndices e).map (fun i => 2 ^ i)).sum * d ∧
      2 * ((exprLeafIndices e).length - 1) +
        ((exprLeafIndices e).map (fun i => 3 + eliasGammaBits i)).sum ≤
          paramSkillBits actionBits e
  | .atom a, depth, s0, sEnd, tr, hExec => by
    have hL := blockExprFrom_exec_len d horizon 0 a (coupledCurriculumLib d k) [] depth s0 sEnd tr hExec
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := List.mem_singleton.mp hi
      omega
    · simp only [exprLeafIndices, List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.pow_zero, Nat.one_mul]
      omega
    · simp only [exprLeafIndices, List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
        List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero, paramSkillBits]
      have hG0 : eliasGammaBits 0 = 1 := rfl
      omega
  | .param slot, depth, s0, _, _, hExec => by
    rw [execParamSkill_param_nil_eq] at hExec
    cases hExec
  | .call idx callArgs, depth, s0, sEnd, tr, hExec => by
    have hIdxLt : idx < k := by
      cases depth with
      | zero =>
        simp only [execParamSkill, execParamSkillAux] at hExec
        cases hExec
      | succ dPrev =>
        change (match (coupledCurriculumLib d k)[idx]? with
          | none => none
          | some body => execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k)
              callArgs dPrev body s0) = some (sEnd, tr) at hExec
        by_cases hLt : idx < (coupledCurriculumLib d k).length
        · rw [coupledCurriculumLib_length_local] at hLt
          exact hLt
        · rw [List.getElem?_eq_none (by omega)] at hExec
          cases hExec
    have hL := coupledCurriculumLib_call_exact_len d horizon k hd idx hIdxLt depth [] callArgs s0 sEnd tr hExec
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hiEq : i = idx := List.mem_singleton.mp hi
      omega
    · simp only [exprLeafIndices, List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp only [exprLeafIndices, List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
        List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero, paramSkillBits]
      have hPos := eliasGammaBits_pos callArgs.length
      omega
  | .seq p q, depth, s0, sEnd, tr, hExec => by
    rw [execParamSkill_seq_local] at hExec
    cases h1 : execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) [] depth p s0 with
    | none => rw [h1] at hExec; cases hExec
    | some r1 =>
      rcases r1 with ⟨s1, tr1⟩
      rw [h1] at hExec
      dsimp only at hExec
      cases h2 : execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) [] depth q s1 with
      | none => rw [h2] at hExec; cases hExec
      | some r2 =>
        rcases r2 with ⟨s2, tr2⟩
        rw [h2] at hExec
        dsimp only at hExec
        injection hExec with hPair
        have hT : tr1 ++ tr2 = tr := congrArg Prod.snd hPair
        subst hT
        have ihP := exprLeafIndices_exec_and_cost_bounds d horizon k actionBits hd hk hAct p depth s0 s1 tr1 h1
        have ihQ := exprLeafIndices_exec_and_cost_bounds d horizon k actionBits hd hk hAct q depth s1 s2 tr2 h2
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          simp only [exprLeafIndices, List.mem_append] at hi
          rcases hi with hp | hq
          · exact ihP.1 i hp
          · exact ihQ.1 i hq
        · simp only [exprLeafIndices, List.map_append, List.sum_append, Nat.add_mul, List.length_append]
          omega
        · simp only [exprLeafIndices, List.length_append, List.map_append, List.sum_append, paramSkillBits]
          have hPosP := exprLeafIndices_pos p
          have hPosQ := exprLeafIndices_pos q
          omega

private theorem extract_max_nat (l : List Nat) (hLen : 1 ≤ l.length) :
    ∃ (mx : Nat) (rest : List Nat),
      mx ∈ l ∧
      (∀ x, x ∈ l → x ≤ mx) ∧
      (∀ x, x ∈ rest → x ∈ l) ∧
      rest.length + 1 = l.length ∧
      (l.map (fun i => 2 ^ i)).sum = 2 ^ mx + (rest.map (fun i => 2 ^ i)).sum ∧
      (l.map (fun i => 3 + eliasGammaBits i)).sum =
        (3 + eliasGammaBits mx) + (rest.map (fun i => 3 + eliasGammaBits i)).sum := by
  induction l with
  | nil => simp at hLen
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨a, [], List.mem_cons_self, ?_, (fun _ h => by cases h), rfl, by simp, by simp⟩
      intro x hx
      have hxEq := List.mem_singleton.mp hx
      omega
    | cons b xs =>
      obtain ⟨mx, rest, hMxIn, hMxGe, hRestSub, hLenR, hPow, hCost⟩ := ih (by simp)
      by_cases hLe : a ≤ mx
      · refine ⟨mx, a :: rest, List.mem_cons_of_mem a hMxIn, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with hEq | hTl
          · subst hEq; exact hLe
          · exact hMxGe x hTl
        · intro x hx
          rcases List.mem_cons.mp hx with hEq | hTl
          · subst hEq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hRestSub x hTl)
        · simp only [List.length_cons] at hLenR ⊢
          omega
        · simp only [List.map_cons, List.sum_cons] at hPow ⊢
          omega
        · simp only [List.map_cons, List.sum_cons] at hCost ⊢
          omega
      · refine ⟨a, b :: xs, List.mem_cons_self, ?_, (fun x hx => List.mem_cons_of_mem a hx), rfl, by simp, by simp⟩
        intro x hx
        rcases List.mem_cons.mp hx with hEq | hTl
        · subst hEq; exact Nat.le_refl x
        · have hX := hMxGe x hTl
          omega

private theorem list_sum_pow2_le_mul_max (mx : Nat) :
    ∀ (l : List Nat), (∀ x, x ∈ l → x ≤ mx) →
      (l.map (fun i => 2 ^ i)).sum ≤ l.length * 2 ^ mx
  | [], _ => by simp
  | x :: xs, hLe => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hHead : 2 ^ x ≤ 2 ^ mx := Nat.pow_le_pow_right (by decide) (hLe x List.mem_cons_self)
    have hTail := list_sum_pow2_le_mul_max mx xs (fun y hy => hLe y (List.mem_cons_of_mem x hy))
    omega

private theorem list_sum_cost_ge_four_len :
    ∀ (l : List Nat), 4 * l.length ≤ (l.map (fun i => 3 + eliasGammaBits i)).sum
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hPos := eliasGammaBits_pos x
    have hTail := list_sum_cost_ge_four_len xs
    omega

private theorem log2_add_one_le_self (n : Nat) (hn : 2 ≤ n) : Nat.log2 n + 1 ≤ n := by
  have hPow : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 (by omega)).1 (Nat.le_refl _)
  have hTwoPowGe : ∀ r : Nat, 2 ≤ r → r + 2 ≤ 2 ^ r := by
    intro r hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hr
    induction t with
    | zero => decide
    | succ q ih =>
      have hP : 2 ^ (q + 3) = 2 ^ (q + 2) + 2 ^ (q + 2) := by
        rw [Nat.pow_succ]
        omega
      have hEq : q + 1 + 2 = q + 3 := by omega
      rw [hEq, hP]
      omega
  by_cases hBig : 2 ≤ Nat.log2 n
  · have hG := hTwoPowGe (Nat.log2 n) hBig
    omega
  · omega

private theorem two_mul_log2_le_max_two (x : Nat) : 2 * Nat.log2 x ≤ max 2 x := by
  by_cases hx : x < 4
  · match x with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
  · have hPow : 2 ^ Nat.log2 x ≤ x := (Nat.le_log2 (by omega)).1 (Nat.le_refl _)
    have hTwoPow : ∀ r : Nat, 2 * r ≤ 2 ^ r ∨ r = 1 := by
      intro r
      cases r with
      | zero => left; decide
      | succ r' =>
        cases r' with
        | zero => right; rfl
        | succ t =>
          left
          induction t with
          | zero => decide
          | succ q ih =>
            have hP : 2 ^ (q + 3) = 2 ^ (q + 2) + 2 ^ (q + 2) := by
              rw [Nat.pow_succ]
              omega
            omega
    rcases hTwoPow (Nat.log2 x) with hGe | hOne
    · have hMax : x ≤ max 2 x := Nat.le_max_right 2 x
      omega
    · rw [hOne]
      have hMax : x ≤ max 2 x := Nat.le_max_right 2 x
      omega

private theorem log2_double_le (a : Nat) (ha : 1 ≤ a) :
    Nat.log2 (2 * a) ≤ Nat.log2 a + 1 := by
  have hLt : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt (by omega)).1 (Nat.lt_succ_self _)
  have hLt2 : 2 * a < 2 ^ (Nat.log2 a + 2) := by
    have hP : 2 ^ (Nat.log2 a + 2) = 2 ^ (Nat.log2 a + 1) * 2 := Nat.pow_succ 2 _
    omega
  have hLogLt : Nat.log2 (2 * a) < Nat.log2 a + 2 := (Nat.log2_lt (by omega)).2 hLt2
  omega

private theorem leaf_indices_sum_lt_pow2 (k : Nat) (hk : 1 ≤ k) (idxs : List Nat)
    (hNonEmpty : 1 ≤ idxs.length)
    (hLtK : ∀ i, i ∈ idxs → i < k)
    (hBudget : 2 * (idxs.length - 1) + (idxs.map (fun i => 3 + eliasGammaBits i)).sum <
      stageDlBudget k) :
    (idxs.map (fun i => 2 ^ i)).sum < 2 ^ k := by
  by_cases hSum : (idxs.map (fun i => 2 ^ i)).sum < 2 ^ k
  · exact hSum
  · exfalso
    have hSumGe : 2 ^ k ≤ (idxs.map (fun i => 2 ^ i)).sum := by omega
    obtain ⟨i1, rest, hi1In, hi1Max, hRestSub, hLen1, hPow1, hCost1⟩ :=
      extract_max_nat idxs hNonEmpty
    have hi1Lt : i1 < k := hLtK i1 hi1In
    have hPowI1 : 2 ^ i1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hPowK := pow2_split_pred k hk
    have hRestSumGe : 2 ^ (k - 1) ≤ (rest.map (fun i => 2 ^ i)).sum := by omega
    have hRestNonEmpty : 1 ≤ rest.length := by
      cases rest with
      | nil =>
        simp only [List.map_nil, List.sum_nil] at hRestSumGe
        have hPos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        omega
      | cons _ _ => simp
    obtain ⟨i2, tail, hi2In, hi2Max, _, hLen2, _, hCost2⟩ :=
      extract_max_nat rest hRestNonEmpty
    have hi2LeI1 : i2 ≤ i1 := hi1Max i2 (hRestSub i2 hi2In)
    have hRestUpper : (rest.map (fun i => 2 ^ i)).sum ≤ rest.length * 2 ^ i2 :=
      list_sum_pow2_le_mul_max i2 rest hi2Max
    have hMulGe : 2 ^ (k - 1) ≤ rest.length * 2 ^ i2 := Nat.le_trans hRestSumGe hRestUpper
    have hTailCost := list_sum_cost_ge_four_len tail
    have hGMono : eliasGammaBits i2 ≤ eliasGammaBits i1 := eliasGammaBits_mono hi2LeI1
    have hCostLower : 6 * idxs.length - 4 + 2 * eliasGammaBits i2 ≤
        2 * (idxs.length - 1) + (idxs.map (fun i => 3 + eliasGammaBits i)).sum := by
      rw [hCost1, hCost2]
      omega
    unfold stageDlBudget at hBudget
    by_cases hm2 : idxs.length = 2
    · have hRestLen1 : rest.length = 1 := by omega
      rw [hRestLen1, Nat.one_mul] at hMulGe
      have hi2Ge : k - 1 ≤ i2 := by
        by_cases hLt : i2 < k - 1
        · have hStrict : 2 ^ i2 < 2 ^ (k - 1) := pow2_lt_pow2 hLt
          omega
        · omega
      have hGGe : eliasGammaBits (k - 1) ≤ eliasGammaBits i2 := eliasGammaBits_mono hi2Ge
      omega
    · have hm3 : 3 ≤ idxs.length := by omega
      have hRestGe2 : 2 ≤ rest.length := by omega
      let s := Nat.log2 rest.length + 1
      have hRestLtPowS : rest.length < 2 ^ s :=
        (Nat.log2_lt (by omega)).1 (Nat.lt_succ_self (Nat.log2 rest.length))
      have hPowMulLt : rest.length * 2 ^ i2 < 2 ^ (s + i2) := by
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hRestLtPowS Nat.one_le_two_pow
      have hPowStrict : 2 ^ (k - 1) < 2 ^ (s + i2) := Nat.lt_of_le_of_lt hMulGe hPowMulLt
      have hExpGe : k ≤ s + i2 := by
        by_cases hLt : s + i2 < k
        · have hLe : 2 ^ (s + i2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · omega
      have hSubK : k - 1 + 1 = k := by omega
      unfold eliasGammaBits at hCostLower hBudget
      rw [hSubK] at hBudget
      by_cases hKSmall : k ≤ 2 * (s - 1)
      · have hSLe : s - 1 ≤ rest.length - 1 := by
          have hL := log2_add_one_le_self rest.length hRestGe2
          omega
        have hKLe : k ≤ 2 * idxs.length - 4 := by omega
        have hTwoLog := two_mul_log2_le_max_two k
        have hMaxLe : max 2 k ≤ 3 * idxs.length - 6 := by
          have h1 : 2 ≤ 3 * idxs.length - 6 := by omega
          have h2 : k ≤ 3 * idxs.length - 6 := by omega
          exact Nat.max_le.mpr ⟨h1, h2⟩
        omega
      · have hKLeDouble : k ≤ 2 * (i2 + 1) := by omega
        have hLogKLe : Nat.log2 k ≤ Nat.log2 (2 * (i2 + 1)) := log2_mono hKLeDouble
        have hLogDbl := log2_double_le (i2 + 1) (by omega)
        omega

private theorem sharp_percolation_threshold_blocks_all_exprs
    (d k m actionBits depth : Nat) (hd : 2 ≤ d) (hk : 1 ≤ k) (hm : k + 1 ≤ m) (hAct : 2 ≤ actionBits)
    (e : ParamSkillExpr) (hSubBudget : paramSkillBits actionBits e < stageDlBudget k)
    (sEnd : Fin (coupledHorizon d m + 1)) (tr : List Nat)
    (hExec : execParamSkill (coupledStageWorld d m).graph (coupledCurriculumLib d k) [] depth e
      (coupledStageWorld d m).current = some (sEnd, tr)) :
    (coupledStageWorld d m).desired sEnd = false ∧ tr.length < 2 ^ k * d := by
  have hBounds := exprLeafIndices_exec_and_cost_bounds d (coupledHorizon d m) k actionBits
    (by omega) hk hAct e depth (coupledStageWorld d m).current sEnd tr hExec
  have hLeafBudget :
      2 * ((exprLeafIndices e).length - 1) +
        ((exprLeafIndices e).map (fun i => 3 + eliasGammaBits i)).sum < stageDlBudget k :=
    Nat.lt_of_le_of_lt hBounds.2.2 hSubBudget
  have hSumLt := leaf_indices_sum_lt_pow2 k hk (exprLeafIndices e)
    (exprLeafIndices_pos e) hBounds.1 hLeafBudget
  have hTrLt : tr.length < 2 ^ k * d := by
    have hMulLt : ((exprLeafIndices e).map (fun i => 2 ^ i)).sum * d < 2 ^ k * d :=
      Nat.mul_lt_mul_of_pos_right hSumLt (by omega)
    exact Nat.lt_of_le_of_lt hBounds.2.1 hMulLt
  have hExecActs :=
    prefix_free_codec_call_args_and_anti_unification.2.1.1
      (coupledStageWorld d m).graph (coupledCurriculumLib d k) [] depth e
      (coupledStageWorld d m).current sEnd tr hExec
  have hDelta := coupledStageGraph_exec_delta d (coupledHorizon d m) tr
    (coupledStageWorld d m).current sEnd hExecActs
  have hHorGe : 2 ^ k * d ≤ coupledHorizon d m := by
    cases m with
    | zero => omega
    | succ mp =>
      change 2 ^ k * d ≤ 2 ^ mp * d
      exact Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_, hTrLt⟩
  unfold coupledStageWorld
  exact decide_eq_false (by
    change sEnd.val ≠ coupledHorizon d m
    change sEnd.val = 0 + tr.length at hDelta
    omega)

private theorem unguidedFindStageSolver_exact (d k actionBits : Nat)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hAct : 2 ≤ actionBits) :
    unguidedFindStageSolver d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) =
      some (coupledStageExpr k) := by
  have hBase := unified_closed_loop_intelligence_sound_and_scaling.2.1 d k actionBits hd hk hAct
  have hTargetBits : paramSkillBits actionBits (coupledStageExpr k) = stageDlBudget k := hBase.2.1
  rcases hBase.2.2.2.2.1 with ⟨trTarget, hExecTarget, _, _, _⟩
  clear hBase
  have hTargetAccepted :
      isAcceptedStageCandidate d k actionBits (stageDlBudget k) (coupledCurriculumLib d k)
        (coupledStageExpr k) = true := by
    unfold isAcceptedStageCandidate
    rw [hTargetBits, decide_eq_true (Nat.le_refl _), Bool.true_and, hExecTarget]
    exact decide_eq_true rfl
  have hTargetMem :
      coupledStageExpr k ∈ enumerateStageCandidateExprs (coupledCurriculumLib d k).length := by
    rw [coupledCurriculumLib_length_local]
    unfold enumerateStageCandidateExprs coupledStageExpr
    exact List.mem_flatMap.mpr
      ⟨k - 1, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩⟩
  cases hFind : unguidedFindStageSolver d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) with
  | none =>
    exfalso
    have hAllFalse := List.find?_eq_none.mp hFind (coupledStageExpr k) hTargetMem
    exact hAllFalse hTargetAccepted
  | some e =>
    have hEIn : e ∈ enumerateStageCandidateExprs (coupledCurriculumLib d k).length :=
      List.mem_of_find?_eq_some hFind
    have hEAcc : isAcceptedStageCandidate d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) e = true :=
      List.find?_some hFind
    rw [coupledCurriculumLib_length_local] at hEIn
    unfold enumerateStageCandidateExprs at hEIn
    rcases List.mem_flatMap.mp hEIn with ⟨i, hiR, hMapIn⟩
    rcases List.mem_map.mp hMapIn with ⟨j, hjR, rfl⟩
    have hiLt : i < k := List.mem_range.mp hiR
    have hjLt : j < k := List.mem_range.mp hjR
    unfold isAcceptedStageCandidate at hEAcc
    rcases Bool.and_eq_true_iff.mp hEAcc with ⟨_, hExecOk⟩
    cases hEx : execParamSkill (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k
        (.seq (.call i []) (.call j [])) (coupledStageWorld d (k + 1)).current with
    | none =>
      rw [hEx] at hExecOk
      cases hExecOk
    | some pair =>
      rcases pair with ⟨sEnd, tr⟩
      rw [hEx] at hExecOk
      have hEndVal : sEnd.val = 2 ^ k * d := of_decide_eq_true hExecOk
      have hActs :=
        prefix_free_codec_call_args_and_anti_unification.2.1.1
          (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k
          (.seq (.call i []) (.call j [])) (coupledStageWorld d (k + 1)).current sEnd tr hEx
      have hDelta := coupledStageGraph_exec_delta d (coupledHorizon d (k + 1)) tr
        (coupledStageWorld d (k + 1)).current sEnd hActs
      have hTrLen : tr.length = 2 ^ k * d := by
        change sEnd.val = 0 + tr.length at hDelta
        omega
      have hBounds := exprLeafIndices_exec_and_cost_bounds d (coupledHorizon d (k + 1)) k actionBits
        (by omega) hk hAct (.seq (.call i []) (.call j [])) k (coupledStageWorld d (k + 1)).current sEnd tr hEx
      have hSumGe : 2 ^ k ≤ 2 ^ i + 2 ^ j := by
        have hU := hBounds.2.1
        simp only [exprLeafIndices, List.singleton_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero] at hU
        rw [hTrLen] at hU
        exact Nat.le_of_mul_le_mul_right hU (by omega)
      have hPowK := pow2_split_pred k hk
      have hILe : 2 ^ i ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hJLe : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hiEq : i = k - 1 := by
        by_cases hLt : i < k - 1
        · have hStrict : 2 ^ i < 2 ^ (k - 1) := pow2_lt_pow2 hLt
          omega
        · omega
      have hjEq : j = k - 1 := by
        by_cases hLt : j < k - 1
        · have hStrict : 2 ^ j < 2 ^ (k - 1) := pow2_lt_pow2 hLt
          omega
        · omega
      subst hiEq
      subst hjEq
      rfl

private theorem unguidedCurriculumLib_eq_coupledCurriculumLib (d actionBits : Nat)
    (hd : 2 ≤ d) (hAct : 2 ≤ actionBits) :
    ∀ k : Nat, unguidedCurriculumLib d actionBits k = coupledCurriculumLib d k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    unfold unguidedCurriculumLib coupledCurriculumLib
    dsimp only
    rw [unguidedCurriculumLib_eq_coupledCurriculumLib d actionBits hd hAct (k + 1)]
    rw [unguidedFindStageSolver_exact d (k + 1) actionBits hd (by omega) hAct]

private theorem unguidedFindStageSolver_sub_budget_none (d k actionBits maxBits : Nat)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hAct : 2 ≤ actionBits) (hSub : maxBits < stageDlBudget k) :
    unguidedFindStageSolver d k actionBits maxBits (coupledCurriculumLib d k) = none := by
  unfold unguidedFindStageSolver
  apply List.find?_eq_none.mpr
  intro e _ hAcc
  unfold isAcceptedStageCandidate at hAcc
  rcases Bool.and_eq_true_iff.mp hAcc with ⟨hBitsDec, hExecOk⟩
  have hBitsLe : paramSkillBits actionBits e ≤ maxBits := of_decide_eq_true hBitsDec
  cases hEx : execParamSkill (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k e
      (coupledStageWorld d (k + 1)).current with
  | none =>
    rw [hEx] at hExecOk
    cases hExecOk
  | some pair =>
    rcases pair with ⟨sEnd, tr⟩
    rw [hEx] at hExecOk
    dsimp only at hExecOk
    have hBlocked := sharp_percolation_threshold_blocks_all_exprs d k (k + 1) actionBits k hd hk
      (Nat.le_refl _) hAct e (Nat.lt_of_le_of_lt hBitsLe hSub) sEnd tr hEx
    rw [hBlocked.1] at hExecOk
    cases hExecOk

/-!
## 3. Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4)
-/

/-- Valid capacity-`K` demand-paging execution trace serving request stream `seq` starting from
    cache `c0` and incurring `misses` total cache misses:
    - Hit (`r ∈ c`): `0` misses, cache unchanged.
    - Miss (`r ∉ c`): `1` miss, new cache `c'` has `c'.length ≤ K`, contains `r`, and retains
      only elements from `c` plus `r`. -/
inductive ValidPagingTrace (K : Nat) : List Nat → List Nat → Nat → Prop where
  | nil (c : List Nat) (hCap : c.length ≤ K) :
      ValidPagingTrace K c [] 0
  | hit (c : List Nat) (r : Nat) (rest : List Nat) (m : Nat)
      (hCap : c.length ≤ K) (hIn : r ∈ c)
      (hRest : ValidPagingTrace K c rest m) :
      ValidPagingTrace K c (r :: rest) m
  | miss (c c' : List Nat) (r : Nat) (rest : List Nat) (m : Nat)
      (hCap : c.length ≤ K) (hNotIn : r ∉ c)
      (hCap' : c'.length ≤ K) (hIn' : r ∈ c')
      (hSub : ∀ x, x ∈ c' → x = r ∨ x ∈ c)
      (hRest : ValidPagingTrace K c' rest m) :
      ValidPagingTrace K c (r :: rest) (m + 1)

/-- A stateful deterministic online capacity-`K` paging policy deciding its next internal state
    and cache state (of size `≤ K`) solely from its internal state, current cache, and incoming
    request (zero access to future requests). On a cache hit, the cached skill set is preserved
    (permitting internal recency reordering such as LRU). -/
structure OnlinePagingPolicy (K : Nat) where
  State : Type
  initState : State
  step : State → List Nat → Nat → State × List Nat
  cap_preserved : ∀ st c r, c.length ≤ K → (step st c r).2.length ≤ K
  contains_req : ∀ st c r, r ∈ (step st c r).2
  hit_stable : ∀ st c r, r ∈ c → ∀ x, x ∈ (step st c r).2 ↔ x ∈ c
  miss_subset : ∀ st c r, r ∉ c → ∀ x, x ∈ (step st c r).2 → x = r ∨ x ∈ c

/-- Execute stateful deterministic online paging policy `pol` on request stream `seq` starting
    from internal state `st` and cache `c`, returning `(totalMisses, finalState, finalCache)`. -/
def runOnlinePolicyAux {K : Nat} (pol : OnlinePagingPolicy K) :
    pol.State → List Nat → List Nat → Nat × pol.State × List Nat
  | st, c, [] => (0, st, c)
  | st, c, r :: rest =>
    let miss := if c.contains r then 0 else 1
    let (st', c') := pol.step st c r
    let (mRest, stEnd, cEnd) := runOnlinePolicyAux pol st' c' rest
    (miss + mRest, stEnd, cEnd)

/-- Execute stateful deterministic online paging policy `pol` on request stream `seq` from
    `pol.initState` and initial cache `c`, returning `(totalMisses, finalCache)`. -/
def runOnlinePolicy {K : Nat} (pol : OnlinePagingPolicy K)
    (c seq : List Nat) : Nat × List Nat :=
  let (m, _, cEnd) := runOnlinePolicyAux pol pol.initState c seq
  (m, cEnd)

/-- Deterministic LRU cache update (head = most recently used, tail = least recently used):
    - Hit (`r ∈ c`): moves `r` to the front (`r :: c.erase r`), returns `(c', false)`.
    - Miss (`r ∉ c`): inserts `r` at the front and truncates to `K` (`(r :: c).take K`), returns `(c', true)`. -/
def lruStep (K : Nat) (c : List Nat) (r : Nat) : List Nat × Bool :=
  if c.contains r then
    (r :: c.erase r, false)
  else
    ((r :: c).take K, true)

/-- Explicit inhabitant showing deterministic LRU (`lruStep K`) belongs to the generalized
    `OnlinePagingPolicy K` class for every `K ≥ 1`. -/
def lruOnlinePolicy (K : Nat) (hK : 1 ≤ K) : OnlinePagingPolicy K where
  State := Unit
  initState := ()
  step := fun _ c r => ((), (lruStep K c r).1)
  cap_preserved := fun _ c r hCap => by
    unfold lruStep
    cases hCont : c.contains r with
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hrIn : r ∈ c := (list_contains_eq_true_iff c r).mp hCont
      have hELen := length_erase_of_mem_local r c hrIn
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_take]
      omega
  contains_req := fun _ c r => by
    unfold lruStep
    cases c.contains r with
    | true =>
      simp only [↓reduceIte]
      exact List.mem_cons_self
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases K with
      | zero => omega
      | succ kp => exact List.mem_cons_self
  hit_stable := fun _ c r hrIn x => by
    unfold lruStep
    have hCont : c.contains r = true := (list_contains_eq_true_iff c r).mpr hrIn
    simp only [hCont, ↓reduceIte]
    constructor
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hE
      · exact hrIn
      · exact List.mem_of_mem_erase hE
    · intro hx
      by_cases hEq : x = r
      · subst hEq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem r (mem_erase_of_ne_local hEq c hx)
  miss_subset := fun _ c r hrNotIn x hx => by
    unfold lruStep at hx
    have hCont : c.contains r = false := by
      cases hC : c.contains r with
      | false => rfl
      | true => exact False.elim (hrNotIn ((list_contains_eq_true_iff c r).mp hC))
    simp only [hCont, Bool.false_eq_true, ↓reduceIte] at hx
    have hM := List.mem_of_mem_take hx
    rcases List.mem_cons.mp hM with rfl | hInC
    · exact Or.inl rfl
    · exact Or.inr hInC

/-- Run deterministic LRU caching of capacity `K` on stream `seq` starting from cache `c`,
    returning `(totalMisses, finalCache)`. -/
def runLruCache (K : Nat) : List Nat → List Nat → Nat × List Nat
  | c, [] => (0, c)
  | c, r :: rest =>
    let (c', isMiss) := lruStep K c r
    let (mRest, cEnd) := runLruCache K c' rest
    ((if isMiss then 1 else 0) + mRest, cEnd)

/-- Total cache misses incurred by deterministic LRU of capacity `K` on `seq` from `c0`. -/
def lruMisses (K : Nat) (c0 : List Nat) (seq : List Nat) : Nat :=
  (runLruCache K c0 seq).1

private theorem runOnlinePolicy_lru_eq_lruMisses (K : Nat) (hK : 1 ≤ K) :
    ∀ (seq c : List Nat),
      (runOnlinePolicy (lruOnlinePolicy K hK) c seq).1 = lruMisses K c seq
  | [], _ => rfl
  | r :: rest, c => by
    have hStepLhs :
        (runOnlinePolicy (lruOnlinePolicy K hK) c (r :: rest)).1 =
          (if c.contains r then 0 else 1) +
            (runOnlinePolicy (lruOnlinePolicy K hK) (lruStep K c r).1 rest).1 := rfl
    have hStepRhs :
        lruMisses K c (r :: rest) =
          (if (lruStep K c r).2 then 1 else 0) +
            lruMisses K (lruStep K c r).1 rest := rfl
    rw [hStepLhs, hStepRhs, runOnlinePolicy_lru_eq_lruMisses K hK rest (lruStep K c r).1]
    unfold lruStep
    cases c.contains r <;> rfl

/-- Deterministic cruel adversary selecting the smallest skill in `{0, ..., K}` absent from `c`. -/
def adversaryPickMissing (K : Nat) (c : List Nat) : Nat :=
  match (List.range (K + 1)).find? (fun x => !(c.contains x)) with
  | some x => x
  | none => 0

/-- Generate an adversarial resurfacing request sequence of length `L` over `{0, ..., K}`
    against stateful deterministic online policy `pol` starting from internal state `st` and cache `c`. -/
def adversarialSeqAux {K : Nat} (pol : OnlinePagingPolicy K) :
    Nat → pol.State → List Nat → List Nat
  | 0, _, _ => []
  | L + 1, st, c =>
    let r := adversaryPickMissing K c
    let (st', c') := pol.step st c r
    r :: adversarialSeqAux pol L st' c'

/-- Generate an adversarial resurfacing request sequence of length `L` over `{0, ..., K}`
    against stateful deterministic online policy `pol` starting from `pol.initState` and cache `c`. -/
def adversarialSeq {K : Nat} (pol : OnlinePagingPolicy K) (L : Nat) (c : List Nat) : List Nat :=
  adversarialSeqAux pol L pol.initState c

/-- Constructive pigeonhole: if `l` is `Nodup` and `c.length < l.length`, some `x ∈ l` is absent from `c`. -/
private theorem nodup_exists_not_mem_of_lt_length (l : List Nat) :
    ∀ (c : List Nat), l.Nodup → c.length < l.length → ∃ x, x ∈ l ∧ x ∉ c := by
  induction l with
  | nil =>
    intro c _ hLt
    simp at hLt
  | cons a xs ih =>
    intro c hNd hLt
    cases hCont : c.contains a with
    | true =>
      have hIn : a ∈ c := (list_contains_eq_true_iff c a).mp hCont
      have hNdPair := List.nodup_cons.mp hNd
      have hEraseLen : (c.erase a).length + 1 = c.length :=
        length_erase_of_mem_local a c hIn
      have hLtRest : (c.erase a).length < xs.length := by
        simp only [List.length_cons] at hLt
        omega
      rcases ih (c.erase a) hNdPair.2 hLtRest with ⟨x, hxXs, hxNotE⟩
      refine ⟨x, List.mem_cons_of_mem a hxXs, ?_⟩
      intro hxC
      have hNe : x ≠ a := fun hEq => hNdPair.1 (hEq ▸ hxXs)
      have hInE : x ∈ c.erase a := mem_erase_of_ne_local hNe c hxC
      exact hxNotE hInE
    | false =>
      have hNotIn : a ∉ c := fun hM => by
        have hT := (list_contains_eq_true_iff c a).mpr hM
        rw [hT] at hCont
        cases hCont
      exact ⟨a, List.mem_cons_self, hNotIn⟩

private theorem adversaryPickMissing_spec (K : Nat) (c : List Nat) (hCap : c.length ≤ K) :
    adversaryPickMissing K c < K + 1 ∧ adversaryPickMissing K c ∉ c := by
  unfold adversaryPickMissing
  cases hFind : (List.range (K + 1)).find? (fun x => !(c.contains x)) with
  | some x =>
    have hIn : x ∈ List.range (K + 1) := List.mem_of_find?_eq_some hFind
    have hPred : !(c.contains x) = true := List.find?_some (p := fun z => !(c.contains z)) hFind
    refine ⟨List.mem_range.mp hIn, ?_⟩
    intro hxC
    have hCont := (list_contains_eq_true_iff c x).mpr hxC
    rw [hCont] at hPred
    cases hPred
  | none =>
    exfalso
    have hLt : c.length < (List.range (K + 1)).length := by
      rw [List.length_range]
      omega
    rcases nodup_exists_not_mem_of_lt_length (List.range (K + 1)) c (nodup_range_local (K + 1)) hLt with
      ⟨x, hxIn, hxNotC⟩
    have hAllFalse := List.find?_eq_none.mp hFind x hxIn
    have hNotCont : c.contains x = false := by
      cases hC : c.contains x with
      | false => rfl
      | true => exact False.elim (hxNotC ((list_contains_eq_true_iff c x).mp hC))
    rw [hNotCont] at hAllFalse
    exact hAllFalse rfl

private theorem adversarialSeqAux_properties {K : Nat} (pol : OnlinePagingPolicy K) (L : Nat) :
    ∀ (st : pol.State) (c : List Nat), c.length ≤ K →
      (adversarialSeqAux pol L st c).length = L ∧
      (∀ x, x ∈ adversarialSeqAux pol L st c → x < K + 1) ∧
      (runOnlinePolicyAux pol st c (adversarialSeqAux pol L st c)).1 = L := by
  induction L with
  | zero =>
    intro _ _ _
    exact ⟨rfl, (fun _ h => by cases h), rfl⟩
  | succ L ih =>
    intro st c hCap
    have hPick := adversaryPickMissing_spec K c hCap
    have hNextCap := pol.cap_preserved st c (adversaryPickMissing K c) hCap
    rcases hStep : pol.step st c (adversaryPickMissing K c) with ⟨st', c'⟩
    rw [hStep] at hNextCap
    have hIH := ih st' c' hNextCap
    have hNotCont : c.contains (adversaryPickMissing K c) = false := by
      cases hC : c.contains (adversaryPickMissing K c) with
      | false => rfl
      | true => exact False.elim (hPick.2 ((list_contains_eq_true_iff c _).mp hC))
    refine ⟨?_, ?_, ?_⟩
    · simp only [adversarialSeqAux, hStep, List.length_cons, hIH.1]
    · intro x hx
      simp only [adversarialSeqAux, hStep, List.mem_cons] at hx
      rcases hx with rfl | hTl
      · exact hPick.1
      · exact hIH.2.1 x hTl
    · simp only [adversarialSeqAux, hStep, runOnlinePolicyAux, hNotCont, Bool.false_eq_true, ↓reduceIte]
      have hM := hIH.2.2
      omega

private theorem adversarialSeq_properties {K : Nat} (pol : OnlinePagingPolicy K) (L : Nat)
    (c : List Nat) (hCap : c.length ≤ K) :
    (adversarialSeq pol L c).length = L ∧
    (∀ x, x ∈ adversarialSeq pol L c → x < K + 1) ∧
    (runOnlinePolicy pol c (adversarialSeq pol L c)).1 = L := by
  unfold adversarialSeq runOnlinePolicy
  exact adversarialSeqAux_properties pol L pol.initState c hCap

private theorem validPagingTrace_append_hits (K : Nat) (c : List Nat) (hCap : c.length ≤ K) :
    ∀ (hits rest : List Nat) (m : Nat),
      (∀ x, x ∈ hits → x ∈ c) →
      ValidPagingTrace K c rest m →
      ValidPagingTrace K c (hits ++ rest) m
  | [], _, _, _, hRest => hRest
  | h :: hs, rest, m, hAllIn, hRest =>
    ValidPagingTrace.hit c h (hs ++ rest) m hCap (hAllIn h List.mem_cons_self)
      (validPagingTrace_append_hits K c hCap hs rest m
        (fun x hx => hAllIn x (List.mem_cons_of_mem h hx)) hRest)

/-- If `c` is a `Nodup` list of length `K` inside `{0, ..., K}` and `v ∉ c` with `v < K + 1`,
    then every `x < K + 1` with `x ≠ v` belongs to `c`. -/
private theorem full_cache_contains_all_except (K : Nat) (c : List Nat) (v : Nat)
    (hNd : c.Nodup) (hLen : c.length = K)
    (hRange : ∀ x, x ∈ c → x < K + 1)
    (hvLt : v < K + 1) (hvNotIn : v ∉ c) :
    ∀ x, x < K + 1 → x ≠ v → x ∈ c := by
  intro x hxLt hxNe
  cases hCont : c.contains x with
  | true => exact (list_contains_eq_true_iff c x).mp hCont
  | false =>
    exfalso
    have hxIn : x ∉ c := fun hM => by
      have hT := (list_contains_eq_true_iff c x).mpr hM
      rw [hT] at hCont
      cases hCont
    have hBigLen : (x :: v :: c).length = K + 2 := by
      simp only [List.length_cons, hLen]
    have hBigNd : (x :: v :: c).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hvNotIn, hNd⟩⟩
      intro hIn
      rcases List.mem_cons.mp hIn with hEq | hInC
      · exact hxNe hEq
      · exact hxIn hInC
    have hLt : (List.range (K + 1)).length < (x :: v :: c).length := by
      rw [List.length_range, hBigLen]
      omega
    rcases nodup_exists_not_mem_of_lt_length (x :: v :: c) (List.range (K + 1)) hBigNd hLt with
      ⟨y, hyBig, hyNotR⟩
    have hyLt : y < K + 1 := by
      rcases List.mem_cons.mp hyBig with rfl | hTl
      · exact hxLt
      · rcases List.mem_cons.mp hTl with rfl | hInC
        · exact hvLt
        · exact hRange y hInC
    exact hyNotR (List.mem_range.mpr hyLt)

/-- Clairvoyant Belady farthest-in-future offline paging upper bound over `{0, ..., K}`:
    from any `K`-element `Nodup` cache inside `{0, ..., K}`, there exists a valid offline trace
    incurring `m` misses with `K * m ≤ seq.length + (K - 1)`. -/
private theorem belady_offline_upper_bound (K : Nat) (hK : 1 ≤ K) (n : Nat) :
    ∀ (seq c : List Nat),
      seq.length ≤ n →
      c.Nodup →
      c.length = K →
      (∀ x, x ∈ c → x < K + 1) →
      (∀ x, x ∈ seq → x < K + 1) →
      ∃ m : Nat, ValidPagingTrace K c seq m ∧ K * m ≤ seq.length + (K - 1) := by
  induction n with
  | zero =>
    intro seq c hLen _ hCap _ _
    cases seq with
    | nil => exact ⟨0, ValidPagingTrace.nil c (by omega), by omega⟩
    | cons _ _ => simp at hLen
  | succ n ih =>
    intro seq c hLen hNd hCap hCRange hSeqRange
    cases seq with
    | nil => exact ⟨0, ValidPagingTrace.nil c (by omega), by omega⟩
    | cons r rest =>
      have hRestLen : rest.length ≤ n := by
        simp only [List.length_cons] at hLen
        omega
      have hRestRange : ∀ x, x ∈ rest → x < K + 1 :=
        fun x hx => hSeqRange x (List.mem_cons_of_mem r hx)
      cases hContR : c.contains r with
      | true =>
        have hrIn : r ∈ c := (list_contains_eq_true_iff c r).mp hContR
        obtain ⟨mRest, hTrace, hBound⟩ := ih rest c hRestLen hNd hCap hCRange hRestRange
        refine ⟨mRest, ValidPagingTrace.hit c r rest mRest (by omega) hrIn hTrace, ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have hrIn : r ∉ c := fun hM => by
          have hT := (list_contains_eq_true_iff c r).mpr hM
          rw [hT] at hContR
          cases hContR
        have hTakeLt : (rest.take (K - 1)).length < c.length := by
          rw [List.length_take, hCap]
          omega
        rcases nodup_exists_not_mem_of_lt_length c (rest.take (K - 1)) hNd hTakeLt with
          ⟨v, hvInC, hvNotTake⟩
        let c' := r :: c.erase v
        have hEraseLen : (c.erase v).length + 1 = K := by
          have hE := length_erase_of_mem_local v c hvInC
          omega
        have hc'Len : c'.length = K := by
          dsimp only [c']
          simp only [List.length_cons]
          omega
        have hc'Nd : c'.Nodup := by
          dsimp only [c']
          refine List.nodup_cons.mpr ⟨?_, List.Nodup.erase v hNd⟩
          intro hrE
          exact hrIn (List.mem_of_mem_erase hrE)
        have hc'Range : ∀ x, x ∈ c' → x < K + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with hEq | hInE
          · subst hEq; exact hSeqRange x List.mem_cons_self
          · exact hCRange x (List.mem_of_mem_erase hInE)
        have hvNotC' : v ∉ c' := by
          intro hvIn
          rcases List.mem_cons.mp hvIn with hEq | hInE
          · rw [hEq] at hvInC
            exact hrIn hvInC
          · exact (nodup_not_mem_erase_local v c hNd) hInE
        have hTakeAllInC' : ∀ x, x ∈ rest.take (K - 1) → x ∈ c' := by
          intro x hx
          have hxInRest : x ∈ rest := List.mem_of_mem_take hx
          have hxNe : x ≠ v := fun hEq => hvNotTake (hEq ▸ hx)
          exact full_cache_contains_all_except K c' v hc'Nd hc'Len hc'Range
            (hCRange v hvInC) hvNotC' x (hRestRange x hxInRest) hxNe
        have hSub : ∀ x, x ∈ c' → x = r ∨ x ∈ c := by
          intro x hx
          rcases List.mem_cons.mp hx with hEq | hInE
          · exact Or.inl hEq
          · exact Or.inr (List.mem_of_mem_erase hInE)
        have hDropLen : (rest.drop (K - 1)).length ≤ n := by
          rw [List.length_drop]
          omega
        have hDropRange : ∀ x, x ∈ rest.drop (K - 1) → x < K + 1 :=
          fun x hx => hRestRange x (List.mem_of_mem_drop hx)
        obtain ⟨mTail, hTraceTail, hBoundTail⟩ :=
          ih (rest.drop (K - 1)) c' hDropLen hc'Nd hc'Len hc'Range hDropRange
        have hTraceRest : ValidPagingTrace K c' rest mTail := by
          rw [← List.take_append_drop (K - 1) rest]
          exact validPagingTrace_append_hits K c' (by omega)
            (rest.take (K - 1)) (rest.drop (K - 1)) mTail hTakeAllInC' hTraceTail
        refine ⟨mTail + 1,
          ValidPagingTrace.miss c c' r rest mTail (by omega) hrIn (by omega) List.mem_cons_self hSub hTraceRest,
          ?_⟩
        rw [List.length_drop] at hBoundTail
        by_cases hShort : rest.length ≤ K - 1
        · have hDropNil : rest.drop (K - 1) = [] := List.drop_eq_nil_of_le hShort
          rw [hDropNil] at hTraceTail
          have hm0 : mTail = 0 := by
            cases hTraceTail
            rfl
          subst hm0
          simp only [List.length_cons]
          omega
        · have hMul : K * (mTail + 1) = K * mTail + K := Nat.mul_succ K mTail
          simp only [List.length_cons]
          omega

/-- Split `seq` into a maximal prefix whose distinct elements together with `acc` number at most `K`. -/
def takePhaseAux (K : Nat) : List Nat → List Nat → List Nat × List Nat
  | _, [] => ([], [])
  | acc, r :: rest =>
    if acc.contains r then
      let (p, tl) := takePhaseAux K acc rest
      (r :: p, tl)
    else if acc.length < K then
      let (p, tl) := takePhaseAux K (r :: acc) rest
      (r :: p, tl)
    else
      ([], r :: rest)

private theorem takePhaseAux_spec (K : Nat) (seq : List Nat) :
    ∀ (acc : List Nat),
      acc.Nodup →
      acc.length ≤ K →
      let res := takePhaseAux K acc seq
      res.1 ++ res.2 = seq ∧
      ∃ S : List Nat,
        S.Nodup ∧
        S.length ≤ K ∧
        (∀ x, x ∈ acc → x ∈ S) ∧
        (∀ x, x ∈ res.1 → x ∈ S) ∧
        (∀ x, x ∈ S → x ∈ acc ∨ x ∈ res.1) ∧
        (∀ r rest, res.2 = r :: rest → S.length = K ∧ r ∉ S) := by
  induction seq with
  | nil =>
    intro acc hNd hLen
    exact ⟨rfl, acc, hNd, hLen, (fun _ h => h), (fun _ h => by cases h), (fun _ h => Or.inl h),
      (fun _ _ h => by cases h)⟩
  | cons r rest ih =>
    intro acc hNd hLen
    unfold takePhaseAux
    by_cases hIn : acc.contains r = true
    · simp only [hIn, ↓reduceIte]
      have hSub := ih acc hNd hLen
      rcases hSub with ⟨hApp, S, hSNd, hSLen, hAccS, hPS, hSSub, hTl⟩
      refine ⟨by simp only [List.cons_append, hApp], S, hSNd, hSLen, hAccS, ?_, ?_, hTl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hEq | hP
        · subst hEq; exact hAccS x ((list_contains_eq_true_iff acc x).mp hIn)
        · exact hPS x hP
      · intro x hx
        rcases hSSub x hx with hA | hP
        · exact Or.inl hA
        · exact Or.inr (List.mem_cons_of_mem r hP)
    · have hInF : acc.contains r = false := by
        cases hC : acc.contains r with
        | false => rfl
        | true => exact False.elim (hIn hC)
      simp only [hInF, Bool.false_eq_true, ↓reduceIte]
      by_cases hLt : acc.length < K
      · simp only [hLt, ↓reduceIte]
        have hrNotAcc : r ∉ acc := fun hM => hIn ((list_contains_eq_true_iff acc r).mpr hM)
        have hNd' : (r :: acc).Nodup := List.nodup_cons.mpr ⟨hrNotAcc, hNd⟩
        have hSub := ih (r :: acc) hNd' (by simp; omega)
        rcases hSub with ⟨hApp, S, hSNd, hSLen, hAccS, hPS, hSSub, hTl⟩
        refine ⟨by simp only [List.cons_append, hApp], S, hSNd, hSLen, ?_, ?_, ?_, hTl⟩
        · intro x hx
          exact hAccS x (List.mem_cons_of_mem r hx)
        · intro x hx
          rcases List.mem_cons.mp hx with hEq | hP
          · subst hEq; exact hAccS x List.mem_cons_self
          · exact hPS x hP
        · intro x hx
          rcases hSSub x hx with hA | hP
          · rcases List.mem_cons.mp hA with hEq | hOld
            · subst hEq; exact Or.inr List.mem_cons_self
            · exact Or.inl hOld
          · exact Or.inr (List.mem_cons_of_mem r hP)
      · simp only [hLt, ↓reduceIte]
        have hrNotAcc : r ∉ acc := fun hM => hIn ((list_contains_eq_true_iff acc r).mpr hM)
        refine ⟨rfl, acc, hNd, hLen, (fun _ h => h), (fun _ h => by cases h),
          (fun _ h => Or.inl h), ?_⟩
        intro r' rest' hEq
        injection hEq with hrEq _
        subst hrEq
        exact ⟨by omega, hrNotAcc⟩

private theorem validPagingTrace_split (K : Nat) (l1 : List Nat) :
    ∀ (l2 c0 : List Nat) (m : Nat),
      ValidPagingTrace K c0 (l1 ++ l2) m →
      ∃ (cMid : List Nat) (m1 m2 : Nat),
        cMid.length ≤ K ∧
        ValidPagingTrace K c0 l1 m1 ∧
        ValidPagingTrace K cMid l2 m2 ∧
        m = m1 + m2 ∧
        (∀ x, l1.getLast? = some x → x ∈ cMid) := by
  induction l1 with
  | nil =>
    intro l2 c0 m hTr
    have hCap : c0.length ≤ K := by
      cases hTr with
      | nil _ h => exact h
      | hit _ _ _ _ h _ _ => exact h
      | miss _ _ _ _ _ h _ _ _ _ _ => exact h
    exact ⟨c0, 0, m, hCap, ValidPagingTrace.nil c0 hCap, hTr, (Nat.zero_add m).symm,
      fun _ h => by cases h⟩
  | cons a xs ih =>
    intro l2 c0 m hTr
    simp only [List.cons_append] at hTr
    cases hTr with
    | hit _ _ _ _ hCap hIn hRest =>
      cases xs with
      | nil =>
        refine ⟨c0, 0, m, hCap, ValidPagingTrace.hit c0 a [] 0 hCap hIn (ValidPagingTrace.nil c0 hCap),
          hRest, (Nat.zero_add m).symm, ?_⟩
        intro x hx
        simp only [List.getLast?_singleton] at hx
        injection hx with hxEq
        subst hxEq
        exact hIn
      | cons b bs =>
        obtain ⟨cMid, m1, m2, hCapM, hT1, hT2, hM, hLast⟩ := ih l2 c0 m hRest
        refine ⟨cMid, m1, m2, hCapM, ValidPagingTrace.hit c0 a (b :: bs) m1 hCap hIn hT1, hT2, hM, ?_⟩
        intro x hx
        have hL : (a :: b :: bs).getLast? = (b :: bs).getLast? := by
          simp [List.getLast?_cons_cons]
        rw [hL] at hx
        exact hLast x hx
    | miss _ c' _ _ mPrev hCap hNotIn hCap' hIn' hSub hRest =>
      cases xs with
      | nil =>
        refine ⟨c', 1, mPrev, hCap',
          ValidPagingTrace.miss c0 c' a [] 0 hCap hNotIn hCap' hIn' hSub (ValidPagingTrace.nil c' hCap'),
          hRest, by omega, ?_⟩
        intro x hx
        simp only [List.getLast?_singleton] at hx
        injection hx with hxEq
        subst hxEq
        exact hIn'
      | cons b bs =>
        obtain ⟨cMid, m1, m2, hCapM, hT1, hT2, hM, hLast⟩ := ih l2 c' mPrev hRest
        refine ⟨cMid, m1 + 1, m2, hCapM,
          ValidPagingTrace.miss c0 c' a (b :: bs) m1 hCap hNotIn hCap' hIn' hSub hT1, hT2, by omega, ?_⟩
        intro x hx
        have hL : (a :: b :: bs).getLast? = (b :: bs).getLast? := by
          simp [List.getLast?_cons_cons]
        rw [hL] at hx
        exact hLast x hx

private theorem validPagingTrace_zero_misses_all_in (K : Nat) :
    ∀ (seq c : List Nat), ValidPagingTrace K c seq 0 → ∀ x, x ∈ seq → x ∈ c
  | [], _, _, _, h => by cases h
  | a :: xs, c, hTr, x, hx => by
    cases hTr with
    | hit _ _ _ _ _ hIn hRest =>
      rcases List.mem_cons.mp hx with rfl | hTl
      · exact hIn
      · exact validPagingTrace_zero_misses_all_in K xs c hRest x hTl

private theorem validPagingTrace_forces_miss (K : Nat) (c seq S : List Nat) (m : Nat)
    (hTr : ValidPagingTrace K c seq m) (hCap : c.length ≤ K)
    (hSNd : S.Nodup) (hSLen : K + 1 ≤ S.length)
    (hSIn : ∀ x, x ∈ S → x ∈ c ∨ x ∈ seq) :
    1 ≤ m := by
  cases m with
  | zero =>
    exfalso
    have hAllIn := validPagingTrace_zero_misses_all_in K seq c hTr
    have hLt : c.length < S.length := by omega
    rcases nodup_exists_not_mem_of_lt_length S c hSNd hLt with ⟨x, hxS, hxNotC⟩
    rcases hSIn x hxS with hC | hSeq
    · exact hxNotC hC
    · exact hxNotC (hAllIn x hSeq)
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem validPagingTrace_from_empty_ge_distinct (K : Nat) (seq : List Nat) :
    ∀ (c : List Nat) (m : Nat),
      ValidPagingTrace K c seq m →
      ∀ (S : List Nat), S.Nodup → (∀ x, x ∈ S → x ∈ seq) →
        (S.filter (fun x => !(c.contains x))).length ≤ m := by
  induction seq with
  | nil =>
    intro c m _ S _ hSub
    have hSNil : S = [] := by
      cases S with
      | nil => rfl
      | cons a _ => exact False.elim (List.not_mem_nil (hSub a List.mem_cons_self))
    subst hSNil
    exact Nat.zero_le _
  | cons r rest ih =>
    intro c m hTr S hSNd hSub
    cases hTr with
    | hit _ _ _ _ _ hIn hRest =>
      let S' := S.filter (fun x => decide (x ≠ r))
      have hS'Nd : S'.Nodup := nodup_filter_local _ S hSNd
      have hS'Sub : ∀ x, x ∈ S' → x ∈ rest := by
        intro x hx
        have hF := List.mem_filter.mp hx
        have hNe : x ≠ r := of_decide_eq_true hF.2
        rcases List.mem_cons.mp (hSub x hF.1) with rfl | hInR
        · exact False.elim (hNe rfl)
        · exact hInR
      have hIH := ih c m hRest S' hS'Nd hS'Sub
      have hEq :
          S.filter (fun x => !(c.contains x)) = S'.filter (fun x => !(c.contains x)) := by
        dsimp only [S']
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases hEqR : x = r
        · subst hEqR
          have hC := (list_contains_eq_true_iff c x).mpr hIn
          have hDecF : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
          simp only [hC, hDecF, Bool.not_true, Bool.false_and]
        · have hDecT : decide (x ≠ r) = true := decide_eq_true hEqR
          simp only [hDecT, Bool.and_true]
      rw [hEq]
      exact hIH
    | miss _ c' _ _ mPrev _ _ _ _ hC'Sub hRest =>
      let S' := S.filter (fun x => decide (x ≠ r))
      have hS'Nd : S'.Nodup := nodup_filter_local _ S hSNd
      have hS'Sub : ∀ x, x ∈ S' → x ∈ rest := by
        intro x hx
        have hF := List.mem_filter.mp hx
        have hNe : x ≠ r := of_decide_eq_true hF.2
        rcases List.mem_cons.mp (hSub x hF.1) with rfl | hInR
        · exact False.elim (hNe rfl)
        · exact hInR
      have hIH := ih c' mPrev hRest S' hS'Nd hS'Sub
      have hStep :
          ∀ (L : List Nat), L.Nodup →
            (L.filter (fun x => !(c.contains x))).length ≤
              ((L.filter (fun x => decide (x ≠ r))).filter (fun x => !(c'.contains x))).length + 1 := by
        intro L hLNd
        induction L with
        | nil => simp
        | cons a as ihL =>
          have hPair := List.nodup_cons.mp hLNd
          by_cases haR : a = r
          · subst haR
            have hFSub : ∀ l : List Nat, a ∉ l →
                (l.filter (fun x => !(c.contains x))).length ≤
                  ((l.filter (fun x => decide (x ≠ a))).filter (fun x => !(c'.contains x))).length := by
              intro l hNotA
              induction l with
              | nil => simp
              | cons b bs ihB =>
                have hbNe : b ≠ a := fun hEq => hNotA (hEq ▸ List.mem_cons_self)
                have hBsNotA : a ∉ bs := fun hIn => hNotA (List.mem_cons_of_mem b hIn)
                have hBih := ihB hBsNotA
                simp only [List.filter_cons, decide_eq_true hbNe, ↓reduceIte]
                cases hCb : c.contains b with
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases c'.contains b with
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    omega
                  | false =>
                    simp only [Bool.not_false, ↓reduceIte, List.length_cons]
                    omega
                | false =>
                  have hbNotC : b ∉ c := fun hM => by
                    have hT := (list_contains_eq_true_iff c b).mpr hM
                    rw [hT] at hCb
                    cases hCb
                  have hbNotC' : b ∉ c' := fun hM => by
                    rcases hC'Sub b hM with hEq | hInC
                    · exact hbNe hEq
                    · exact hbNotC hInC
                  have hC'b : c'.contains b = false := by
                    cases h : c'.contains b with
                    | false => rfl
                    | true => exact False.elim (hbNotC' ((list_contains_eq_true_iff c' b).mp h))
                  simp only [hC'b, Bool.not_false, ↓reduceIte, List.length_cons]
                  omega
            have hRestEq := hFSub as hPair.1
            have hDecF : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
            simp only [List.filter_cons, hDecF, Bool.false_eq_true, ↓reduceIte]
            cases c.contains a with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              omega
            | false =>
              simp only [Bool.not_false, ↓reduceIte, List.length_cons]
              omega
          · have hI := ihL hPair.2
            simp only [List.filter_cons, decide_eq_true haR, ↓reduceIte]
            cases hCa : c.contains a with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases c'.contains a with
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                omega
              | false =>
                simp only [Bool.not_false, ↓reduceIte, List.length_cons]
                omega
            | false =>
              have haNotC : a ∉ c := fun hM => by
                have hT := (list_contains_eq_true_iff c a).mpr hM
                rw [hT] at hCa
                cases hCa
              have haNotC' : a ∉ c' := fun hM => by
                rcases hC'Sub a hM with hEq | hInC
                · exact haR hEq
                · exact haNotC hInC
              have hC'a : c'.contains a = false := by
                cases h : c'.contains a with
                | false => rfl
                | true => exact False.elim (haNotC' ((list_contains_eq_true_iff c' a).mp h))
              simp only [hC'a, Bool.not_false, ↓reduceIte, List.length_cons]
              omega
      have hB := hStep S hSNd
      dsimp only [S'] at hIH
      omega

private theorem lruStep_invariants (K : Nat) (hK : 1 ≤ K) (c : List Nat) (r : Nat)
    (hNd : c.Nodup) (hCap : c.length ≤ K) :
    let (c', _) := lruStep K c r
    c'.Nodup ∧ c'.length ≤ K ∧ c'.head? = some r ∧ r ∈ c' ∧
    (∀ x, x ∈ c' → x = r ∨ x ∈ c) := by
  unfold lruStep
  by_cases hIn : c.contains r = true
  · simp only [hIn, ↓reduceIte]
    have hrIn : r ∈ c := (list_contains_eq_true_iff c r).mp hIn
    have hELen := length_erase_of_mem_local r c hrIn
    refine ⟨List.nodup_cons.mpr ⟨nodup_not_mem_erase_local r c hNd, List.Nodup.erase r hNd⟩,
      by simp; omega, rfl, List.mem_cons_self, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hE
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_erase hE)
  · have hInF : c.contains r = false := by
      cases hC : c.contains r with
      | false => rfl
      | true => exact False.elim (hIn hC)
    simp only [hInF, Bool.false_eq_true, ↓reduceIte]
    have hrNotIn : r ∉ c := fun hM => hIn ((list_contains_eq_true_iff c r).mpr hM)
    have hConsNd : (r :: c).Nodup := List.nodup_cons.mpr ⟨hrNotIn, hNd⟩
    have hTakeEq : (r :: c).take K = r :: c.take (K - 1) := by
      cases K with
      | zero => omega
      | succ kp => rfl
    refine ⟨nodup_take_local K (r :: c) hConsNd, by rw [List.length_take]; omega,
      by rw [hTakeEq]; rfl, by rw [hTakeEq]; exact List.mem_cons_self, ?_⟩
    intro x hx
    have hM := List.mem_of_mem_take hx
    rcases List.mem_cons.mp hM with rfl | hInC
    · exact Or.inl rfl
    · exact Or.inr hInC

/-- Prefix of list `l` strictly before the first occurrence of `x`. -/
def prefixBefore (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: rest => if a = x then [] else a :: prefixBefore x rest

private theorem prefixBefore_spec (x : Nat) (l : List Nat) :
    l.Nodup → x ∈ l →
      (prefixBefore x l).Nodup ∧
      x ∉ prefixBefore x l ∧
      (∀ y, y ∈ prefixBefore x l → y ∈ l) ∧
      ∃ suf : List Nat, l = prefixBefore x l ++ x :: suf := by
  induction l with
  | nil =>
    intro _ h
    cases h
  | cons a rest ih =>
    intro hNd hIn
    have hPair := List.nodup_cons.mp hNd
    by_cases ha : a = x
    · subst ha
      simp only [prefixBefore, ↓reduceIte]
      exact ⟨List.nodup_nil, List.not_mem_nil, (fun _ h => by cases h), rest, rfl⟩
    · rcases List.mem_cons.mp hIn with hEq | hTl
      · exact False.elim (ha hEq.symm)
      · obtain ⟨hPNd, hxNotP, hPSub, suf, hApp⟩ := ih hPair.2 hTl
        have haNotP : a ∉ prefixBefore x rest := fun hM => hPair.1 (hPSub a hM)
        unfold prefixBefore
        simp only [ha, ↓reduceIte]
        refine ⟨List.nodup_cons.mpr ⟨haNotP, hPNd⟩, ?_, ?_, suf, by simp only [List.cons_append, ← hApp]⟩
        · intro hM
          rcases List.mem_cons.mp hM with hEq | hInP
          · exact ha hEq.symm
          · exact hxNotP hInP
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hInP
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hPSub y hInP)

private theorem nodup_length_le_of_subset (l1 : List Nat) :
    ∀ (l2 : List Nat), l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a xs ih =>
    intro l2 hNd hSub
    have hPair := List.nodup_cons.mp hNd
    have haIn : a ∈ l2 := hSub a List.mem_cons_self
    have hRestSub : ∀ y, y ∈ xs → y ∈ l2.erase a := by
      intro y hy
      have hNe : y ≠ a := fun hEq => hPair.1 (hEq ▸ hy)
      exact mem_erase_of_ne_local hNe l2 (hSub y (List.mem_cons_of_mem a hy))
    have hLe := ih (l2.erase a) hPair.2 hRestSub
    have hErase := length_erase_of_mem_local a l2 haIn
    simp only [List.length_cons]
    omega

private theorem prefixBefore_erase_sub (x r : Nat) (hNe : r ≠ x) (l : List Nat) :
    x ∈ l → ∀ y, y ∈ prefixBefore x (l.erase r) → y ∈ prefixBefore x l := by
  induction l with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hIn y hy
    by_cases haR : a = r
    · subst haR
      have hEraseEq : (a :: rest).erase a = rest := by simp
      rw [hEraseEq] at hy
      unfold prefixBefore
      simp only [hNe, ↓reduceIte]
      exact List.mem_cons_of_mem a hy
    · have hBeqF : (a == r) = false := beq_false_of_ne haR
      have hEraseEq : (a :: rest).erase r = a :: rest.erase r := by
        simp [hBeqF]
      rw [hEraseEq] at hy
      by_cases haX : a = x
      · subst haX
        simp only [prefixBefore, ↓reduceIte] at hy
        cases hy
      · simp only [prefixBefore, haX, ↓reduceIte] at hy ⊢
        rcases List.mem_cons.mp hy with rfl | hTl
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hIn with hEq | hXRest
          · exact False.elim (haX hEq.symm)
          · exact List.mem_cons_of_mem a (ih hXRest y hTl)

/-- Key LRU Recency-Retention Lemma:
    If `x` is in LRU cache `c` and every element strictly ahead of `x` in `c` belongs to a
    phase set `S` (`S.Nodup`, `S.length ≤ K`, `x ∈ S`), then serving any request `r ∈ S`
    keeps `x` in `c'` and preserves `prefixBefore x c' ⊆ S`. -/
private theorem lruStep_retains_phase_member (K : Nat) (S c : List Nat) (x r : Nat)
    (hSLen : S.length ≤ K) (hxS : x ∈ S) (hrS : r ∈ S)
    (hcNd : c.Nodup) (hxC : x ∈ c)
    (hPrefS : ∀ y, y ∈ prefixBefore x c → y ∈ S) :
    let c' := (lruStep K c r).1
    x ∈ c' ∧ (∀ y, y ∈ prefixBefore x c' → y ∈ S) := by
  unfold lruStep
  by_cases hIn : c.contains r = true
  · simp only [hIn, ↓reduceIte]
    by_cases hrx : r = x
    · subst hrx
      refine ⟨List.mem_cons_self, ?_⟩
      intro y hy
      simp only [prefixBefore, ↓reduceIte] at hy
      cases hy
    · have hxErase : x ∈ c.erase r := mem_erase_of_ne_local (Ne.symm hrx) c hxC
      refine ⟨List.mem_cons_of_mem r hxErase, ?_⟩
      intro y hy
      simp only [prefixBefore, hrx, ↓reduceIte] at hy
      rcases List.mem_cons.mp hy with rfl | hTl
      · exact hrS
      · exact hPrefS y (prefixBefore_erase_sub x r hrx c hxC y hTl)
  · have hInF : c.contains r = false := by
      cases hC : c.contains r with
      | false => rfl
      | true => exact False.elim (hIn hC)
    simp only [hInF, Bool.false_eq_true, ↓reduceIte]
    have hrNotC : r ∉ c := fun hM => hIn ((list_contains_eq_true_iff c r).mpr hM)
    have hrx : r ≠ x := fun hEq => hrNotC (hEq ▸ hxC)
    obtain ⟨hPNd, hxNotP, hPSub, suf, hApp⟩ := prefixBefore_spec x c hcNd hxC
    have hrNotP : r ∉ prefixBefore x c := fun hM => hrNotC (hPSub r hM)
    have hAugNd : (r :: x :: prefixBefore x c).Nodup :=
      List.nodup_cons.mpr ⟨fun hM => by
        rcases List.mem_cons.mp hM with hEq | hInP
        · exact hrx hEq
        · exact hrNotP hInP,
        List.nodup_cons.mpr ⟨hxNotP, hPNd⟩⟩
    have hAugSub : ∀ y, y ∈ r :: x :: prefixBefore x c → y ∈ S := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hTl
      · exact hrS
      · rcases List.mem_cons.mp hTl with rfl | hInP
        · exact hxS
        · exact hPrefS y hInP
    have hLenLe := nodup_length_le_of_subset (r :: x :: prefixBefore x c) S hAugNd hAugSub
    simp only [List.length_cons] at hLenLe
    have hPrefLt : (prefixBefore x c).length + 2 ≤ K := by omega
    have hTakeApp :
        (r :: c).take K = (r :: prefixBefore x c) ++ x :: suf.take (K - ((prefixBefore x c).length + 2)) := by
      have hStep1 : (r :: c).take K = (r :: (prefixBefore x c ++ x :: suf)).take K :=
        congrArg (fun l => (r :: l).take K) hApp
      have hRew : r :: (prefixBefore x c ++ x :: suf) = (r :: prefixBefore x c ++ [x]) ++ suf := by
        simp [List.append_assoc]
      have hLenLeft : (r :: prefixBefore x c ++ [x]).length = (prefixBefore x c).length + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hTakeLeft : (r :: prefixBefore x c ++ [x]).take K = r :: prefixBefore x c ++ [x] := by
        apply List.take_of_length_le
        omega
      rw [hStep1, hRew, List.take_append, hTakeLeft, hLenLeft]
      simp [List.append_assoc]
    rw [hTakeApp]
    have hxInTake : x ∈ (r :: prefixBefore x c) ++ x :: suf.take (K - ((prefixBefore x c).length + 2)) := by
      simp
    refine ⟨hxInTake, ?_⟩
    have hPrefTake :
        ∀ (p t : List Nat), x ∉ p → prefixBefore x (p ++ x :: t) = p := by
      intro p t
      induction p with
      | nil => intro _; simp [prefixBefore]
      | cons a as ih =>
        intro hNotIn
        have haNe : a ≠ x := fun hEq => hNotIn (hEq ▸ List.mem_cons_self)
        have hAsNot : x ∉ as := fun hM => hNotIn (List.mem_cons_of_mem a hM)
        simp only [List.cons_append, prefixBefore, haNe, ↓reduceIte, ih hAsNot]
    have hxNotRP : x ∉ r :: prefixBefore x c := by
      intro hM
      rcases List.mem_cons.mp hM with hEq | hInP
      · exact hrx hEq.symm
      · exact hxNotP hInP
    rw [hPrefTake (r :: prefixBefore x c) _ hxNotRP]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hInP
    · exact hrS
    · exact hPrefS y hInP

/-- LRU phase miss bound:
    Given a phase set `S` (`S.Nodup`, `S.length ≤ K`) and an already-retained subset `locked ⊆ S`
    whose elements are already in `c` with `prefixBefore x c ⊆ S`, running LRU over any sequence
    `seq` whose elements all lie in `S` incurs at most `(S.filter (· ∉ locked)).length` misses. -/
private theorem lru_misses_in_phase_bound (K : Nat) (hK : 1 ≤ K) (S : List Nat)
    (hSNd : S.Nodup) (hSLen : S.length ≤ K) (seq : List Nat) :
    ∀ (c locked : List Nat),
      c.Nodup →
      c.length ≤ K →
      (∀ r, r ∈ seq → r ∈ S) →
      (∀ x, x ∈ locked → x ∈ S ∧ x ∈ c ∧ (∀ y, y ∈ prefixBefore x c → y ∈ S)) →
      (runLruCache K c seq).1 ≤ (S.filter (fun x => !(locked.contains x))).length := by
  induction seq with
  | nil => intro _ _ _ _ _ _; exact Nat.zero_le _
  | cons r rest ih =>
    intro c locked hcNd hcCap hSeqS hLocked
    have hrS : r ∈ S := hSeqS r List.mem_cons_self
    have hRestS : ∀ x, x ∈ rest → x ∈ S := fun x hx => hSeqS x (List.mem_cons_of_mem r hx)
    have hInv := lruStep_invariants K hK c r hcNd hcCap
    rcases hStep : lruStep K c r with ⟨c', isMiss⟩
    rw [hStep] at hInv
    dsimp only [runLruCache]
    rw [hStep]
    dsimp only
    have hLockedNext : ∀ x, x ∈ locked → x ∈ S ∧ x ∈ c' ∧ (∀ y, y ∈ prefixBefore x c' → y ∈ S) := by
      intro x hxL
      rcases hLocked x hxL with ⟨hxS, hxC, hxPref⟩
      have hRet := lruStep_retains_phase_member K S c x r hSLen hxS hrS hcNd hxC hxPref
      rw [hStep] at hRet
      exact ⟨hxS, hRet.1, hRet.2⟩
    cases isMiss with
    | false =>
      have hIH := ih c' locked hInv.1 hInv.2.1 hRestS hLockedNext
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact hIH
    | true =>
      have hrNotLocked : r ∉ locked := by
        intro hrL
        have hrInC := (hLocked r hrL).2.1
        unfold lruStep at hStep
        have hCont := (list_contains_eq_true_iff c r).mpr hrInC
        simp only [hCont, ↓reduceIte] at hStep
        injection hStep with _ hFalse
        cases hFalse
      have hrHead : c'.head? = some r := hInv.2.2.1
      have hrPrefNil : prefixBefore r c' = [] := by
        cases c' with
        | nil => cases hrHead
        | cons a _ =>
          injection hrHead with ha
          subst ha
          simp [prefixBefore]
      have hLockedExt :
          ∀ x, x ∈ r :: locked → x ∈ S ∧ x ∈ c' ∧ (∀ y, y ∈ prefixBefore x c' → y ∈ S) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hOld
        · exact ⟨hrS, hInv.2.2.2.1, fun y hy => by rw [hrPrefNil] at hy; cases hy⟩
        · exact hLockedNext x hOld
      have hIH := ih c' (r :: locked) hInv.1 hInv.2.1 hRestS hLockedExt
      have hDrop :
          (S.filter (fun x => !((r :: locked).contains x))).length + 1 =
            (S.filter (fun x => !(locked.contains x))).length := by
        have hAux : ∀ (L : List Nat), L.Nodup → r ∈ L →
            (L.filter (fun x => !((r :: locked).contains x))).length + 1 =
              (L.filter (fun x => !(locked.contains x))).length := by
          intro L hLNd hrL
          induction L with
          | nil => cases hrL
          | cons a as ihL =>
            have hPair := List.nodup_cons.mp hLNd
            by_cases haR : a = r
            · subst haR
              have hNotLockedB : locked.contains a = false := by
                cases h : locked.contains a with
                | false => rfl
                | true => exact False.elim (hrNotLocked ((list_contains_eq_true_iff locked a).mp h))
              have hInNew : (a :: locked).contains a = true :=
                (list_contains_eq_true_iff (a :: locked) a).mpr List.mem_cons_self
              have hTailEq :
                  as.filter (fun x => !((a :: locked).contains x)) =
                    as.filter (fun x => !(locked.contains x)) := by
                apply List.filter_congr
                intro x hx
                have hNe : x ≠ a := fun hEq => hPair.1 (hEq ▸ hx)
                have hSame : (a :: locked).contains x = locked.contains x := by
                  cases hC : locked.contains x with
                  | true =>
                    exact (list_contains_eq_true_iff (a :: locked) x).mpr
                      (List.mem_cons_of_mem a ((list_contains_eq_true_iff locked x).mp hC))
                  | false =>
                    cases hC2 : (a :: locked).contains x with
                    | false => rfl
                    | true =>
                      rcases List.mem_cons.mp ((list_contains_eq_true_iff (a :: locked) x).mp hC2) with hEq | hInL
                      · exact False.elim (hNe hEq)
                      · have hT := (list_contains_eq_true_iff locked x).mpr hInL
                        rw [hT] at hC
                        cases hC
                rw [hSame]
              simp only [List.filter_cons, hInNew, hNotLockedB, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte, List.length_cons, hTailEq]
            · rcases List.mem_cons.mp hrL with hEq | hrAs
              · exact False.elim (haR hEq.symm)
              · have hSame : (r :: locked).contains a = locked.contains a := by
                  cases hC : locked.contains a with
                  | true =>
                    exact (list_contains_eq_true_iff (r :: locked) a).mpr
                      (List.mem_cons_of_mem r ((list_contains_eq_true_iff locked a).mp hC))
                  | false =>
                    cases hC2 : (r :: locked).contains a with
                    | false => rfl
                    | true =>
                      rcases List.mem_cons.mp ((list_contains_eq_true_iff (r :: locked) a).mp hC2) with hEq | hInL
                      · exact False.elim (haR hEq)
                      · have hT := (list_contains_eq_true_iff locked a).mpr hInL
                        rw [hT] at hC
                        cases hC
                have hIL := ihL hPair.2 hrAs
                simp only [List.filter_cons, hSame]
                cases locked.contains a with
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact hIL
                | false =>
                  simp only [Bool.not_false, ↓reduceIte, List.length_cons]
                  omega
        exact hAux S hSNd hrS
      simp only [↓reduceIte]
      omega

private theorem runLruCache_append (K : Nat) :
    ∀ (l1 l2 c : List Nat),
      (runLruCache K c (l1 ++ l2)).1 =
        (runLruCache K c l1).1 + (runLruCache K (runLruCache K c l1).2 l2).1 ∧
      (runLruCache K c (l1 ++ l2)).2 =
        (runLruCache K (runLruCache K c l1).2 l2).2
  | [], l2, c => by
    simp only [List.nil_append, runLruCache, Nat.zero_add, and_self]
  | r :: xs, l2, c => by
    simp only [List.cons_append, runLruCache]
    rcases lruStep K c r with ⟨c', isMiss⟩
    dsimp only
    have ih := runLruCache_append K xs l2 c'
    refine ⟨?_, ih.2⟩
    rw [ih.1]
    omega

private theorem runLruCache_single_le_one (K : Nat) (c : List Nat) (r : Nat) :
    (runLruCache K c [r]).1 ≤ 1 := by
  simp only [runLruCache]
  rcases lruStep K c r with ⟨_, b⟩
  cases b <;> simp

private theorem validPagingTrace_transport (K : Nat) (s : List Nat) :
    ∀ (a b : List Nat) (m : Nat),
      a.length ≤ K →
      (∀ y, y ∈ a ↔ y ∈ b) →
      ValidPagingTrace K b s m →
      ValidPagingTrace K a s m := by
  induction s with
  | nil =>
    intro a b m haCap _ hT
    cases hT
    exact ValidPagingTrace.nil a haCap
  | cons req tl ihS =>
    intro a b m haCap hEqv hT
    cases hT with
    | hit _ _ _ _ _ hInB hR =>
      exact ValidPagingTrace.hit a req tl m haCap ((hEqv req).mpr hInB)
        (ihS a b m haCap hEqv hR)
    | miss _ b' _ _ mPrev _ hNotB hCapB' hInB' hSubB' hR =>
      exact ValidPagingTrace.miss a b' req tl mPrev haCap
        (fun hInA => hNotB ((hEqv req).mp hInA)) hCapB' hInB'
        (fun z hz => (hSubB' z hz).imp id (fun hZ => (hEqv z).mpr hZ)) hR

private theorem runLruCache_invariants (K : Nat) (hK : 1 ≤ K) (seq : List Nat) :
    ∀ (c : List Nat), c.Nodup → c.length ≤ K →
      (runLruCache K c seq).2.Nodup ∧
      (runLruCache K c seq).2.length ≤ K ∧
      (∀ x, seq.getLast? = some x → (runLruCache K c seq).2.head? = some x) ∧
      ValidPagingTrace K c seq (runLruCache K c seq).1 := by
  induction seq with
  | nil =>
    intro c hNd hCap
    exact ⟨hNd, hCap, (fun _ h => by cases h), ValidPagingTrace.nil c hCap⟩
  | cons r rest ih =>
    intro c hNd hCap
    have hInv := lruStep_invariants K hK c r hNd hCap
    rcases hStep : lruStep K c r with ⟨c', isMiss⟩
    rw [hStep] at hInv
    have hIH := ih c' hInv.1 hInv.2.1
    dsimp only [runLruCache]
    rw [hStep]
    dsimp only
    refine ⟨hIH.1, hIH.2.1, ?_, ?_⟩
    · intro x hx
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton] at hx
        injection hx with hxEq
        subst hxEq
        exact hInv.2.2.1
      | cons b bs =>
        have hL : (r :: b :: bs).getLast? = (b :: bs).getLast? := by
          simp [List.getLast?_cons_cons]
        rw [hL] at hx
        exact hIH.2.2.1 x hx
    · cases isMiss with
      | false =>
        have hrIn : r ∈ c := by
          unfold lruStep at hStep
          cases hCont : c.contains r with
          | true => exact (list_contains_eq_true_iff c r).mp hCont
          | false =>
            simp only [hCont, Bool.false_eq_true, ↓reduceIte] at hStep
            injection hStep with _ hEq
            cases hEq
        have hc'Same : ∀ y, y ∈ c' ↔ y ∈ c := by
          unfold lruStep at hStep
          have hCont := (list_contains_eq_true_iff c r).mpr hrIn
          simp only [hCont, ↓reduceIte] at hStep
          injection hStep with hc'Eq _
          subst hc'Eq
          intro y
          constructor
          · intro hy
            rcases List.mem_cons.mp hy with rfl | hE
            · exact hrIn
            · exact List.mem_of_mem_erase hE
          · intro hy
            by_cases hyr : y = r
            · subst hyr; exact List.mem_cons_self
            · exact List.mem_cons_of_mem r (mem_erase_of_ne_local hyr c hy)
        have hTrRest := validPagingTrace_transport K rest c c' (runLruCache K c' rest).1
          hCap (fun y => (hc'Same y).symm) hIH.2.2.2
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ValidPagingTrace.hit c r rest _ hCap hrIn hTrRest
      | true =>
        have hrNotIn : r ∉ c := by
          unfold lruStep at hStep
          cases hCont : c.contains r with
          | false =>
            intro hM
            have hT := (list_contains_eq_true_iff c r).mpr hM
            rw [hT] at hCont
            cases hCont
          | true =>
            simp only [hCont, ↓reduceIte] at hStep
            injection hStep with _ hEq
            cases hEq
        simp only [↓reduceIte]
        have hComm : 1 + (runLruCache K c' rest).1 = (runLruCache K c' rest).1 + 1 := by omega
        rw [hComm]
        exact ValidPagingTrace.miss c c' r rest _ hCap hrNotIn hInv.2.1 hInv.2.2.2.1 hInv.2.2.2.2 hIH.2.2.2

/-- Aligned Sleator-Tarjan tail bound:
    When `rPrev` is ALREADY at the head of `cLru` AND present in `cOpt`, LRU incurs at most
    `K * mOpt + (K - 1)` misses on `seq`. -/
private theorem lru_sleator_tarjan_aligned (K : Nat) (hK : 1 ≤ K) (n : Nat) :
    ∀ (seq cLru cOpt : List Nat) (rPrev mOpt : Nat),
      seq.length ≤ n →
      cLru.Nodup →
      cLru.length ≤ K →
      cLru.head? = some rPrev →
      cOpt.length ≤ K →
      rPrev ∈ cOpt →
      ValidPagingTrace K cOpt seq mOpt →
      lruMisses K cLru seq ≤ K * mOpt + (K - 1) := by
  induction n with
  | zero =>
    intro seq cLru _ _ _ hLen _ _ _ _ _ _
    cases seq with
    | nil => simp [lruMisses, runLruCache]
    | cons _ _ => simp at hLen
  | succ n ih =>
    intro seq cLru cOpt rPrev mOpt hLen hLruNd hLruCap hLruHead hOptCap hOptIn hOptTr
    have hSpec := takePhaseAux_spec K seq [rPrev] (nodup_singleton_local rPrev) (by simp; omega)
    rcases hSplit : takePhaseAux K [rPrev] seq with ⟨q, tl⟩
    rw [hSplit] at hSpec
    dsimp only at hSpec
    rcases hSpec with ⟨hApp, S, hSNd, hSLen, hRPrevS, hQS, hSSub, hTlSpec⟩
    have hrPrevInS : rPrev ∈ S := hRPrevS rPrev List.mem_cons_self
    have hrPrevInLru : rPrev ∈ cLru := by
      cases cLru with
      | nil => cases hLruHead
      | cons a _ =>
        injection hLruHead with ha
        subst ha
        exact List.mem_cons_self
    have hrPrevPrefNil : prefixBefore rPrev cLru = [] := by
      cases cLru with
      | nil => cases hLruHead
      | cons a _ =>
        injection hLruHead with ha
        subst ha
        simp [prefixBefore]
    have hQMisses : (runLruCache K cLru q).1 ≤ K - 1 := by
      have hB := lru_misses_in_phase_bound K hK S hSNd hSLen q cLru [rPrev] hLruNd hLruCap hQS
        (fun x hx => by
          have hxEq := List.mem_singleton.mp hx
          subst hxEq
          exact ⟨hrPrevInS, hrPrevInLru, fun y hy => by rw [hrPrevPrefNil] at hy; cases hy⟩)
      have hFilterLen : (S.filter (fun x => !([rPrev].contains x))).length + 1 = S.length := by
        have hAux : ∀ (L : List Nat), L.Nodup → rPrev ∈ L →
            (L.filter (fun x => !([rPrev].contains x))).length + 1 = L.length := by
          intro L hLNd hrInL
          induction L with
          | nil => cases hrInL
          | cons a as ihL =>
            have hPair := List.nodup_cons.mp hLNd
            by_cases ha : a = rPrev
            · subst ha
              have hIn1 : ([a].contains a) = true :=
                (list_contains_eq_true_iff [a] a).mpr List.mem_cons_self
              have hAll : as.filter (fun x => !([a].contains x)) = as := by
                apply List.filter_eq_self.mpr
                intro x hx
                have hNe : x ≠ a := fun hEq => hPair.1 (hEq ▸ hx)
                have hNotC : ([a].contains x) = false := by
                  cases hC : [a].contains x with
                  | false => rfl
                  | true =>
                    have hM := List.mem_singleton.mp ((list_contains_eq_true_iff [a] x).mp hC)
                    exact False.elim (hNe hM)
                rw [hNotC]
                rfl
              simp only [List.filter_cons, hIn1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                hAll, List.length_cons]
            · rcases List.mem_cons.mp hrInL with hEq | hrAs
              · exact False.elim (ha hEq.symm)
              · have hNotC : ([rPrev].contains a) = false := by
                  cases hC : [rPrev].contains a with
                  | false => rfl
                  | true =>
                    have hM := List.mem_singleton.mp ((list_contains_eq_true_iff [rPrev] a).mp hC)
                    exact False.elim (ha hM)
                simp only [List.filter_cons, hNotC, Bool.not_false, ↓reduceIte, List.length_cons]
                have hI := ihL hPair.2 hrAs
                omega
        exact hAux S hSNd hrPrevInS
      omega
    cases tl with
    | nil =>
      rw [List.append_nil] at hApp
      subst hApp
      unfold lruMisses
      omega
    | cons rNext rest =>
      have hFull := hTlSpec rNext rest rfl
      have hSeqEq : seq = (q ++ [rNext]) ++ rest := by
        rw [← hApp]
        simp [List.append_assoc]
      rw [hSeqEq] at hOptTr
      obtain ⟨cOptMid, mBlock, mRest, hOptMidCap, hOptBlock, hOptRest, hMSum, hOptLast⟩ :=
        validPagingTrace_split K (q ++ [rNext]) rest cOpt mOpt hOptTr
      have hrNextInOptMid : rNext ∈ cOptMid := hOptLast rNext (by simp)
      have hBlockMissGe : 1 ≤ mBlock := by
        apply validPagingTrace_forces_miss K cOpt (q ++ [rNext]) (rNext :: S) mBlock
          hOptBlock hOptCap (List.nodup_cons.mpr ⟨hFull.2, hSNd⟩) (by simp; omega)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxS
        · exact Or.inr (by simp)
        · rcases hSSub x hxS with hInAcc | hInQ
          · have hxEq := List.mem_singleton.mp hInAcc
            subst hxEq
            exact Or.inl hOptIn
          · exact Or.inr (List.mem_append_left [rNext] hInQ)
      have hLruBlockInv := runLruCache_invariants K hK (q ++ [rNext]) cLru hLruNd hLruCap
      have hLruMidHead : (runLruCache K cLru (q ++ [rNext])).2.head? = some rNext :=
        hLruBlockInv.2.2.1 rNext (by simp)
      have hLruBlockMiss : (runLruCache K cLru (q ++ [rNext])).1 ≤ K := by
        have hAppLru := (runLruCache_append K q [rNext] cLru).1
        have hSingle := runLruCache_single_le_one K (runLruCache K cLru q).2 rNext
        omega
      have hRestLen : rest.length ≤ n := by
        have hL : seq.length = q.length + 1 + rest.length := by
          rw [hSeqEq]
          simp
          omega
        omega
      have hIH := ih rest
        (runLruCache K cLru (q ++ [rNext])).2 cOptMid rNext mRest
        hRestLen hLruBlockInv.1 hLruBlockInv.2.1 hLruMidHead hOptMidCap hrNextInOptMid hOptRest
      unfold lruMisses at hIH ⊢
      rw [hSeqEq, (runLruCache_append K (q ++ [rNext]) rest cLru).1]
      have hMul : K * mOpt = K * mBlock + K * mRest := by
        rw [hMSum, Nat.mul_add]
      have hKLe : K ≤ K * mBlock := by
        have h1 : K * 1 ≤ K * mBlock := Nat.mul_le_mul_left K hBlockMissGe
        omega
      omega

/-- Sleator-Tarjan `K`-Competitive Upper Bound for Deterministic LRU (arbitrary initial caches):
    `lruMisses K cLru0 seq ≤ K * mOpt + K`. -/
private theorem lru_k_competitive_arbitrary (K : Nat) (hK : 1 ≤ K)
    (cLru0 cOpt0 seq : List Nat) (mOpt : Nat)
    (hLruNd : cLru0.Nodup) (hLruCap : cLru0.length ≤ K)
    (hOptCap : cOpt0.length ≤ K) (hOptTr : ValidPagingTrace K cOpt0 seq mOpt) :
    lruMisses K cLru0 seq ≤ K * mOpt + K := by
  have hSpec := takePhaseAux_spec K seq [] List.nodup_nil (Nat.zero_le K)
  rcases hSplit : takePhaseAux K [] seq with ⟨p1, tl1⟩
  rw [hSplit] at hSpec
  dsimp only at hSpec
  rcases hSpec with ⟨hApp, S1, hS1Nd, hS1Len, _, hP1S, hS1Sub, hTl1Spec⟩
  have hP1Misses : (runLruCache K cLru0 p1).1 ≤ K := by
    have hB := lru_misses_in_phase_bound K hK S1 hS1Nd hS1Len p1 cLru0 [] hLruNd hLruCap hP1S
      (fun _ h => by cases h)
    have hFLe : (S1.filter (fun x => !([].contains x))).length ≤ S1.length := List.length_filter_le _ _
    omega
  cases tl1 with
  | nil =>
    rw [List.append_nil] at hApp
    subst hApp
    unfold lruMisses
    omega
  | cons r1 rest1 =>
    have hFull := hTl1Spec r1 rest1 rfl
    have hSeqEq : seq = (p1 ++ [r1]) ++ rest1 := by
      rw [← hApp]
      simp [List.append_assoc]
    rw [hSeqEq] at hOptTr
    obtain ⟨cOpt1, m1, mRest, hOpt1Cap, hOpt1, hOptRest, hMSum, hOptLast⟩ :=
      validPagingTrace_split K (p1 ++ [r1]) rest1 cOpt0 mOpt hOptTr
    have hr1InOpt1 : r1 ∈ cOpt1 := hOptLast r1 (by simp)
    have hm1Ge : 1 ≤ m1 := by
      apply validPagingTrace_forces_miss K cOpt0 (p1 ++ [r1]) (r1 :: S1) m1
        hOpt1 hOptCap (List.nodup_cons.mpr ⟨hFull.2, hS1Nd⟩) (by simp; omega)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxS1
      · exact Or.inr (by simp)
      · rcases hS1Sub x hxS1 with hNil | hInP1
        · cases hNil
        · exact Or.inr (List.mem_append_left [r1] hInP1)
    have hLru1Inv := runLruCache_invariants K hK (p1 ++ [r1]) cLru0 hLruNd hLruCap
    have hLru1Head : (runLruCache K cLru0 (p1 ++ [r1])).2.head? = some r1 :=
      hLru1Inv.2.2.1 r1 (by simp)
    have hLru1Miss : (runLruCache K cLru0 (p1 ++ [r1])).1 ≤ K + 1 := by
      have hAppLru := (runLruCache_append K p1 [r1] cLru0).1
      have hSingle := runLruCache_single_le_one K (runLruCache K cLru0 p1).2 r1
      omega
    have hRestBound := lru_sleator_tarjan_aligned K hK rest1.length rest1
      (runLruCache K cLru0 (p1 ++ [r1])).2 cOpt1 r1 mRest
      (Nat.le_refl _) hLru1Inv.1 hLru1Inv.2.1 hLru1Head hOpt1Cap hr1InOpt1 hOptRest
    unfold lruMisses at hRestBound ⊢
    rw [hSeqEq, (runLruCache_append K (p1 ++ [r1]) rest1 cLru0).1]
    have hMul : K * mOpt = K * m1 + K * mRest := by
      rw [hMSum, Nat.mul_add]
    have hKLe : K ≤ K * m1 := by
      have h1 : K * 1 ≤ K * m1 := Nat.mul_le_mul_left K hm1Ge
      omega
    omega

/-- Sleator-Tarjan Strict Zero-Slack `K`-Competitive Upper Bound from Empty Cache:
    `lruMisses K [] seq ≤ K * mOpt`. -/
private theorem lru_k_competitive_from_empty (K : Nat) (hK : 1 ≤ K)
    (seq : List Nat) (mOpt : Nat)
    (hOptTr : ValidPagingTrace K [] seq mOpt) :
    lruMisses K [] seq ≤ K * mOpt := by
  have hSpec := takePhaseAux_spec K seq [] List.nodup_nil (Nat.zero_le K)
  rcases hSplit : takePhaseAux K [] seq with ⟨p1, tl1⟩
  rw [hSplit] at hSpec
  dsimp only at hSpec
  rcases hSpec with ⟨hApp, S1, hS1Nd, hS1Len, _, hP1S, hS1Sub, hTl1Spec⟩
  have hS1InP1 : ∀ x, x ∈ S1 → x ∈ p1 := by
    intro x hx
    rcases hS1Sub x hx with hNil | hIn
    · cases hNil
    · exact hIn
  cases tl1 with
  | nil =>
    rw [List.append_nil] at hApp
    subst hApp
    have hLruLe : (runLruCache K [] p1).1 ≤ S1.length := by
      have hB := lru_misses_in_phase_bound K hK S1 hS1Nd hS1Len p1 [] [] List.nodup_nil (Nat.zero_le K) hP1S
        (fun _ h => by cases h)
      have hF : S1.filter (fun x => !([].contains x)) = S1 := by
        apply List.filter_eq_self.mpr
        intro _ _
        rfl
      rw [hF] at hB
      exact hB
    have hOptGe : S1.length ≤ mOpt := by
      have hD := validPagingTrace_from_empty_ge_distinct K p1 [] mOpt hOptTr S1 hS1Nd hS1InP1
      have hF : S1.filter (fun x => !([].contains x)) = S1 := by
        apply List.filter_eq_self.mpr
        intro _ _
        rfl
      rw [hF] at hD
      exact hD
    have hMul : mOpt ≤ K * mOpt := by
      have h1 : 1 * mOpt ≤ K * mOpt := Nat.mul_le_mul_right mOpt hK
      omega
    unfold lruMisses
    omega
  | cons r1 rest1 =>
    have hFull := hTl1Spec r1 rest1 rfl
    have hSeqEq : seq = (p1 ++ [r1]) ++ rest1 := by
      rw [← hApp]
      simp [List.append_assoc]
    rw [hSeqEq] at hOptTr
    obtain ⟨cOpt1, m1, mRest, hOpt1Cap, hOpt1, hOptRest, hMSum, hOptLast⟩ :=
      validPagingTrace_split K (p1 ++ [r1]) rest1 [] mOpt hOptTr
    have hr1InOpt1 : r1 ∈ cOpt1 := hOptLast r1 (by simp)
    have hm1Ge : K + 1 ≤ m1 := by
      have hD := validPagingTrace_from_empty_ge_distinct K (p1 ++ [r1]) [] m1 hOpt1 (r1 :: S1)
        (List.nodup_cons.mpr ⟨hFull.2, hS1Nd⟩)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxS1
          · simp
          · exact List.mem_append_left [r1] (hS1InP1 x hxS1))
      have hF : (r1 :: S1).filter (fun x => !([].contains x)) = r1 :: S1 := by
        apply List.filter_eq_self.mpr
        intro _ _
        rfl
      rw [hF] at hD
      simp only [List.length_cons, hFull.1] at hD
      exact hD
    have hLru1Inv := runLruCache_invariants K hK (p1 ++ [r1]) [] List.nodup_nil (Nat.zero_le K)
    have hLru1Head : (runLruCache K [] (p1 ++ [r1])).2.head? = some r1 :=
      hLru1Inv.2.2.1 r1 (by simp)
    have hLru1Miss : (runLruCache K [] (p1 ++ [r1])).1 ≤ K + 1 := by
      have hP1Miss : (runLruCache K [] p1).1 ≤ K := by
        have hB := lru_misses_in_phase_bound K hK S1 hS1Nd hS1Len p1 [] [] List.nodup_nil (Nat.zero_le K) hP1S
          (fun _ h => by cases h)
        have hFLe : (S1.filter (fun x => !([].contains x))).length ≤ S1.length := List.length_filter_le _ _
        omega
      have hAppLru := (runLruCache_append K p1 [r1] []).1
      have hSingle := runLruCache_single_le_one K (runLruCache K [] p1).2 r1
      omega
    have hRestBound := lru_sleator_tarjan_aligned K hK rest1.length rest1
      (runLruCache K [] (p1 ++ [r1])).2 cOpt1 r1 mRest
      (Nat.le_refl _) hLru1Inv.1 hLru1Inv.2.1 hLru1Head hOpt1Cap hr1InOpt1 hOptRest
    unfold lruMisses at hRestBound ⊢
    rw [hSeqEq, (runLruCache_append K (p1 ++ [r1]) rest1 []).1]
    have hMul : K * mOpt = K * m1 + K * mRest := by
      rw [hMSum, Nat.mul_add]
    have hTwoK : 2 * K ≤ K * m1 := by
      have h2Le : 2 ≤ m1 := by omega
      have hM : K * 2 ≤ K * m1 := Nat.mul_le_mul_left K h2Le
      omega
    omega

/-!
## 4. Single Public Headline Theorem (`Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`)
-/

/-- **Theorem 37 (`curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`)**:
    Unites constructive resolutions of Open Problems 2, 3, and 4:
    1. *Coupled Curriculum DAG Scheduling & Exact Set-Cover Reduction (Open Problem 2)*:
       - For EVERY coupled chain length `m ≥ 2`: topological scheduling pays exact linear cost `m`,
         myopic reverse scheduling pays exponential cost `2 ^ (m + 1) - 3 > 2 ^ m > m`.
       - For EVERY universe size `u`, EVERY `SetCoverInstance u`, EVERY subset choice `chosen`,
         and EVERY budget `k`:
         - `CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k ↔ IsValidSetCover inst chosen k`,
         - `(∃ chosen, CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k) ↔ (∃ chosen, IsValidSetCover inst chosen k)`,
         - for any valid index selection `chosen`,
           `selectionTotalCost (setCoverToCurriculum inst) chosen (k + 2) ≤ k + u ↔ IsValidSetCover inst chosen k`,
         - plus concrete 4-element witness separating feasible `k = 2` (`cost = 6`) from infeasible `k = 1`.
    2. *Unguided Non-Stagnation Enumeration & Sharp Universal Percolation Threshold (Open Problem 3)*:
       - For EVERY `d ≥ 2`, EVERY `k ≥ 1`, and EVERY `actionBits ≥ 2`:
         - `(enumerateStageCandidateExprs (coupledCurriculumLib d k).length).length = k * k` (`O(k ^ 2)`),
         - `unguidedFindStageSolver d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) = some (coupledStageExpr k)`
           with `paramSkillBits actionBits (coupledStageExpr k) = stageDlBudget k` and verified
           goal-reaching execution (`tr.length = 2 ^ k * d`, `isValidPlan = true`),
         - `unguidedCurriculumLib d actionBits k = coupledCurriculumLib d k`,
         - *Sharp Universal Percolation Threshold*: for EVERY `maxBits < stageDlBudget k`,
           `unguidedFindStageSolver d k actionBits maxBits (coupledCurriculumLib d k) = none`, AND
           for EVERY `ParamSkillExpr` `e` with `paramSkillBits actionBits e < stageDlBudget k`,
           EVERY future stage `m ≥ k + 1`, and EVERY execution depth `depth`, `e` cannot reach
           the goal of `coupledStageWorld d m` (`desired sEnd = false`, `tr.length < 2 ^ k * d`).
    3. *Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4)*:
       - *Tight `K`-Competitive Deterministic Lower Bound*: for EVERY capacity `K ≥ 1`, EVERY
         stateful deterministic online policy `pol : OnlinePagingPolicy K`, and EVERY phase count
         `P ≥ 1`, the resurfacing sequence `seq := adversarialSeq pol (P * K) (List.range K)` over
         `{0, ..., K}` forces `pol` to miss on every step (`onlineMisses = P * K`), while there
         exists a valid clairvoyant offline trace `ValidPagingTrace K (List.range K) seq optMisses`
         with `optMisses ≤ P` and `K * optMisses ≤ onlineMisses`.
       - *Explicit LRU Inhabitant Witness*: `lruOnlinePolicy K hK : OnlinePagingPolicy K` agrees
         identically with `lruMisses K c0 seq` on every initial cache `c0` and stream `seq`.
       - *Matching Sleator-Tarjan `K`-Competitive Upper Bound for Deterministic LRU*: for EVERY
         capacity `K ≥ 1`, EVERY non-stationary request stream `seq : List Nat`, EVERY valid
         initial LRU cache (`cLru0.Nodup ∧ cLru0.length ≤ K`), EVERY offline initial cache
         (`cOpt0.length ≤ K`), and EVERY offline trace `ValidPagingTrace K cOpt0 seq optMisses`:
         - `ValidPagingTrace K cLru0 seq (lruMisses K cLru0 seq)`,
         - `lruMisses K cLru0 seq ≤ K * optMisses + K`, and
         - from empty initial cache (`cOpt0 = []`), `lruMisses K [] seq ≤ K * optMisses`. -/
theorem curriculum_complexity_unguided_nonstagnation_and_dynamic_paging :
    ((∀ (m : Nat), 2 ≤ m →
        coupledDagCost (coupledChainDag m) (topoChainOrder m) = m ∧
        coupledDagCost (coupledChainDag m) (reverseChainOrder m) = 2 ^ (m + 1) - 3 ∧
        m < 2 ^ m ∧
        2 ^ m < coupledDagCost (coupledChainDag m) (reverseChainOrder m)) ∧
      (∀ (u : Nat) (inst : SetCoverInstance u) (chosen : List Nat) (k : Nat),
        (CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k ↔
          IsValidSetCover inst chosen k) ∧
        ((∀ i, i ∈ chosen → i < inst.sets.length) →
          (selectionTotalCost (setCoverToCurriculum inst) chosen (k + 2) ≤ k + u ↔
            IsValidSetCover inst chosen k))) ∧
      (∀ (u : Nat) (inst : SetCoverInstance u) (k : Nat),
        (∃ chosen : List Nat, CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k) ↔
        (∃ chosen : List Nat, IsValidSetCover inst chosen k)) ∧
      (CurriculumUnlocksAll (setCoverToCurriculum witnessSetCover4) [1, 2] 2 ∧
       selectionTotalCost (setCoverToCurriculum witnessSetCover4) [1, 2] 4 = 6 ∧
       ∀ chosen : List Nat, ¬ CurriculumUnlocksAll (setCoverToCurriculum witnessSetCover4) chosen 1)) ∧
    (∀ (d k actionBits : Nat), 2 ≤ d → 1 ≤ k → 2 ≤ actionBits →
      (enumerateStageCandidateExprs (coupledCurriculumLib d k).length).length = k * k ∧
      unguidedFindStageSolver d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) =
        some (coupledStageExpr k) ∧
      paramSkillBits actionBits (coupledStageExpr k) = stageDlBudget k ∧
      unguidedCurriculumLib d actionBits k = coupledCurriculumLib d k ∧
      (∃ tr : List Nat,
        execParamSkill (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k
          (coupledStageExpr k) (coupledStageWorld d (k + 1)).current =
          some (⟨2 ^ k * d, Nat.lt_succ_self (2 ^ k * d)⟩, tr) ∧
        tr.length = 2 ^ k * d ∧
        isValidPlan (coupledStageWorld d (k + 1)) tr = true) ∧
      (∀ (maxBits : Nat), maxBits < stageDlBudget k →
        unguidedFindStageSolver d k actionBits maxBits (coupledCurriculumLib d k) = none) ∧
      (∀ (m depth : Nat) (e : ParamSkillExpr) (sEnd : Fin (coupledHorizon d m + 1)) (tr : List Nat),
        k + 1 ≤ m →
        paramSkillBits actionBits e < stageDlBudget k →
        execParamSkill (coupledStageWorld d m).graph (coupledCurriculumLib d k) [] depth e
          (coupledStageWorld d m).current = some (sEnd, tr) →
        (coupledStageWorld d m).desired sEnd = false ∧ tr.length < 2 ^ k * d)) ∧
    ((∀ (K P : Nat) (pol : OnlinePagingPolicy K), 1 ≤ K → 1 ≤ P →
        let seq := adversarialSeq pol (P * K) (List.range K)
        seq.length = P * K ∧
        (∀ x, x ∈ seq → x < K + 1) ∧
        (runOnlinePolicy pol (List.range K) seq).1 = P * K ∧
        ∃ optMisses : Nat,
          ValidPagingTrace K (List.range K) seq optMisses ∧
          optMisses ≤ P ∧
          K * optMisses ≤ (runOnlinePolicy pol (List.range K) seq).1) ∧
      (∀ (K : Nat) (hK : 1 ≤ K) (c0 seq : List Nat),
        (runOnlinePolicy (lruOnlinePolicy K hK) c0 seq).1 = lruMisses K c0 seq) ∧
      (∀ (K : Nat) (cLru0 cOpt0 seq : List Nat) (optMisses : Nat),
        1 ≤ K →
        cLru0.Nodup →
        cLru0.length ≤ K →
        cOpt0.length ≤ K →
        ValidPagingTrace K cOpt0 seq optMisses →
        ValidPagingTrace K cLru0 seq (lruMisses K cLru0 seq) ∧
        lruMisses K cLru0 seq ≤ K * optMisses + K) ∧
      (∀ (K : Nat) (seq : List Nat) (optMisses : Nat),
        1 ≤ K →
        ValidPagingTrace K [] seq optMisses →
        lruMisses K [] seq ≤ K * optMisses)) := by
  refine ⟨⟨?_, ?_, ?_, witnessSetCover4_properties⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro m hm
    have hTopo := coupledChainDag_topo_cost m
    have hRev := coupledChainDag_reverse_cost m hm
    exact ⟨hTopo, hRev.1, hRev.2.2, hRev.2.1⟩
  · intro u inst chosen k
    refine ⟨setCoverToCurriculum_equiv inst chosen k, ?_⟩
    intro hValid
    have hTot := selectionTotalCost_iff_unlocksAll (setCoverToCurriculum inst) chosen k hValid
    exact hTot.trans (setCoverToCurriculum_equiv inst chosen k)
  · intro u inst k
    constructor
    · rintro ⟨chosen, hUnl⟩
      exact ⟨chosen, (setCoverToCurriculum_equiv inst chosen k).mp hUnl⟩
    · rintro ⟨chosen, hCov⟩
      exact ⟨chosen, (setCoverToCurriculum_equiv inst chosen k).mpr hCov⟩
  · intro d k actionBits hd hk hAct
    have hBase := unified_closed_loop_intelligence_sound_and_scaling.2.1 d k actionBits hd hk hAct
    rcases hBase.2.2.2.2.1 with ⟨tr, hExec, hLen, _, hValid⟩
    refine ⟨?_, unguidedFindStageSolver_exact d k actionBits hd hk hAct,
      hBase.2.1, unguidedCurriculumLib_eq_coupledCurriculumLib d actionBits hd hAct k,
      ⟨tr, hExec, hLen, hValid⟩, ?_, ?_⟩
    · rw [coupledCurriculumLib_length_local, enumerateStageCandidateExprs_length]
    · intro maxBits hSub
      exact unguidedFindStageSolver_sub_budget_none d k actionBits maxBits hd hk hAct hSub
    · intro m depth e sEnd tr hm hSub hExecE
      exact sharp_percolation_threshold_blocks_all_exprs d k m actionBits depth hd hk hm hAct e hSub sEnd tr hExecE
  · intro K P pol hK _
    have hInitCap : (List.range K).length ≤ K := by
      rw [List.length_range]
      exact Nat.le_refl K
    have hAdv := adversarialSeq_properties pol (P * K) (List.range K) hInitCap
    have hRangeRange : ∀ x, x ∈ List.range K → x < K + 1 := by
      intro x hx
      have hxLt := List.mem_range.mp hx
      omega
    obtain ⟨optMisses, hOptTr, hOptBound⟩ :=
      belady_offline_upper_bound K hK (P * K) (adversarialSeq pol (P * K) (List.range K))
        (List.range K) (by rw [hAdv.1]; exact Nat.le_refl _) (nodup_range_local K) (List.length_range) hRangeRange hAdv.2.1
    rw [hAdv.1] at hOptBound
    have hOptLeP : optMisses ≤ P := by
      by_cases hGt : P < optMisses
      · have hGe : P + 1 ≤ optMisses := hGt
        have hMulGe : K * (P + 1) ≤ K * optMisses := Nat.mul_le_mul_left K hGe
        have hSucc : K * (P + 1) = K * P + K := Nat.mul_succ K P
        have hComm : P * K = K * P := Nat.mul_comm P K
        omega
      · omega
    have hKOptLe : K * optMisses ≤ (runOnlinePolicy pol (List.range K) (adversarialSeq pol (P * K) (List.range K))).1 := by
      rw [hAdv.2.2]
      have hMul := Nat.mul_le_mul_left K hOptLeP
      have hComm : K * P = P * K := Nat.mul_comm K P
      omega
    exact ⟨hAdv.1, hAdv.2.1, hAdv.2.2, ⟨optMisses, hOptTr, hOptLeP, hKOptLe⟩⟩
  · intro K hK c0 seq
    exact runOnlinePolicy_lru_eq_lruMisses K hK seq c0
  · intro K cLru0 cOpt0 seq optMisses hK hNd hLruCap hOptCap hOptTr
    have hInv := runLruCache_invariants K hK seq cLru0 hNd hLruCap
    exact ⟨hInv.2.2.2, lru_k_competitive_arbitrary K hK cLru0 cOpt0 seq optMisses hNd hLruCap hOptCap hOptTr⟩
  · intro K seq optMisses hK hOptTr
    exact lru_k_competitive_from_empty K hK seq optMisses hOptTr

end Link
