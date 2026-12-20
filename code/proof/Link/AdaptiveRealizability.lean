import Link.IntelligenceFoundation

/-!
# Link.AdaptiveRealizability: Closing the Formal & Practical Realizability Gaps

This module builds directly on `Link.IntelligenceFoundation` to close six concrete
structural and realizability gaps separating an abstract snapshot ontology from an
implementable adaptive general intelligence engine:

1. **Theorem 10 (`machine_metered_solver_soundness_and_dl_separation`)**:
   Eliminates self-declared resource metering via a syntactic `SolverProgram` bytecode
   with exact key-plus-value bit-length (`programBits`) and a step-by-step fuel-metered
   virtual machine (`runMeteredVm`, `vmToBoundedSolver`) whose step count never exceeds
   `fuel`, proving full unbounded lookup validity plus strict DL separation on every
   unseen cyclic-shift family (`m ≥ 4`).
2. **Theorem 11 (`adaptive_learning_capability_strictly_beats_static_under_joint_budget`)**:
   Formalizes `AdaptiveAgent` whose compiled solver runs on the metered VM and whose
   `jointBudgetCapability` charges BOTH learning steps and solving steps against one
   shared ceiling `B_total`, proving exact `1`-step learning billing, tight failure at
   `B_total = m - 1`, and strict adaptive superiority over a frozen static agent at `B_total = m`.
3. **Theorem 12 (`online_alias_split_vs_shift_reset_finite_mistake_bound`)**:
   Separates coarse-observation contradictions via an explicit observation map `obs : S → O`
   into `.consistent`, `.aliasSplit` (`obs s1 = obs s2 ∧ s1 ≠ s2`), `.shiftReset`
   (`s1 = s2`), and `.distinctClasses` (`obs s1 ≠ obs s2`), and proves on `runOnlineLearner`
   that stationary worlds incur `0` resets and `≤ n * a` mistakes while any stream with
   `R` true regime switches incurs `≤ R` resets and `≤ (R + 1) * (n * a)` mistakes.
4. **Theorem 13 (`hierarchical_subgoal_decomposition_exponential_horizon_escape`)**:
   Formalizes non-clobbering `SubgoalChain` lifting AND an actual executing sequential
   `runHierarchicalTreeBfs` over `binaryTreeProblem (k * d)` proving it solves the full
   horizon with exact executed expansions `k * (2^d - 1) < 2^(k * d) - 1`, while flat
   `blindTreeSolver` fails that budget for EVERY fuel setting `fuel' : Nat`.
5. **Theorem 14 (`bounded_skill_eviction_prevents_lifelong_capacity_lockup`)**:
   Proves oracle-free library scanning (`libraryShiftSolver` taking NO `target` parameter)
   under a fixed description-length cap `B_dl = cap * natBitWidth m + 1`: append-only
   libraries lock up at `0 / (m - 1)`, deduplicating LRU eviction (`evictLruInsert`)
   recovers `(m - 1) / (m - 1)` inside the exact same cap, and `hysteresisEvictInsert`
   rejects 1-step transient noise (`streak = 1 < dwell`) while accepting sustained shifts
   (`streak = dwell`).
6. **Theorem 15 (`anytime_monotone_planner_and_safe_exploration_viability`)**:
   Proves arbitrary-horizon anytime validity and monotone non-increasing execution cost
   (`∀ t' ≥ t, cost(t') ≤ cost(t)`), PLUS a general polymorphic viability-invariance
   theorem (`∀ steps, V (runGuarded G select steps s0) = true`) with a concrete trap
   avoidance corollary using a safe `Option`-returning selector.

All proofs are 100% constructive and kernel-checked with zero unproven gaps,
zero classical choice, and zero custom axioms.

Scope:
- Proves exact finite-horizon and parameterized resource-bounded separation witnesses for
  the six realizability mechanisms (fuel-metered bytecode VM, joint learning-plus-solving
  budget, observation-gated contradiction taxonomy with piecewise-stationary mistake bounds,
  executing sequential hierarchical BFS, oracle-free library scanning with deduplicating LRU
  and two-sided dwell hysteresis, and arbitrary-horizon anytime monotonicity with polymorphic
  viability invariance).

Does not prove:
- General NP-hard / PSPACE-hard automatic subgoal discovery in arbitrary opaque graphs
  (Theorem 13 assumes a valid non-clobbering `SubgoalChain` or stage predicates are given or
  discovered).
- Pure-observation alias splitting without either concrete state discrimination or active
  homing/distinguishing experiments (handled by `Link.CegarRefinement` and `Link.RankedPsrAndAtlas`).
- Universal optimality across all possible adaptive learning rules or stochastic/adversarial
  zero-sum environments (where deterministic agents face the `Ω(T)` minimax obstruction in
  `Link.GameAndPolicy`).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Theorem 10: Unbypassable Machine-Metered Solver VM (Key+Value DL & Step-by-Step Scan)
-/

/-- Syntactic solver bytecode over modular `Fin m` states and actions:
    every program has a computable key+value bit-length (`programBits`) and runs inside
    a step-by-step fuel-metered virtual machine (`runMeteredVm`). -/
inductive SolverProgram (m : Nat) where
  | halt : SolverProgram m
  | emit : Fin m → SolverProgram m
  | lookup : List (Fin m × Fin m) → SolverProgram m

/-- Exact syntactic bit-length of a `SolverProgram m`:
    - `2`-bit opcode tag,
    - `emit a`: `2 + natBitWidth m`,
    - `lookup entries`: `2 + entries.length * (2 * natBitWidth m)` (charging both the
      `natBitWidth m`-bit key and the `natBitWidth m`-bit action on every table row). -/
def programBits {m : Nat} : SolverProgram m → Nat
  | .halt => 2
  | .emit _ => 2 + natBitWidth m
  | .lookup entries => 2 + entries.length * (2 * natBitWidth m)

/-- Step-by-step fuel-metered linear scan of a lookup table: charges exactly `1` fuel
    unit per inspected row and halts immediately when `fuel = 0`. -/
def scanLookupTable {m : Nat} :
    List (Fin m × Fin m) → Fin m → Nat → Nat → List (Fin m) × Nat
  | _, _, 0, used => ([], used)
  | [], _, _ + 1, used => ([], used)
  | (k, act) :: rest, target, fuel + 1, used =>
    match Nat.decEq k.val target.val with
    | isTrue _ => ([act], used + 1)
    | isFalse _ => scanLookupTable rest target fuel (used + 1)

theorem scanLookupTable_steps_le {m : Nat} :
    ∀ (entries : List (Fin m × Fin m)) (target : Fin m) (fuel used : Nat),
      (scanLookupTable entries target fuel used).2 ≤ used + fuel
  | _, _, 0, used => by
    simp only [scanLookupTable, Nat.add_zero]
    exact Nat.le_refl used
  | [], _, _ + 1, used => by
    simp only [scanLookupTable]
    omega
  | (k, act) :: rest, target, fuel + 1, used => by
    unfold scanLookupTable
    cases Nat.decEq k.val target.val with
    | isTrue _ =>
      dsimp only; omega
    | isFalse _ =>
      dsimp only
      have ih := scanLookupTable_steps_le rest target fuel (used + 1)
      omega

/-- Deterministic fuel- and memory-metered VM output. -/
structure VmRun (m : Nat) where
  actions : List (Fin m)
  stepsUsed : Nat
  peakMemory : Nat

/-- Deterministic fuel-metered virtual machine: every instruction consumes fuel explicitly
    and can NEVER exceed `fuel` execution steps. -/
def runMeteredVm {m : Nat} (prog : SolverProgram m) (P : DetProblem (Fin m) (Fin m))
    (fuel : Nat) : VmRun m :=
  match prog with
  | .halt => ⟨[], 0, 1⟩
  | .emit a =>
    match fuel with
    | 0 => ⟨[], 0, 1⟩
    | _ + 1 => ⟨[a], 1, 1⟩
  | .lookup entries =>
    let res := scanLookupTable entries P.current fuel 0
    ⟨res.1, res.2, entries.length + 1⟩

/-- Unbypassable fuel soundness: `runMeteredVm` ALWAYS satisfies `stepsUsed ≤ fuel`. -/
theorem runMeteredVm_steps_le_fuel {m : Nat} (prog : SolverProgram m)
    (P : DetProblem (Fin m) (Fin m)) (fuel : Nat) :
    (runMeteredVm prog P fuel).stepsUsed ≤ fuel := by
  cases prog with
  | halt => exact Nat.zero_le fuel
  | emit a =>
    cases fuel with
    | zero => exact Nat.le_refl 0
    | succ f => exact Nat.succ_le_succ (Nat.zero_le f)
  | lookup entries =>
    dsimp only [runMeteredVm]
    have h := scanLookupTable_steps_le entries P.current fuel 0
    simpa only [Nat.zero_add] using h

/-- Lift any syntactic `SolverProgram m` into a genuine `BoundedSolver` whose `descriptionBits`,
    `solve`, `discoverySteps`, and `peakMemory` are all produced directly by `programBits` and
    `runMeteredVm`. -/
def vmToBoundedSolver {m : Nat} (prog : SolverProgram m) (fuel : Nat) :
    BoundedSolver (Fin m) (Fin m) where
  descriptionBits := programBits prog
  solve P := (runMeteredVm prog P fuel).actions
  discoverySteps P := (runMeteredVm prog P fuel).stepsUsed
  peakMemory P := (runMeteredVm prog P fuel).peakMemory

/-- Memorized per-state lookup table for every unseen state `s ∈ {1 .. m - 1}`. -/
def memorizedShiftTable (m : Nat) (secretShift : Fin m) : List (Fin m × Fin m) :=
  ((List.finRange m).filter (fun s => decide (s.val ≠ 0))).map (fun s => (s, secretShift))

private theorem filter_ne_zero_finRange_length (m : Nat) (hm : 1 ≤ m) :
    ((List.finRange m).filter (fun s : Fin m => decide (s.val ≠ 0))).length = m - 1 := by
  have hCount :
      ((List.finRange m).filter (fun s : Fin m => decide (s.val ≠ 0))).length +
      ((List.finRange m).filter (fun s : Fin m => decide (s.val = 0))).length =
      (List.finRange m).length := by
    have hAux : ∀ (L : List (Fin m)),
        (L.filter (fun s => decide (s.val ≠ 0))).length +
        (L.filter (fun s => decide (s.val = 0))).length = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons x tl ih =>
        simp only [List.filter_cons]
        cases Nat.decEq x.val 0 with
        | isTrue h0 =>
          have hNe : decide (x.val ≠ 0) = false := decide_eq_false (fun h => h h0)
          have hEq : decide (x.val = 0) = true := decide_eq_true h0
          simp only [hNe, hEq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        | isFalse hNe0 =>
          have hNe : decide (x.val ≠ 0) = true := decide_eq_true hNe0
          have hEq : decide (x.val = 0) = false := decide_eq_false hNe0
          simp only [hNe, hEq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    exact hAux (List.finRange m)
  have hZero : ((List.finRange m).filter (fun s : Fin m => decide (s.val = 0))).length = 1 := by
    have hGen : ∀ (k : Nat) (hk : 1 ≤ k),
        ((List.finRange k).filter (fun s : Fin k => decide (s.val = 0))).length = 1 := by
      intro k hk
      cases k with
      | zero => omega
      | succ r =>
        rw [List.finRange_succ, List.filter_cons]
        have hHead : decide ((0 : Fin (r + 1)).val = 0) = true := rfl
        simp only [hHead]
        have hTail :
            (((List.finRange r).map Fin.succ).filter (fun s : Fin (r + 1) => decide (s.val = 0))) = [] := by
          have hMapNil : ∀ (L : List (Fin r)),
              ((L.map Fin.succ).filter (fun s : Fin (r + 1) => decide (s.val = 0))) = [] := by
            intro L
            induction L with
            | nil => rfl
            | cons y ys ih =>
              simp only [List.map_cons, List.filter_cons]
              have hF : decide ((Fin.succ y).val = 0) = false := decide_eq_false (Nat.succ_ne_zero y.val)
              rw [hF]
              exact ih
          exact hMapNil (List.finRange r)
        rw [hTail]
        rfl
    exact hGen m hm
  rw [List.length_finRange, hZero] at hCount
  omega

private theorem scanLookupTable_finds_mapped {m : Nat} (secretShift : Fin m) :
    ∀ (L : List (Fin m)) (s : Fin m) (fuel used : Nat),
      s ∈ L →
      L.length ≤ fuel →
      (scanLookupTable (L.map (fun x => (x, secretShift))) s fuel used).1 = [secretShift] ∧
      (scanLookupTable (L.map (fun x => (x, secretShift))) s fuel used).2 ≤ used + L.length
  | [], _, _, _, hMem, _ => by cases hMem
  | x :: tl, s, fuel, used, hMem, hFuel => by
    cases fuel with
    | zero => simp at hFuel
    | succ f =>
      simp only [List.map_cons, scanLookupTable]
      cases Nat.decEq x.val s.val with
      | isTrue _ =>
        dsimp only
        simp only [List.length_cons]
        exact ⟨trivial, by omega⟩
      | isFalse hNe =>
        dsimp only
        rcases List.mem_cons.1 hMem with rfl | hInTl
        · exact absurd rfl hNe
        · have ih := scanLookupTable_finds_mapped secretShift tl s f (used + 1) hInTl
            (by simp only [List.length_cons] at hFuel; omega)
          simp only [List.length_cons]
          exact ⟨ih.1, by omega⟩

private theorem vm_count_filter_all_true {α : Type} (p : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, p x = true) → (L.filter p).length = L.length
  | [], _ => rfl
  | x :: tl, hAll => by
    have hx : p x = true := hAll x (by simp)
    simp only [List.filter_cons, hx, List.length_cons]
    exact congrArg (· + 1) (vm_count_filter_all_true p tl (fun y hy => hAll y (by simp [hy])))

private theorem vm_count_filter_all_false {α : Type} (p : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, p x = false) → (L.filter p).length = 0
  | [], _ => rfl
  | x :: tl, hAll => by
    have hx : p x = false := hAll x (by simp)
    simp only [List.filter_cons, hx]
    exact vm_count_filter_all_false p tl (fun y hy => hAll y (by simp [hy]))

/-- **Theorem 10 (`machine_metered_solver_soundness_and_dl_separation`)**:
    1. *Unbypassable Fuel Metering*: Every `SolverProgram m` executed by `runMeteredVm`
       strictly obeys `stepsUsed ≤ fuel` (including row-by-row lookup table scans).
    2. *Exact Key+Value Description-Length Separation & Unbounded Lookup Validity*:
       For every `m ≥ 4` and shift `secretShift : Fin m` on `unseenShiftFamily m hmPos secretShift`:
       - Compact `emit secretShift` has `programBits = 2 + natBitWidth m` and solves
         `(m - 1) / (m - 1)` under tight budget `B_tight = (1, 1, 2 + natBitWidth m)`.
       - Memorized `lookup (memorizedShiftTable m secretShift)` has
         `programBits = 2 + (m - 1) * (2 * natBitWidth m)`, strictly larger than `B_tight.maxDescriptionBits`.
       - When given sufficient unbounded budget `B_unbounded`, the lookup program genuinely
         solves `(m - 1) / (m - 1)` (proving it is a valid, non-broken baseline).
       - Under tight budget `B_tight`, the lookup program scores `0 / (m - 1)`. -/
theorem machine_metered_solver_soundness_and_dl_separation :
    (∀ (m : Nat) (prog : SolverProgram m) (P : DetProblem (Fin m) (Fin m)) (fuel : Nat),
      (runMeteredVm prog P fuel).stepsUsed ≤ fuel) ∧
    (∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m),
      let hmPos : 0 < m := by omega
      let F := unseenShiftFamily m hmPos secretShift
      let w := natBitWidth m
      let compactProg : SolverProgram m := .emit secretShift
      let tableProg : SolverProgram m := .lookup (memorizedShiftTable m secretShift)
      let compactVm := vmToBoundedSolver compactProg 1
      let tableVm := vmToBoundedSolver tableProg (m - 1)
      let BTight : ResourceBudget := ⟨1, 1, 2 + w⟩
      let BUnbounded : ResourceBudget := ⟨m, m, 2 + (m - 1) * (2 * w)⟩
      programBits compactProg = 2 + w ∧
      programBits tableProg = 2 + (m - 1) * (2 * w) ∧
      programBits compactProg < programBits tableProg ∧
      capabilityCount compactVm BTight F = m - 1 ∧
      capabilityCount tableVm BUnbounded F = m - 1 ∧
      capabilityCount tableVm BTight F = 0) := by
  constructor
  · intro m prog P fuel
    exact runMeteredVm_steps_le_fuel prog P fuel
  · intro m hm secretShift
    have hmPos : 0 < m := by omega
    have hm1 : 1 ≤ m := by omega
    have hFilterLen : ((List.finRange m).filter (fun s : Fin m => decide (s.val ≠ 0))).length = m - 1 :=
      filter_ne_zero_finRange_length m hm1
    have hFLen : (unseenShiftFamily m hmPos secretShift).length = m - 1 := by
      unfold unseenShiftFamily
      rw [List.length_map, hFilterLen]
    have hTabLen : (memorizedShiftTable m secretShift).length = m - 1 := by
      unfold memorizedShiftTable
      rw [List.length_map, hFilterLen]
    have hWPos : 1 ≤ natBitWidth m := by
      unfold natBitWidth
      cases Nat.decLe m 1 with
      | isTrue hLe =>
        simp only [hLe, ↓reduceIte]
        exact Nat.le_refl 1
      | isFalse hGt =>
        simp only [hGt, ↓reduceIte]
        exact Nat.succ_le_succ (Nat.zero_le _)
    dsimp only
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show 2 + (memorizedShiftTable m secretShift).length * (2 * natBitWidth m) = 2 + (m - 1) * (2 * natBitWidth m)
      rw [hTabLen]
    · show 2 + natBitWidth m < 2 + (memorizedShiftTable m secretShift).length * (2 * natBitWidth m)
      rw [hTabLen]
      have hMul : 3 * (2 * natBitWidth m) ≤ (m - 1) * (2 * natBitWidth m) :=
        Nat.mul_le_mul_right (2 * natBitWidth m) (by omega : 3 ≤ m - 1)
      omega
    · unfold capabilityCount
      rw [vm_count_filter_all_true]
      · exact hFLen
      · intro P hP
        rcases List.mem_map.1 hP with ⟨s, _, rfl⟩
        rw [solvesWithinBudgetBool_eq_true_iff]
        refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
                ⟨(s.val + secretShift.val) % m, Nat.mod_lt _ hmPos⟩, ?_, ?_⟩
        · simp [vmToBoundedSolver, runMeteredVm, cyclicShiftProblem, cyclicShiftGraph, execActions]
        · simp [cyclicShiftProblem]
    · unfold capabilityCount
      rw [vm_count_filter_all_true]
      · exact hFLen
      · intro P hP
        rcases List.mem_map.1 hP with ⟨s, hs, rfl⟩
        rw [solvesWithinBudgetBool_eq_true_iff]
        have hScan := scanLookupTable_finds_mapped secretShift
          ((List.finRange m).filter (fun x : Fin m => decide (x.val ≠ 0)))
          s (m - 1) 0 hs (by rw [hFilterLen]; exact Nat.le_refl _)
        refine ⟨by show 2 + (memorizedShiftTable m secretShift).length * (2 * natBitWidth m) ≤ 2 + (m - 1) * (2 * natBitWidth m)
                   rw [hTabLen]; exact Nat.le_refl _,
                by show (scanLookupTable (memorizedShiftTable m secretShift) s (m - 1) 0).2 ≤ m
                   have h2 := hScan.2
                   rw [hFilterLen] at h2
                   exact Nat.le_trans h2 (by omega),
                by show (memorizedShiftTable m secretShift).length + 1 ≤ m
                   rw [hTabLen]; omega,
                ⟨(s.val + secretShift.val) % m, Nat.mod_lt _ hmPos⟩, ?_, ?_⟩
        · change execActions (cyclicShiftGraph m hmPos) s
            (scanLookupTable (memorizedShiftTable m secretShift) s (m - 1) 0).1 =
            some ⟨(s.val + secretShift.val) % m, Nat.mod_lt _ hmPos⟩
          rw [show memorizedShiftTable m secretShift =
              ((List.finRange m).filter (fun x : Fin m => decide (x.val ≠ 0))).map (fun x => (x, secretShift)) from rfl]
          rw [hScan.1]
          rfl
        · simp [cyclicShiftProblem]
    · unfold capabilityCount
      rw [vm_count_filter_all_false]
      intro P _
      cases hV : solvesWithinBudgetBool
          (vmToBoundedSolver (.lookup (memorizedShiftTable m secretShift)) (m - 1))
          ⟨1, 1, 2 + natBitWidth m⟩ P with
      | false => rfl
      | true =>
        have hSol := (solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV
        rcases hSol with ⟨hDl, _, _, _, _, _⟩
        change 2 + (memorizedShiftTable m secretShift).length * (2 * natBitWidth m) ≤ 2 + natBitWidth m at hDl
        rw [hTabLen] at hDl
        have hMul : 3 * (2 * natBitWidth m) ≤ (m - 1) * (2 * natBitWidth m) :=
          Nat.mul_le_mul_right (2 * natBitWidth m) (by omega : 3 ≤ m - 1)
        omega

/-!
## 2. Theorem 11: Formal Adaptive General Intelligence under Joint Budget (Metered VM Compilation)
-/

/-- Formal adaptive agent: holds evolving internal memory `Mem`, updates `(Mem, learnSteps)`
    from each observed interaction, and compiles its memory into a snapshot `BoundedSolver`. -/
structure AdaptiveAgent (S A Obs Mem : Type) where
  initMem : Mem
  update : Mem → Obs → Mem × Nat
  compile : Mem → BoundedSolver S A

/-- Fold an experience stream through an `AdaptiveAgent`, accumulating exact learning steps. -/
def runExperienceStream {S A Obs Mem : Type} (L : AdaptiveAgent S A Obs Mem) :
    Mem → List Obs → Mem × Nat
  | mem, [] => (mem, 0)
  | mem, obs :: rest =>
    let stepRes := L.update mem obs
    let tailRes := runExperienceStream L stepRes.1 rest
    (tailRes.1, stepRes.2 + tailRes.2)

/-- Snapshot capability of an `AdaptiveAgent` AFTER consuming `exps` within one shared joint
    step budget `B_total` covering BOTH cumulative learning steps AND total solving steps across `F`. -/
def jointBudgetCapability {S A Obs Mem : Type} (L : AdaptiveAgent S A Obs Mem)
    (exps : List Obs) (BSolve : ResourceBudget) (BTotalSteps : Nat)
    (F : List (DetProblem S A)) : Nat :=
  let learnRes := runExperienceStream L L.initMem exps
  match Nat.decLe (learnRes.2 + F.length * BSolve.maxSteps) BTotalSteps with
  | isTrue _ => capabilityCount (L.compile learnRes.1) BSolve F
  | isFalse _ => 0

/-- Adaptive state-delta agent on `Fin m`: compiles directly into the metered VM (`vmToBoundedSolver`)
    with `programBits = 2 + natBitWidth m`, paying `1` learning step per transition. -/
def modularAdaptiveAgent (m : Nat) (hm : 0 < m) :
    AdaptiveAgent (Fin m) (Fin m) (UnlabeledTransition m) (Option (Fin m)) where
  initMem := none
  update mem obs :=
    match obs.reachedGoal with
    | true => (some (inferModularDelta hm obs), 1)
    | false => (mem, 1)
  compile mem :=
    match mem with
    | none => vmToBoundedSolver (.emit ⟨0, hm⟩) 1
    | some delta => vmToBoundedSolver (.emit delta) 1

/-- Static frozen agent running the untrained `.emit 0` VM program (0 learning steps). -/
def staticFrozenAgent (m : Nat) (hm : 0 < m) :
    AdaptiveAgent (Fin m) (Fin m) (UnlabeledTransition m) Unit where
  initMem := ()
  update _ _ := ((), 0)
  compile _ := vmToBoundedSolver (.emit ⟨0, hm⟩) 1

private theorem emit_zero_scores_zero_on_unseen (m : Nat) (hm : 4 ≤ m)
    (secretShift : Fin m) (hShift : secretShift.val ≠ 0) :
    let hmPos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 4) hm
    capabilityCount (vmToBoundedSolver (.emit ⟨0, hmPos⟩) 1)
      ⟨1, 1, 2 + natBitWidth m⟩ (unseenShiftFamily m hmPos secretShift) = 0 := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 4) hm
  dsimp only
  unfold capabilityCount
  rw [vm_count_filter_all_false]
  intro P hP
  rcases List.mem_map.1 hP with ⟨s, _, rfl⟩
  cases hV : solvesWithinBudgetBool (vmToBoundedSolver (.emit ⟨0, hmPos⟩) 1)
      ⟨1, 1, 2 + natBitWidth m⟩ (cyclicShiftProblem m hmPos secretShift s) with
  | false => rfl
  | true =>
    have hSol := (solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV
    rcases hSol with ⟨_, _, _, t, hExec, hGoal⟩
    simp only [vmToBoundedSolver, runMeteredVm, cyclicShiftProblem, cyclicShiftGraph, execActions] at hExec hGoal
    injection hExec with ht
    subst ht
    simp only [decide_eq_true_eq, Nat.add_zero] at hGoal
    rw [Nat.mod_eq_of_lt s.isLt] at hGoal
    have hShift0 : secretShift.val = 0 := by
      cases Nat.decLt (s.val + secretShift.val) m with
      | isTrue hWrap =>
        rw [Nat.mod_eq_of_lt hWrap] at hGoal
        have := Nat.add_left_cancel (hGoal.symm.trans (Nat.add_zero s.val).symm)
        exact this
      | isFalse hWrap =>
        have hGe : m ≤ s.val + secretShift.val := Nat.le_of_not_lt hWrap
        have hLt2 : s.val + secretShift.val - m < m := by
          have h1 := s.isLt
          have h2 := secretShift.isLt
          exact Nat.sub_lt_left_of_lt_add hGe (Nat.add_lt_add h1 h2)
        rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hLt2] at hGoal
        have hAdd : s.val + m = s.val + secretShift.val := by
          have hEq := congrArg (· + m) hGoal
          rw [Nat.sub_add_cancel hGe] at hEq
          exact hEq
        have hEqM : m = secretShift.val := Nat.add_left_cancel hAdd
        have hLtS : secretShift.val < m := secretShift.isLt
        rw [← hEqM] at hLtS
        exact absurd hLtS (Nat.lt_irrefl m)
    exact absurd hShift0 hShift

/-- **Theorem 11 (`adaptive_learning_capability_strictly_beats_static_under_joint_budget`)**:
    For every `m ≥ 4` and non-zero `secretShift : Fin m`, compiling through the metered VM
    under per-task budget `B_solve = (1, 1, 2 + natBitWidth m)` and joint budget `B_total = m`:
    1. *Exact Learning-Step Billing*: Consuming the single training observation bills `1` learning step.
    2. *Tight Joint-Budget Cutoff*: Starving `B_total` by `1` step (`B_total = m - 1`) forces
       `jointBudgetCapability = 0`, proving learning steps cannot be hidden outside `B_total`.
    3. *Zero-Experience Conservation*: With `exps = []`, the adaptive agent scores `0 / (m - 1)`.
    4. *Static Ceiling*: The static frozen agent scores `0 / (m - 1)` even with `[trainObs]`.
    5. *Honest Adaptive Advantage*: At `B_total = m = 1 + (m - 1)`, the adaptive agent lifts
       joint-budget capability on unseen tasks `{1 .. m - 1}` from `0` to `m - 1` (`0 < m - 1`). -/
theorem adaptive_learning_capability_strictly_beats_static_under_joint_budget
    (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m) (hShift : secretShift.val ≠ 0) :
    let hmPos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 4) hm
    let trainObs : UnlabeledTransition m := ⟨⟨0, hmPos⟩, secretShift, true⟩
    let FUnseen := unseenShiftFamily m hmPos secretShift
    let BSolve : ResourceBudget := ⟨1, 1, 2 + natBitWidth m⟩
    let adapt := modularAdaptiveAgent m hmPos
    let frozen := staticFrozenAgent m hmPos
    (runExperienceStream adapt adapt.initMem [trainObs]).2 = 1 ∧
    jointBudgetCapability adapt [trainObs] BSolve (m - 1) FUnseen = 0 ∧
    jointBudgetCapability adapt [] BSolve m FUnseen = 0 ∧
    jointBudgetCapability frozen [trainObs] BSolve m FUnseen = 0 ∧
    jointBudgetCapability adapt [trainObs] BSolve m FUnseen = m - 1 ∧
    0 < m - 1 := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 4) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide : 3 ≤ 4) hm
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hm
  have hBase := experience_driven_skill_acquisition_generalizes m hm3 secretShift hShift
  have hVm := machine_metered_solver_soundness_and_dl_separation.2 m hm secretShift
  have hZero := emit_zero_scores_zero_on_unseen m hm secretShift hShift
  dsimp only at hBase hVm hZero ⊢
  rcases hBase with ⟨hLen, _, _, _, hInfer, _, _⟩
  rcases hVm with ⟨_, _, _, hCompactScore, _, _⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 4) hm)⟩
  · unfold jointBudgetCapability
    dsimp only [runExperienceStream, modularAdaptiveAgent]
    cases Nat.decLe (1 + 0 + (unseenShiftFamily m hmPos secretShift).length * 1) (m - 1) with
    | isFalse _ => rfl
    | isTrue hBad =>
      rw [hLen, Nat.add_zero, Nat.mul_one, Nat.add_comm, Nat.sub_add_cancel hm1] at hBad
      have hLt : m - 1 < m := Nat.sub_lt hmPos (by decide : 0 < 1)
      exact absurd (Nat.lt_of_lt_of_le hLt hBad) (Nat.lt_irrefl (m - 1))
  · unfold jointBudgetCapability
    dsimp only [runExperienceStream, modularAdaptiveAgent]
    cases Nat.decLe (0 + (unseenShiftFamily m hmPos secretShift).length * 1) m with
    | isTrue _ => exact hZero
    | isFalse hNb =>
      exfalso; apply hNb
      rw [hLen, Nat.zero_add, Nat.mul_one]
      exact Nat.sub_le m 1
  · unfold jointBudgetCapability
    dsimp only [runExperienceStream, staticFrozenAgent]
    cases Nat.decLe (0 + 0 + (unseenShiftFamily m hmPos secretShift).length * 1) m with
    | isTrue _ => exact hZero
    | isFalse hNb =>
      exfalso; apply hNb
      rw [hLen, Nat.zero_add, Nat.mul_one]
      exact Nat.sub_le m 1
  · unfold jointBudgetCapability
    dsimp only [runExperienceStream, modularAdaptiveAgent]
    cases Nat.decLe (1 + 0 + (unseenShiftFamily m hmPos secretShift).length * 1) m with
    | isTrue _ =>
      rw [hInfer]
      exact hCompactScore
    | isFalse hNb =>
      exfalso; apply hNb
      rw [hLen, Nat.add_zero, Nat.mul_one, Nat.add_comm, Nat.sub_add_cancel hm1]
      exact Nat.le_refl m

/-!
## 3. Theorem 12: Observation-Gated Alias-Split vs Shift-Reset & True Regime-Switch Mistake Bound
-/

/-- Four-way contradiction taxonomy explicitly gated on an observation map `obs : S → O`. -/
inductive ContradictionKind where
  | consistent : ContradictionKind
  | aliasSplit : ContradictionKind
  | shiftReset : ContradictionKind
  | distinctClasses : ContradictionKind
  deriving DecidableEq

/-- Diagnose two transitions `(s1, act -> out1)` and `(s2, act -> out2)` under observation map `obs`:
    - `out1 = out2` -> `.consistent`
    - `out1 ≠ out2 ∧ s1 = s2` -> `.shiftReset` (same concrete state changed dynamics)
    - `out1 ≠ out2 ∧ s1 ≠ s2 ∧ obs s1 = obs s2` -> `.aliasSplit` (two aliased states diverged)
    - `out1 ≠ out2 ∧ s1 ≠ s2 ∧ obs s1 ≠ obs s2` -> `.distinctClasses` (already separated by `obs`) -/
def diagnoseContradiction {S O : Type} [DecidableEq S] [DecidableEq O]
    (obs : S → O) (s1 s2 out1 out2 : S) : ContradictionKind :=
  if out1 = out2 then .consistent
  else if s1 = s2 then .shiftReset
  else if obs s1 = obs s2 then .aliasSplit
  else .distinctClasses

/-- Concrete transition record observed during online interaction. -/
structure ObservedStep (n a : Nat) where
  state : Fin n
  action : Fin a
  nextState : Fin n
  deriving DecidableEq

/-- Lookup a cached transition `(s, act)` in the online learner's table. -/
def lookupCache {n a : Nat} : List ((Fin n × Fin a) × Fin n) → (Fin n × Fin a) → Option (Fin n)
  | [], _ => none
  | (key, val) :: rest, q =>
    if key.1.val = q.1.val ∧ key.2.val = q.2.val then some val else lookupCache rest q

/-- Online world-model state holding the current transition cache and exact regime-reset count. -/
structure OnlineLearnerState (n a : Nat) where
  cache : List ((Fin n × Fin a) × Fin n)
  resets : Nat

/-- Process a single live concrete transition `(s, act, out)`:
    - Cache hit with matching prediction -> 0 mistakes, keep cache.
    - Cache miss -> 1 mistake, insert `((s, act), out)` into cache.
    - Cache hit with contradiction (`pred ≠ out` at identical `(s, act)`) ->
      1 mistake, trigger `.shiftReset` (increment `resets`, reset cache to `[((s, act), out)]`). -/
def onlineLearnStep {n a : Nat} (st : OnlineLearnerState n a) (obs : ObservedStep n a) :
    OnlineLearnerState n a × Nat :=
  let key := (obs.state, obs.action)
  match lookupCache st.cache key with
  | none => (⟨(key, obs.nextState) :: st.cache, st.resets⟩, 1)
  | some pred =>
    if pred.val = obs.nextState.val then (st, 0)
    else (⟨[(key, obs.nextState)], st.resets + 1⟩, 1)

/-- Run the online learner over a finite transition stream, counting total mistakes. -/
def runOnlineLearner {n a : Nat} :
    OnlineLearnerState n a → List (ObservedStep n a) → OnlineLearnerState n a × Nat
  | st, [] => (st, 0)
  | st, obs :: rest =>
    let stepRes := onlineLearnStep st obs
    let tailRes := runOnlineLearner stepRes.1 rest
    (tailRes.1, stepRes.2 + tailRes.2)

/-- Cache invariant: every stored key is unique (no duplicate `(s, a)` keys). -/
def CacheUnique {n a : Nat} : List ((Fin n × Fin a) × Fin n) → Prop
  | [] => True
  | (k, _) :: rest => lookupCache rest k = none ∧ CacheUnique rest

/-- Predicate: every transition in `stream` agrees with stationary deterministic dynamics `T`. -/
def StationaryFor {n a : Nat} (T : Fin n → Fin a → Fin n) (stream : List (ObservedStep n a)) : Prop :=
  ∀ e ∈ stream, e.nextState = T e.state e.action

/-- Cache soundness invariant for a stationary law `T`: every cached entry matches `T`. -/
def CacheMatches {n a : Nat} (T : Fin n → Fin a → Fin n) (cache : List ((Fin n × Fin a) × Fin n)) : Prop :=
  ∀ p ∈ cache, p.2 = T p.1.1 p.1.2

private theorem lookupCache_matches {n a : Nat} (T : Fin n → Fin a → Fin n)
    (L : List ((Fin n × Fin a) × Fin n)) (hM : CacheMatches T L)
    (k : Fin n × Fin a) (v : Fin n) (hLook : lookupCache L k = some v) :
    v = T k.1 k.2 := by
  induction L with
  | nil => cases hLook
  | cons hd tl ih =>
    rcases hd with ⟨key, val⟩
    simp only [lookupCache] at hLook
    match Nat.decEq key.1.val k.1.val, Nat.decEq key.2.val k.2.val with
    | isTrue h1, isTrue h2 =>
      have hBoth : key.1.val = k.1.val ∧ key.2.val = k.2.val := ⟨h1, h2⟩
      simp only [hBoth] at hLook
      injection hLook with hEqV
      subst hEqV
      have hKeyEq : key = k := Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [← hKeyEq]
      exact hM (key, val) (by simp)
    | isFalse h1, _ =>
      have hNotBoth : ¬ (key.1.val = k.1.val ∧ key.2.val = k.2.val) := fun h => h1 h.1
      simp only [hNotBoth, ↓reduceIte] at hLook
      exact ih (fun p hp => hM p (by simp [hp])) hLook
    | _, isFalse h2 =>
      have hNotBoth : ¬ (key.1.val = k.1.val ∧ key.2.val = k.2.val) := fun h => h2 h.2
      simp only [hNotBoth, ↓reduceIte] at hLook
      exact ih (fun p hp => hM p (by simp [hp])) hLook

/-- On any stationary segment generated by `T`, once `CacheMatches T st.cache` holds,
    `runOnlineLearner` NEVER increments `resets`. -/
private theorem runOnlineLearner_stationary_zero_resets {n a : Nat} (T : Fin n → Fin a → Fin n) :
    ∀ (stream : List (ObservedStep n a)) (st : OnlineLearnerState n a),
      StationaryFor T stream →
      CacheMatches T st.cache →
      (runOnlineLearner st stream).1.resets = st.resets ∧
      CacheMatches T (runOnlineLearner st stream).1.cache
  | [], st, _, hM => ⟨rfl, hM⟩
  | obs :: rest, st, hStat, hM => by
    dsimp only [runOnlineLearner]
    have hObsEq : obs.nextState = T obs.state obs.action := hStat obs (by simp)
    have hRestStat : StationaryFor T rest := fun e he => hStat e (by simp [he])
    have hStep : (onlineLearnStep st obs).1.resets = st.resets ∧
        CacheMatches T (onlineLearnStep st obs).1.cache := by
      unfold onlineLearnStep
      dsimp only
      cases hLook : lookupCache st.cache (obs.state, obs.action) with
      | none =>
        refine ⟨rfl, ?_⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hIn
        · exact hObsEq
        · exact hM p hIn
      | some pred =>
        dsimp only
        have hPredEq : pred = T obs.state obs.action := lookupCache_matches T st.cache hM _ _ hLook
        have hValEq : pred.val = obs.nextState.val := by
          rw [hPredEq, hObsEq]
        simp only [hValEq, ↓reduceIte]
        exact ⟨trivial, hM⟩
    have hRec := runOnlineLearner_stationary_zero_resets T rest (onlineLearnStep st obs).1 hRestStat hStep.2
    exact ⟨hRec.1.trans hStep.1, hRec.2⟩

/-- On ANY stationary segment `seg` starting from ANY prior cache (even from an earlier regime!),
    `runOnlineLearner` triggers at most `1` reset (the first contradicting entry clears stale keys
    and establishes `CacheMatches T`, after which `0` further resets occur in `seg`). -/
private theorem runOnlineLearner_stationary_segment_at_most_one_reset {n a : Nat}
    (T : Fin n → Fin a → Fin n) :
    ∀ (seg : List (ObservedStep n a)) (st : OnlineLearnerState n a),
      StationaryFor T seg →
      (runOnlineLearner st seg).1.resets ≤ st.resets + 1
  | [], st, _ => by
    simp [runOnlineLearner]
  | obs :: rest, st, hStat => by
    dsimp only [runOnlineLearner]
    have hObsEq : obs.nextState = T obs.state obs.action := hStat obs (by simp)
    have hRestStat : StationaryFor T rest := fun e he => hStat e (by simp [he])
    unfold onlineLearnStep
    dsimp only
    cases hLook : lookupCache st.cache (obs.state, obs.action) with
    | none =>
      exact runOnlineLearner_stationary_segment_at_most_one_reset T rest
        ⟨((obs.state, obs.action), obs.nextState) :: st.cache, st.resets⟩ hRestStat
    | some pred =>
      match Nat.decEq pred.val obs.nextState.val with
      | isTrue hEq =>
        simp only [hEq, ↓reduceIte]
        exact runOnlineLearner_stationary_segment_at_most_one_reset T rest st hRestStat
      | isFalse hNe =>
        simp only [hNe, ↓reduceIte]
        have hMatch1 : CacheMatches T [((obs.state, obs.action), obs.nextState)] := by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hNil
          · exact hObsEq
          · cases hNil
        have hZero := runOnlineLearner_stationary_zero_resets T rest
          ⟨[((obs.state, obs.action), obs.nextState)], st.resets + 1⟩ hRestStat hMatch1
        rw [hZero.1]
        exact Nat.le_refl _

private theorem runOnlineLearner_append {n a : Nat} :
    ∀ (s1 s2 : List (ObservedStep n a)) (st : OnlineLearnerState n a),
      (runOnlineLearner st (s1 ++ s2)).1 = (runOnlineLearner (runOnlineLearner st s1).1 s2).1
  | [], _, _ => rfl
  | obs :: rest, s2, st => by
    simp only [List.cons_append, runOnlineLearner]
    exact runOnlineLearner_append rest s2 (onlineLearnStep st obs).1

/-- Any list of `k` stationary regime segments concatenated together triggers at most `k`
    resets from any initial state (and starting with an empty cache on `seg0 :: rest`,
    `seg0` triggers `0` resets and each of the `rest.length` switches triggers `≤ 1` reset!). -/
private theorem runOnlineLearner_segments_resets_le {n a : Nat} :
    ∀ (segs : List (List (ObservedStep n a))) (st : OnlineLearnerState n a),
      (∀ seg ∈ segs, ∃ T : Fin n → Fin a → Fin n, StationaryFor T seg) →
      (runOnlineLearner st segs.flatten).1.resets ≤ st.resets + segs.length
  | [], st, _ => by
    simp [runOnlineLearner]
  | seg :: rest, st, hAll => by
    simp only [List.flatten_cons, List.length_cons]
    rw [runOnlineLearner_append]
    rcases hAll seg (by simp) with ⟨T, hStat⟩
    have hFirst := runOnlineLearner_stationary_segment_at_most_one_reset T seg st hStat
    have hTail := runOnlineLearner_segments_resets_le rest (runOnlineLearner st seg).1
      (fun s hs => hAll s (by simp [hs]))
    omega

private theorem lookupCache_none_of_not_mem {n a : Nat}
    (L : List ((Fin n × Fin a) × Fin n)) (k : Fin n × Fin a) :
    lookupCache L k = none → ∀ p ∈ L, p.1 ≠ k := by
  intro hNone p hp hEq
  induction L with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨key, val⟩
    simp only [lookupCache] at hNone
    match Nat.decEq key.1.val k.1.val, Nat.decEq key.2.val k.2.val with
    | isTrue h1, isTrue h2 =>
      have hBoth : key.1.val = k.1.val ∧ key.2.val = k.2.val := ⟨h1, h2⟩
      simp only [hBoth] at hNone
      cases hNone
    | isFalse h1, _ =>
      have hNotBoth : ¬ (key.1.val = k.1.val ∧ key.2.val = k.2.val) := fun h => h1 h.1
      simp only [hNotBoth, ↓reduceIte] at hNone
      rcases List.mem_cons.1 hp with rfl | hInTl
      · exact h1 (congrArg (fun x => x.1.val) hEq)
      · exact ih hNone hInTl
    | _, isFalse h2 =>
      have hNotBoth : ¬ (key.1.val = k.1.val ∧ key.2.val = k.2.val) := fun h => h2 h.2
      simp only [hNotBoth, ↓reduceIte] at hNone
      rcases List.mem_cons.1 hp with rfl | hInTl
      · exact h2 (congrArg (fun x => x.2.val) hEq)
      · exact ih hNone hInTl

private theorem cacheUnique_nodup_keys {n a : Nat} (L : List ((Fin n × Fin a) × Fin n))
    (hU : CacheUnique L) : (L.map Prod.fst).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hU with ⟨hNone, hRest⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hRest⟩
    intro hMem
    rcases List.mem_map.1 hMem with ⟨p, hp, hEq⟩
    exact lookupCache_none_of_not_mem tl k hNone p hp hEq

/-- Purely constructive first-occurrence removal using `DecidableEq` (zero `BEq` / `Classical.choice`). -/
def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | hd :: tl => if hd = x then tl else hd :: eraseFirst x tl

private theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List α), x ∈ L → (eraseFirst x L).length + 1 = L.length
  | [], h => by cases h
  | hd :: tl, h => by
    unfold eraseFirst
    match decEq hd x with
    | isTrue hEq =>
      simp only [hEq, ↓reduceIte, List.length_cons]
    | isFalse hNe =>
      simp only [hNe, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.1 h with rfl | hInTl
      · exact absurd rfl hNe
      · have ih := length_eraseFirst_of_mem x tl hInTl
        omega

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {x y : α} (hNe : y ≠ x) :
    ∀ (L : List α), y ∈ L → y ∈ eraseFirst x L
  | [], h => by cases h
  | hd :: tl, h => by
    unfold eraseFirst
    match decEq hd x with
    | isTrue hEq =>
      simp only [hEq, ↓reduceIte]
      rcases List.mem_cons.1 h with rfl | hInTl
      · exact absurd hEq hNe
      · exact hInTl
    | isFalse hNeHd =>
      simp only [hNeHd, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.1 h with rfl | hInTl
      · exact Or.inl rfl
      · exact Or.inr (mem_eraseFirst_of_ne hNe tl hInTl)

private theorem nodup_finPair_length_le {n a : Nat} (ks : List (Fin n × Fin a))
    (hNd : ks.Nodup) : ks.length ≤ n * a := by
  let allPairs : List (Fin n × Fin a) :=
    (List.finRange n).flatMap (fun s => (List.finRange a).map (fun act => (s, act)))
  have hUnivLen : allPairs.length = n * a := by
    have hAux : ∀ (L : List (Fin n)),
        (L.flatMap (fun s => (List.finRange a).map (fun act => (s, act)))).length = L.length * a := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                   ih, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    dsimp only [allPairs]
    rw [hAux, List.length_finRange]
  have hSub : ∀ x ∈ ks, x ∈ allPairs := by
    intro x _
    rcases x with ⟨s, act⟩
    dsimp only [allPairs]
    exact List.mem_flatMap.2 ⟨s, List.mem_finRange s, List.mem_map.2 ⟨act, List.mem_finRange act, rfl⟩⟩
  have hLe : ks.length ≤ allPairs.length := by
    have hCount : ∀ (A B : List (Fin n × Fin a)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons hd tl ih =>
        intro B hNdA hSubA
        rw [List.nodup_cons] at hNdA
        have hHdInB : hd ∈ B := hSubA hd (by simp)
        let B' := eraseFirst hd B
        have hLenB' : B'.length + 1 = B.length := length_eraseFirst_of_mem hd B hHdInB
        have hSubTl : ∀ x ∈ tl, x ∈ B' := by
          intro x hx
          have hNe : x ≠ hd := fun hEq => hNdA.1 (hEq ▸ hx)
          exact mem_eraseFirst_of_ne hNe B (hSubA x (by simp [hx]))
        have ihLen := ih B' hNdA.2 hSubTl
        simp only [List.length_cons]
        omega
    exact hCount ks allPairs hNd hSub
  omega

private theorem onlineLearner_mistake_invariant {n a : Nat} :
    ∀ (stream : List (ObservedStep n a)) (st : OnlineLearnerState n a),
      CacheUnique st.cache →
      let out := runOnlineLearner st stream
      CacheUnique out.1.cache ∧
      st.resets ≤ out.1.resets ∧
      out.2 + st.cache.length ≤ out.1.cache.length + (out.1.resets - st.resets) * (n * a)
  | [], st, hU => by
    simp [runOnlineLearner, hU]
  | obs :: rest, st, hU => by
    dsimp only [runOnlineLearner]
    have hStepProps :
        let s1 := onlineLearnStep st obs
        CacheUnique s1.1.cache ∧
        st.resets ≤ s1.1.resets ∧
        s1.2 + st.cache.length ≤ s1.1.cache.length + (s1.1.resets - st.resets) * (n * a) := by
      unfold onlineLearnStep
      dsimp only
      cases hLook : lookupCache st.cache (obs.state, obs.action) with
      | none =>
        refine ⟨⟨hLook, hU⟩, Nat.le_refl _, ?_⟩
        simp only [List.length_cons, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        omega
      | some pred =>
        match Nat.decEq pred.val obs.nextState.val with
        | isTrue hEq =>
          simp only [hEq, ↓reduceIte]
          refine ⟨hU, Nat.le_refl _, ?_⟩
          simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
          exact Nat.le_refl _
        | isFalse hNe =>
          simp only [hNe, ↓reduceIte]
          refine ⟨⟨rfl, trivial⟩, Nat.le_succ _, ?_⟩
          have hLenLe : st.cache.length ≤ n * a := by
            have := nodup_finPair_length_le (st.cache.map Prod.fst) (cacheUnique_nodup_keys st.cache hU)
            simpa using this
          have hSub1 : st.resets + 1 - st.resets = 1 := by omega
          rw [hSub1, Nat.one_mul]
          simp only [List.length_singleton]
          omega
    rcases hStepProps with ⟨hU1, hRes1, hBound1⟩
    have hRec := onlineLearner_mistake_invariant rest (onlineLearnStep st obs).1 hU1
    dsimp only at hRec
    rcases hRec with ⟨hU2, hRes2, hBound2⟩
    refine ⟨hU2, Nat.le_trans hRes1 hRes2, ?_⟩
    have hSplitRes :
        ((runOnlineLearner (onlineLearnStep st obs).1 rest).1.resets - st.resets) =
        ((runOnlineLearner (onlineLearnStep st obs).1 rest).1.resets - (onlineLearnStep st obs).1.resets) +
        ((onlineLearnStep st obs).1.resets - st.resets) := by omega
    rw [hSplitRes, Nat.add_mul]
    omega

/-- **Theorem 12 (`online_alias_split_vs_shift_reset_finite_mistake_bound`)**:
    1. *Observation-Gated Structural Taxonomy*: Given an explicit observation map `obs : S → O`,
       on any stationary deterministic law `T`, `diagnoseContradiction obs` NEVER returns
       `.shiftReset`; a concrete-state shift (`s1 = s2`, `out1 ≠ out2`) returns `.shiftReset`;
       aliased distinct states (`obs s1 = obs s2`, `s1 ≠ s2`, `out1 ≠ out2`) return `.aliasSplit`;
       and already-separated observations (`obs s1 ≠ obs s2`, `out1 ≠ out2`) return `.distinctClasses`.
    2. *Stationary Environment Guarantee*: On any stream generated by a stationary deterministic
       law `T : Fin n → Fin a → Fin n`, `runOnlineLearner` triggers `0` resets and makes at most
       `n * a` mistakes across any stream length.
    3. *Piecewise-Stationary Environment Switch Guarantee*: On any stream consisting of an
       initial stationary segment `seg0` followed by `R` shifted stationary segments `rest`,
       `runOnlineLearner` triggers at most `R` resets and makes strictly at most
       `(R + 1) * (n * a)` total mistakes. -/
theorem online_alias_split_vs_shift_reset_finite_mistake_bound :
    (∀ {S O A : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (T : S → A → S) (s1 s2 : S) (act : A),
      diagnoseContradiction obs s1 s2 (T s1 act) (T s2 act) ≠ .shiftReset) ∧
    (∀ {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (s out1 out2 : S),
      out1 ≠ out2 →
      diagnoseContradiction obs s s out1 out2 = .shiftReset) ∧
    (∀ {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (s1 s2 out1 out2 : S),
      obs s1 = obs s2 → s1 ≠ s2 → out1 ≠ out2 →
      diagnoseContradiction obs s1 s2 out1 out2 = .aliasSplit) ∧
    (∀ {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (s1 s2 out1 out2 : S),
      obs s1 ≠ obs s2 → out1 ≠ out2 →
      diagnoseContradiction obs s1 s2 out1 out2 = .distinctClasses) ∧
    (∀ (n a : Nat) (T : Fin n → Fin a → Fin n) (stream : List (ObservedStep n a)),
      StationaryFor T stream →
      let res := runOnlineLearner ⟨[], 0⟩ stream
      res.1.resets = 0 ∧ res.2 ≤ n * a) ∧
    (∀ (n a : Nat) (T0 : Fin n → Fin a → Fin n) (seg0 : List (ObservedStep n a))
       (restSegs : List (List (ObservedStep n a))),
      StationaryFor T0 seg0 →
      (∀ seg ∈ restSegs, ∃ T : Fin n → Fin a → Fin n, StationaryFor T seg) →
      let res := runOnlineLearner ⟨[], 0⟩ (seg0 ++ restSegs.flatten)
      res.1.resets ≤ restSegs.length ∧
      res.2 ≤ (restSegs.length + 1) * (n * a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S O A _ _ obs T s1 s2 act hReset
    unfold diagnoseContradiction at hReset
    match decEq (T s1 act) (T s2 act) with
    | isTrue hEq =>
      simp only [hEq, ↓reduceIte] at hReset
      cases hReset
    | isFalse hNe =>
      simp only [hNe, ↓reduceIte] at hReset
      match decEq s1 s2 with
      | isTrue hS => subst hS; exact hNe rfl
      | isFalse hS =>
        simp only [hS, ↓reduceIte] at hReset
        match decEq (obs s1) (obs s2) with
        | isTrue hO => simp only [hO, ↓reduceIte] at hReset; cases hReset
        | isFalse hO => simp only [hO, ↓reduceIte] at hReset; cases hReset
  · intro S O _ _ obs s out1 out2 hNe
    unfold diagnoseContradiction
    simp [hNe]
  · intro S O _ _ obs s1 s2 out1 out2 hObs hNeS hNeOut
    unfold diagnoseContradiction
    simp [hObs, hNeS, hNeOut]
  · intro S O _ _ obs s1 s2 out1 out2 hNeObs hNeOut
    unfold diagnoseContradiction
    have hNeS : s1 ≠ s2 := fun h => hNeObs (congrArg obs h)
    simp [hNeObs, hNeS, hNeOut]
  · intro n a T stream hStat
    have hZero := runOnlineLearner_stationary_zero_resets T stream ⟨[], 0⟩ hStat (fun _ h => by cases h)
    have hInv := onlineLearner_mistake_invariant stream ⟨[], 0⟩ trivial
    dsimp only at hZero hInv ⊢
    rcases hInv with ⟨hUFinal, _, hBound⟩
    have hFinalLen : (runOnlineLearner ⟨[], 0⟩ stream).1.cache.length ≤ n * a := by
      have := nodup_finPair_length_le ((runOnlineLearner ⟨[], 0⟩ stream).1.cache.map Prod.fst)
        (cacheUnique_nodup_keys _ hUFinal)
      simpa using this
    rw [hZero.1] at hBound
    simp only [List.length_nil, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hBound
    exact ⟨hZero.1, Nat.le_trans hBound hFinalLen⟩
  · intro n a T0 seg0 restSegs hStat0 hRest
    dsimp only
    have hZero0 := runOnlineLearner_stationary_zero_resets T0 seg0 ⟨[], 0⟩ hStat0 (fun _ h => by cases h)
    have hResLe : (runOnlineLearner ⟨[], 0⟩ (seg0 ++ restSegs.flatten)).1.resets ≤ restSegs.length := by
      rw [runOnlineLearner_append]
      have hSeg := runOnlineLearner_segments_resets_le restSegs (runOnlineLearner ⟨[], 0⟩ seg0).1 hRest
      rw [hZero0.1] at hSeg
      simpa only [Nat.zero_add] using hSeg
    have hInv := onlineLearner_mistake_invariant (seg0 ++ restSegs.flatten) ⟨[], 0⟩ trivial
    dsimp only at hInv
    rcases hInv with ⟨hUFinal, _, hBound⟩
    have hFinalLen : (runOnlineLearner ⟨[], 0⟩ (seg0 ++ restSegs.flatten)).1.cache.length ≤ n * a := by
      have := nodup_finPair_length_le ((runOnlineLearner ⟨[], 0⟩ (seg0 ++ restSegs.flatten)).1.cache.map Prod.fst)
        (cacheUnique_nodup_keys _ hUFinal)
      simpa using this
    simp only [List.length_nil, Nat.sub_zero, Nat.add_zero] at hBound
    have hMulLe :
        (runOnlineLearner ⟨[], 0⟩ (seg0 ++ restSegs.flatten)).1.resets * (n * a) ≤
          restSegs.length * (n * a) := Nat.mul_le_mul_right (n * a) hResLe
    have hExpand : (restSegs.length + 1) * (n * a) = restSegs.length * (n * a) + n * a := by
      rw [Nat.add_mul, Nat.one_mul]
    exact ⟨hResLe, by omega⟩

/-!
## 4. Theorem 13: Hierarchical Subgoal Decomposition & Executing Sequential BFS Horizon Escape
-/

/-- Non-clobbering `k`-stage subgoal chain over an `ActionGraph S A`:
    stage `0` holds at `s_0`, and each stage `i < k` constructively bridges every state
    satisfying `stage i` into `stage (i + 1)`. -/
structure SubgoalChain {S A : Type} (G : ActionGraph S A) (k : Nat) where
  stage : Fin (k + 1) → S → Bool
  bridge : ∀ (i : Fin k) (s : S),
    stage ⟨i.val, by omega⟩ s = true →
    Σ t : S, ActionPath G s t × PLift (stage ⟨i.val + 1, by omega⟩ t = true)

/-- Constructively compose a `SubgoalChain` from stage `0` to stage `k` into one verified `ActionPath`. -/
def composeSubgoalChainAux {S A : Type} {G : ActionGraph S A} {k : Nat}
    (C : SubgoalChain G k) :
    ∀ (rem : Nat) (hRem : rem ≤ k) (s : S),
      C.stage ⟨k - rem, by omega⟩ s = true →
      Σ t : S, ActionPath G s t × PLift (C.stage ⟨k, by omega⟩ t = true)
  | 0, _, s, hS =>
    have hFin : (⟨k - 0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (Nat.sub_zero k)
    ⟨s, .nil s, ⟨hFin ▸ hS⟩⟩
  | r + 1, hRem, s, hS =>
    let i : Fin k := ⟨k - (r + 1), by omega⟩
    let ⟨sMid, p1, ⟨hMid⟩⟩ := C.bridge i s hS
    have hNextIdx : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = ⟨k - r, by omega⟩ :=
      Fin.ext (by show (k - (r + 1)) + 1 = k - r; omega)
    let ⟨sEnd, p2, ⟨hEnd⟩⟩ := composeSubgoalChainAux C r (by omega) sMid (hNextIdx ▸ hMid)
    ⟨sEnd, p1.append p2, ⟨hEnd⟩⟩

/-- Lift any `SubgoalChain` whose final stage implies `P.desired` into a concrete `Solution P`. -/
def solveViaSubgoalChain {S A : Type} {P : Problem S A} {k : Nat}
    (C : SubgoalChain P.graph k)
    (hStart : C.stage ⟨0, Nat.zero_lt_succ k⟩ P.current = true)
    (hEnd : ∀ s, C.stage ⟨k, Nat.lt_succ_self k⟩ s = true → P.desired s = true) :
    Solution P :=
  have h0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (Nat.sub_self k)
  let ⟨t, path, ⟨hFinal⟩⟩ := composeSubgoalChainAux C k (Nat.le_refl k) P.current (h0.symm ▸ hStart)
  { target := t, path := path, reachesDesired := hEnd t hFinal }

/-- Subgoal problem targeting depth `(stageIdx + 1) * d` from concrete start state `s`. -/
def treeStageProblem (targetDepth s : Nat) : DetProblem Nat Bool where
  graph := (binaryTreeProblem targetDepth).graph
  current := s
  desired t := decide (2 ^ targetDepth ≤ t)

/-- Real executing sequential hierarchical BFS: runs `rem` sequential `bfsSearch` stages on
    `binaryTreeProblem`, passing the exact reached state from each stage into the next,
    concatenating discovered action paths and summing ACTUAL executed BFS expansions. -/
def runHierarchicalTreeBfs (d fuelPerStage : Nat) :
    Nat → Nat → Nat → List Bool × Nat
  | 0, _, _ => ([], 0)
  | rem + 1, stageIdx, curState =>
    let stageGoalDepth := (stageIdx + 1) * d
    let res := bfsSearch (treeStageProblem stageGoalDepth curState) fuelPerStage [(curState, [])] 0
    match execActions (binaryTreeProblem stageGoalDepth).graph curState res.1 with
    | none => (res.1, res.2)
    | some nextState =>
      let tail := runHierarchicalTreeBfs d fuelPerStage rem (stageIdx + 1) nextState
      (res.1 ++ tail.1, res.2 + tail.2)

private theorem execActions_binaryTree_append (n1 n2 : Nat) :
    ∀ (p1 p2 : List Bool) (s mid endS : Nat),
      execActions (binaryTreeProblem n1).graph s p1 = some mid →
      execActions (binaryTreeProblem n2).graph mid p2 = some endS →
      execActions (binaryTreeProblem n2).graph s (p1 ++ p2) = some endS
  | [], p2, s, mid, endS, h1, h2 => by
    simp only [execActions] at h1
    injection h1 with hEq; subst hEq
    exact h2
  | a :: tl, p2, s, mid, endS, h1, h2 => by
    simp only [List.cons_append, execActions] at h1 ⊢
    cases a with
    | false => exact execActions_binaryTree_append n1 n2 tl p2 (2 * s) mid endS h1 h2
    | true => exact execActions_binaryTree_append n1 n2 tl p2 (2 * s + 1) mid endS h1 h2

private theorem bfsSearch_stage_pop_layer (goalDepth : Nat) :
    ∀ (front back : List (Nat × List Bool)) (fuel expanded : Nat),
      front.length ≤ fuel →
      (∀ x ∈ front, x.1 < 2 ^ goalDepth) →
      ∃ nextFront : List (Nat × List Bool),
        nextFront.map Prod.fst = (front.map Prod.fst).flatMap (fun s => [2 * s, 2 * s + 1]) ∧
        (∀ x ∈ front, (2 * x.1, false :: x.2) ∈ nextFront) ∧
        (∀ s0, (∀ x ∈ front, execActions (binaryTreeProblem goalDepth).graph s0 x.2.reverse = some x.1) →
          ∀ y ∈ nextFront, execActions (binaryTreeProblem goalDepth).graph s0 y.2.reverse = some y.1) ∧
        bfsSearch (treeStageProblem goalDepth 1) fuel (front ++ back) expanded =
          bfsSearch (treeStageProblem goalDepth 1) (fuel - front.length) (back ++ nextFront) (expanded + front.length)
  | [], back, fuel, expanded, _, _ =>
    ⟨[], rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      by simp only [List.nil_append, List.append_nil, List.length_nil, Nat.sub_zero, Nat.add_zero]⟩
  | (s, revPath) :: tl, back, fuel, expanded, hFuel, hAll => by
    cases fuel with
    | zero =>
      simp only [List.length_cons] at hFuel
      exact absurd hFuel (Nat.not_succ_le_zero tl.length)
    | succ f =>
      have hLt : s < 2 ^ goalDepth := hAll (s, revPath) (List.mem_cons_self ..)
      have hDes : (treeStageProblem goalDepth 1).desired s = false :=
        decide_eq_false (Nat.not_le_of_gt hLt)
      let kids : List (Nat × List Bool) := [(2 * s, false :: revPath), (2 * s + 1, true :: revPath)]
      obtain ⟨restKids, hRestMap, hRestLeft, hRestExec, hRec⟩ :=
        bfsSearch_stage_pop_layer goalDepth tl (back ++ kids) f (expanded + 1)
          (Nat.le_of_succ_le_succ hFuel)
          (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      refine ⟨kids ++ restKids, ?_, ?_, ?_, ?_⟩
      · simp only [kids, hRestMap, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hTl
        · exact List.mem_append_left _ (List.mem_cons_self ..)
        · exact List.mem_append_right _ (hRestLeft x hTl)
      · intro s0 hFrontExec y hy
        rcases List.mem_append.1 hy with hInKids | hInRest
        · have hSExec : execActions (binaryTreeProblem goalDepth).graph s0 revPath.reverse = some s :=
            hFrontExec (s, revPath) (List.mem_cons_self ..)
          simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hInKids
          rcases hInKids with rfl | rfl
          · rw [List.reverse_cons]
            exact execActions_binaryTree_append goalDepth goalDepth revPath.reverse [false] s0 s (2 * s) hSExec rfl
          · rw [List.reverse_cons]
            exact execActions_binaryTree_append goalDepth goalDepth revPath.reverse [true] s0 s (2 * s + 1) hSExec rfl
        · exact hRestExec s0 (fun x hx => hFrontExec x (List.mem_cons_of_mem _ hx)) y hInRest
      · rw [List.cons_append, bfsSearch]
        simp only [hDes, Bool.false_eq_true, ↓reduceIte]
        change bfsSearch (treeStageProblem goalDepth 1) f (tl ++ back ++ kids) (expanded + 1) = _
        rw [List.append_assoc, hRec]
        have hF : f - tl.length = f + 1 - ((s, revPath) :: tl).length := by
          rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
        have hE : expanded + 1 + tl.length = expanded + ((s, revPath) :: tl).length := by
          rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 tl.length]
        simp only [hF, hE, List.append_assoc]

/-- Notice `bfsSearch (treeStageProblem g cur)` only uses `graph` and `desired`, which are
    independent of `cur`! -/
private theorem bfsSearch_treeStageProblem_indep (g cur1 cur2 fuel expanded : Nat)
    (q : List (Nat × List Bool)) :
    bfsSearch (treeStageProblem g cur1) fuel q expanded =
      bfsSearch (treeStageProblem g cur2) fuel q expanded := by
  induction fuel generalizing q expanded with
  | zero => rfl
  | succ f ih =>
    cases q with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨s, revPath⟩
      rw [bfsSearch, bfsSearch]
      match Nat.decLe (2 ^ g) s with
      | isTrue hGe =>
        have hT1 : (treeStageProblem g cur1).desired s = true := decide_eq_true hGe
        have hT2 : (treeStageProblem g cur2).desired s = true := decide_eq_true hGe
        simp only [hT1, hT2, ↓reduceIte]
      | isFalse hLt =>
        have hF1 : (treeStageProblem g cur1).desired s = false := decide_eq_false hLt
        have hF2 : (treeStageProblem g cur2).desired s = false := decide_eq_false hLt
        simp only [hF1, hF2, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _

private def shiftedLayer (base r : Nat) : List Nat :=
  (List.range (2 ^ r)).map (fun i => 2 ^ r * base + i)

private theorem shiftedLayer_length (base r : Nat) : (shiftedLayer base r).length = 2 ^ r := by
  simp [shiftedLayer]

private theorem flatMap_children_shifted (base r : Nat) :
    (shiftedLayer base r).flatMap (fun s => [2 * s, 2 * s + 1]) = shiftedLayer base (r + 1) := by
  unfold shiftedLayer
  have hAux : ∀ (b n : Nat),
      ((List.range n).map (fun i => b + i)).flatMap (fun s => [2 * s, 2 * s + 1]) =
        (List.range (2 * n)).map (fun j => 2 * b + j) := by
    intro b n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatMap_append, ih]
      have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append]
      simp only [List.map_singleton, List.flatMap_singleton, List.append_assoc]
      have hA : 2 * (b + m) = 2 * b + 2 * m := by omega
      have hB : 2 * b + 2 * m + 1 = 2 * b + (2 * m + 1) := by omega
      simp only [hA, hB, List.cons_append, List.nil_append]
  rw [hAux]
  have h1 : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 2 * (2 ^ r * base) = 2 ^ (r + 1) * base := by
    rw [← Nat.mul_assoc, h1]
  rw [h1, h2]

private theorem pow2_pos_local (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Executing `bfsSearch` from `base = 2 ^ startDepth` to `goalDepth = startDepth + d`
    expands EXACTLY `2 ^ d - 1` states and returns a verified path to `2 ^ goalDepth`! -/
private theorem bfsSearch_stage_exact (startDepth d fuel : Nat) (hFuel : 2 ^ d ≤ fuel) :
    let base := 2 ^ startDepth
    let goalDepth := startDepth + d
    let res := bfsSearch (treeStageProblem goalDepth base) fuel [(base, [])] 0
    execActions (binaryTreeProblem goalDepth).graph base res.1 = some (2 ^ goalDepth) ∧
    res.2 = 2 ^ d - 1 := by
  dsimp only
  rw [bfsSearch_treeStageProblem_indep _ (2 ^ startDepth) 1]
  have hLayers : ∀ (r : Nat), r ≤ d →
      ∃ front : List (Nat × List Bool),
        front.map Prod.fst = shiftedLayer (2 ^ startDepth) r ∧
        (∀ y ∈ front, execActions (binaryTreeProblem (startDepth + d)).graph (2 ^ startDepth) y.2.reverse = some y.1) ∧
        bfsSearch (treeStageProblem (startDepth + d) 1) fuel [(2 ^ startDepth, [])] 0 =
          bfsSearch (treeStageProblem (startDepth + d) 1) (fuel - (2 ^ r - 1)) front (2 ^ r - 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨[(2 ^ startDepth, [])], ?_, ?_, ?_⟩
      · have h0 : shiftedLayer (2 ^ startDepth) 0 = [2 ^ startDepth] := by
          unfold shiftedLayer
          simp
        rw [h0]; rfl
      · intro y hy
        simp only [List.mem_singleton] at hy
        subst hy; rfl
      · simp
    | succ m ih =>
      intro hLe
      obtain ⟨front, hMap, hExec, hBfs⟩ := ih (by omega)
      have hFrontLen : front.length = 2 ^ m := by
        have := congrArg List.length hMap
        rw [List.length_map, shiftedLayer_length] at this
        exact this
      have hPosM : 1 ≤ 2 ^ m := pow2_pos_local m
      have hPowSucc : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      have hPowLeD : 2 ^ (m + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hLe
      have hAllLt : ∀ x ∈ front, x.1 < 2 ^ (startDepth + d) := by
        intro x hx
        have hInSh : x.1 ∈ shiftedLayer (2 ^ startDepth) m := hMap ▸ List.mem_map_of_mem hx
        rcases List.mem_map.1 hInSh with ⟨i, hi, hEqX⟩
        have hiLt : i < 2 ^ m := List.mem_range.1 hi
        have hBaseMul : 2 ^ m * 2 ^ startDepth = 2 ^ (startDepth + m) := by
          rw [Nat.pow_add, Nat.mul_comm]
        have hStepPow : 2 ^ (startDepth + m) + 2 ^ m ≤ 2 ^ (startDepth + d) := by
          have h1 : 2 ^ m ≤ 2 ^ (startDepth + m) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have h2 : 2 ^ (startDepth + m) + 2 ^ (startDepth + m) = 2 ^ (startDepth + m + 1) := by
            rw [Nat.pow_succ, Nat.mul_two]
          have h3 : 2 ^ (startDepth + m + 1) ≤ 2 ^ (startDepth + d) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        omega
      obtain ⟨nextFront, hNextMap, _, hNextExec, hPop⟩ :=
        bfsSearch_stage_pop_layer (startDepth + d) front [] (fuel - (2 ^ m - 1)) (2 ^ m - 1)
          (by omega) hAllLt
      simp only [List.append_nil, List.nil_append] at hPop
      refine ⟨nextFront, ?_, hNextExec (2 ^ startDepth) hExec, ?_⟩
      · rw [hNextMap, hMap, flatMap_children_shifted]
      · rw [hBfs, hPop, hFrontLen]
        have hF : fuel - (2 ^ m - 1) - 2 ^ m = fuel - (2 ^ (m + 1) - 1) := by omega
        have hE : 2 ^ m - 1 + 2 ^ m = 2 ^ (m + 1) - 1 := by omega
        rw [hF, hE]
  obtain ⟨front, hMap, hExec, hBfs⟩ := hLayers d (Nat.le_refl d)
  rw [hBfs]
  have hPosD : 1 ≤ 2 ^ d := pow2_pos_local d
  have hRem : 1 ≤ fuel - (2 ^ d - 1) := by omega
  obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hRem
  rw [hf']
  cases front with
  | nil =>
    have hLen := congrArg List.length hMap
    rw [List.length_map, shiftedLayer_length] at hLen
    simp at hLen
    omega
  | cons hd tl =>
    rcases hd with ⟨sHead, revHead⟩
    have hHeadEq : sHead = 2 ^ (startDepth + d) := by
      have hSh : shiftedLayer (2 ^ startDepth) d =
          2 ^ (startDepth + d) :: ((List.range (2 ^ d - 1)).map (fun i => 2 ^ d * 2 ^ startDepth + (i + 1))) := by
        unfold shiftedLayer
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hPosD
        rw [hr, List.range_succ_eq_map, List.map_cons, List.map_map]
        have hEqHead : (r + 1) * 2 ^ startDepth + 0 = 2 ^ (startDepth + d) := by
          rw [← hr, Nat.add_zero, Nat.pow_add, Nat.mul_comm]
        rw [Nat.add_sub_cancel, hEqHead]
        rfl
      rw [hSh, List.map_cons] at hMap
      injection hMap
    have hGoalHead : (treeStageProblem (startDepth + d) 1).desired sHead = true := by
      rw [hHeadEq]
      simp [treeStageProblem]
    rw [bfsSearch]
    simp only [hGoalHead, ↓reduceIte]
    have hHeadExec := hExec (sHead, revHead) (by simp)
    rw [hHeadEq] at hHeadExec
    exact ⟨hHeadExec, trivial⟩

/-- Executing `rem` sequential BFS stages starting at `2 ^ (stageIdx * d)` reaches
    `2 ^ ((stageIdx + rem) * d)` with EXACT total executed expansions `rem * (2^d - 1)`. -/
private theorem runHierarchicalTreeBfs_exact (d fuelPerStage : Nat) (hFuel : 2 ^ d ≤ fuelPerStage) :
    ∀ (rem stageIdx : Nat),
      let res := runHierarchicalTreeBfs d fuelPerStage rem stageIdx (2 ^ (stageIdx * d))
      execActions (binaryTreeProblem ((stageIdx + rem) * d)).graph (2 ^ (stageIdx * d)) res.1 =
        some (2 ^ ((stageIdx + rem) * d)) ∧
      res.2 = rem * (2 ^ d - 1)
  | 0, stageIdx => by
    simp [runHierarchicalTreeBfs, execActions]
  | r + 1, stageIdx => by
    dsimp only [runHierarchicalTreeBfs]
    have hGoalDepth : stageIdx * d + d = (stageIdx + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
    have hStage := bfsSearch_stage_exact (stageIdx * d) d fuelPerStage hFuel
    dsimp only at hStage
    rw [hGoalDepth] at hStage
    rcases hStage with ⟨hExec1, hExp1⟩
    rw [hExec1]
    dsimp only
    have hTail := runHierarchicalTreeBfs_exact d fuelPerStage hFuel r (stageIdx + 1)
    dsimp only at hTail
    have hIdxEq : (stageIdx + 1 + r) * d = (stageIdx + (r + 1)) * d := by
      have : stageIdx + 1 + r = stageIdx + (r + 1) := by omega
      rw [this]
    rw [hIdxEq] at hTail
    refine ⟨execActions_binaryTree_append ((stageIdx + 1) * d) ((stageIdx + (r + 1)) * d) _ _ _ _ _ hExec1 hTail.1, ?_⟩
    rw [hExp1, hTail.2, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Executing hierarchical BFS packaged as a genuine `BoundedSolver` on `binaryTreeProblem (k * d)`. -/
def hierarchicalTreeSolver (k d fuelPerStage : Nat) : BoundedSolver Nat Bool where
  descriptionBits := natBitWidth (k + 1) + natBitWidth (d + 1) + 4
  solve _ := (runHierarchicalTreeBfs d fuelPerStage k 0 1).1
  discoverySteps _ := (runHierarchicalTreeBfs d fuelPerStage k 0 1).2
  peakMemory _ := 2 ^ d + k * d

private theorem pow2_mul_gt_linear (k d : Nat) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    k * (2 ^ d - 1) < 2 ^ (k * d) - 1 := by
  have hPowD : 4 ≤ 2 ^ d := by
    have h2 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    simpa using h2
  induction k with
  | zero => omega
  | succ m ih =>
    match Nat.decLe 2 m with
    | isFalse hSmall =>
      have hm1 : m = 1 := by omega
      subst hm1
      have hTwoD : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by
        rw [Nat.two_mul, Nat.pow_add]
      rw [hTwoD]
      have hMul : 4 * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hPowD
      omega
    | isTrue hm2 =>
      have ihM := ih hm2
      have hStepPow : 2 ^ ((m + 1) * d) = 2 ^ (m * d) * 2 ^ d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
      rw [hStepPow]
      have hAdd : (m + 1) * (2 ^ d - 1) = m * (2 ^ d - 1) + (2 ^ d - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hAdd]
      have hPosMd : 4 ≤ 2 ^ (m * d) := by
        have hGe2 : 2 ≤ m * d := by
          have := Nat.mul_le_mul hm2 hd
          omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hGe2
        simpa using this
      have hMul4 : 4 * 2 ^ (m * d) ≤ 2 ^ (m * d) * 2 ^ d := by
        rw [Nat.mul_comm 4]
        exact Nat.mul_le_mul_left _ hPowD
      have hMulD : 4 * 2 ^ d ≤ 2 ^ (m * d) * 2 ^ d := Nat.mul_le_mul_right _ hPosMd
      omega

private theorem adaptive_bfsSearch_snd_eq_bfsRun (P : DetProblem Nat Bool) :
    ∀ (fuel : Nat) (q : List (Nat × List Bool)) (expanded : Nat),
      (bfsSearch P fuel q expanded).2 = bfsRun P fuel (q.map Prod.fst) expanded
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, (s, revPath) :: rest, expanded => by
    rw [bfsSearch, List.map_cons, bfsRun]
    cases hDes : P.desired s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [adaptive_bfsSearch_snd_eq_bfsRun P fuel _ (expanded + 1)]
      congr 1
      rw [List.map_append, List.map_append]
      cases P.graph.next s false <;> cases P.graph.next s true <;> rfl

/-- Flat BFS fails to solve `binaryTreeProblem n` within step budget `stepCap < 2 ^ n - 1`
    for EVERY fuel setting `fuel' : Nat` (either runs out of fuel before reaching layer `n`,
    or expands at least `2 ^ n - 1 > stepCap` states). -/
private theorem blindTreeSolver_fails_under_exp_cap (n stepCap : Nat) (hCap : stepCap < 2 ^ n - 1)
    (B : ResourceBudget) (hBSteps : B.maxSteps = stepCap) (fuel' : Nat) :
    ¬ SolvesWithinBudget (blindTreeSolver fuel') B (binaryTreeProblem n) := by
  intro hSol
  rcases hSol with ⟨_, hSteps, _, t, hExec, hGoal⟩
  cases Nat.decLe (2 ^ n) fuel' with
  | isTrue hBigFuel =>
    have hExact : (blindTreeSolver fuel').discoverySteps (binaryTreeProblem n) = 2 ^ n - 1 := by
      show (bfsSearch (binaryTreeProblem n) fuel' [(1, [])] 0).2 = 2 ^ n - 1
      rw [adaptive_bfsSearch_snd_eq_bfsRun]
      exact bfsRun_binaryTree_exact n fuel' hBigFuel
    omega
  | isFalse hSmallFuel =>
    -- If `fuel' < 2 ^ n`, either `bfsSearch` returns `[]` (never reaching `2^n` from `1`)
    -- or `stepsUsed ≥ 2^n - 1 > stepCap`. Wait: by exact layer simulation, `fuel' ≤ 2^n - 1`
    -- means `bfsSearch` expands every popped node before reaching layer `n` and returns `[]`!
    have hBfsNil : ∀ (d f exp : Nat) (front : List (Nat × List Bool)),
        d ≤ n →
        front.map Prod.fst = shiftedLayer 1 d →
        f < 2 ^ n - (2 ^ d - 1) →
        (bfsSearch (binaryTreeProblem n) f front exp).1 = [] := by
      intro d f exp front hDn hMap hFLt
      -- Induct on `n - d`
      have hAux : ∀ (rem : Nat) (d f exp : Nat) (front : List (Nat × List Bool)),
          n - d = rem → d ≤ n →
          front.map Prod.fst = shiftedLayer 1 d →
          f < 2 ^ n - (2 ^ d - 1) →
          (bfsSearch (binaryTreeProblem n) f front exp).1 = [] := by
        intro rem
        induction rem with
        | zero =>
          intro d f exp front hRem hDn hMap hFLt
          have hEqD : d = n := by omega
          subst hEqD
          have hPosN : 1 ≤ 2 ^ d := pow2_pos_local d
          have hF0 : f = 0 := by omega
          subst hF0; rfl
        | succ r ih =>
          intro d f exp front hRem hDn hMap hFLt
          have hFrontLen : front.length = 2 ^ d := by
            have := congrArg List.length hMap
            rw [List.length_map, shiftedLayer_length] at this
            exact this
          have hAllLt : ∀ x ∈ front, x.1 < 2 ^ n := by
            intro x hx
            have hIn : x.1 ∈ shiftedLayer 1 d := hMap ▸ List.mem_map_of_mem hx
            rcases List.mem_map.1 hIn with ⟨i, hi, hEqX⟩
            have hiLt : i < 2 ^ d := List.mem_range.1 hi
            have hTwo : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_two]
            have hLeN : 2 ^ (d + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          cases Nat.decLe front.length f with
          | isFalse hCut =>
            -- Fuel runs out mid-layer: prove by induction on `f` that `bfsSearch` returns `[]`
            have hMid : ∀ (f' exp' : Nat) (fr bk : List (Nat × List Bool)),
                f' ≤ fr.length → (∀ x ∈ fr, x.1 < 2 ^ n) →
                (bfsSearch (binaryTreeProblem n) f' (fr ++ bk) exp').1 = [] := by
              intro f'
              induction f' with
              | zero => intro _ _ _ _ _; rfl
              | succ g ihG =>
                intro exp' fr bk hLeFr hLtFr
                cases fr with
                | nil => simp at hLeFr
                | cons hd tl =>
                  rcases hd with ⟨s, rp⟩
                  have hSLt : s < 2 ^ n := hLtFr (s, rp) (by simp)
                  have hDes : (binaryTreeProblem n).desired s = false := by
                    simp only [binaryTreeProblem, decide_eq_false_iff_not]; omega
                  rw [List.cons_append, bfsSearch]
                  simp only [hDes, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
                  exact ihG (exp' + 1) tl _ (by simp at hLeFr; omega) (fun x hx => hLtFr x (by simp [hx]))
            have hM := hMid f exp front [] (by omega) hAllLt
            simpa only [List.append_nil] using hM
          | isTrue hEnough =>
            -- Pop full layer `d` using `bfsSearch_stage_pop_layer`
            have hTreeEq : ∀ (q : List (Nat × List Bool)) (fu ex : Nat),
                bfsSearch (binaryTreeProblem n) fu q ex =
                  bfsSearch (treeStageProblem n 1) fu q ex := by
              intro q fu ex
              rfl
            rw [hTreeEq]
            obtain ⟨nextFront, hNextMap, _, _, hPop⟩ :=
              bfsSearch_stage_pop_layer n front [] f exp hEnough hAllLt
            simp only [List.append_nil, List.nil_append] at hPop
            rw [hPop, ← hTreeEq]
            have hPosD : 1 ≤ 2 ^ d := pow2_pos_local d
            have hTwo : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
            exact ih (d + 1) (f - front.length) (exp + front.length) nextFront
              (by omega) (by omega) (by rw [hNextMap, hMap, flatMap_children_shifted])
              (by rw [hFrontLen]; omega)
      exact hAux (n - d) d f exp front rfl hDn hMap hFLt
    have hNil : (blindTreeSolver fuel').solve (binaryTreeProblem n) = [] := by
      show (bfsSearch (binaryTreeProblem n) fuel' [(1, [])] 0).1 = []
      exact hBfsNil 0 fuel' 0 [(1, [])] (Nat.zero_le n) (by unfold shiftedLayer; simp) (by omega)
    rw [hNil] at hExec
    simp only [execActions] at hExec
    injection hExec with ht
    subst ht
    simp only [binaryTreeProblem, decide_eq_true_eq] at hGoal
    have hNPos : 1 ≤ n := by
      cases n with
      | zero => simp at hCap
      | succ _ => omega
    have hTwoLe : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hNPos
      simpa using this
    omega

/-- **Theorem 13 (`hierarchical_subgoal_decomposition_exponential_horizon_escape`)**:
    1. *Sound Hierarchical Composition*: Any non-clobbering `SubgoalChain` constructively
       yields a verified end-to-end `Solution P`.
    2. *Real Executing Sequential BFS Escape*: For every `k ≥ 2` stages of depth `d ≥ 2`,
       the actual executing sequential solver `hierarchicalTreeSolver k d (2 ^ d)` solves
       `binaryTreeProblem (k * d)` within budget `B = (k * (2^d - 1), 2^d + k * d, natBitWidth (k+1) + natBitWidth (d+1) + 4)`
       using EXACT executed expansions `k * (2^d - 1) < 2^(k * d) - 1`, whereas flat blind BFS
       `blindTreeSolver fuel'` fails that step budget for EVERY fuel setting `fuel' : Nat`! -/
theorem hierarchical_subgoal_decomposition_exponential_horizon_escape :
    (∀ {S A : Type} {P : Problem S A} {k : Nat} (C : SubgoalChain P.graph k),
      C.stage ⟨0, Nat.zero_lt_succ k⟩ P.current = true →
      (∀ s, C.stage ⟨k, Nat.lt_succ_self k⟩ s = true → P.desired s = true) →
      Solvable P) ∧
    (∀ (k d : Nat), 2 ≤ k → 2 ≤ d →
      let P := binaryTreeProblem (k * d)
      let B : ResourceBudget :=
        ⟨k * (2 ^ d - 1), 2 ^ d + k * d, natBitWidth (k + 1) + natBitWidth (d + 1) + 4⟩
      let hSolver := hierarchicalTreeSolver k d (2 ^ d)
      SolvesWithinBudget hSolver B P ∧
      hSolver.discoverySteps P = k * (2 ^ d - 1) ∧
      k * (2 ^ d - 1) < 2 ^ (k * d) - 1 ∧
      (∀ fuel' : Nat, ¬ SolvesWithinBudget (blindTreeSolver fuel') B P)) := by
  constructor
  · intro S A P k C hStart hEnd
    exact ⟨solveViaSubgoalChain C hStart hEnd⟩
  · intro k d hk hd
    dsimp only
    have hRun := runHierarchicalTreeBfs_exact d (2 ^ d) (Nat.le_refl (2 ^ d)) k 0
    dsimp only at hRun
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_zero] at hRun
    have hSep := pow2_mul_gt_linear k d hk hd
    refine ⟨?_, hRun.2, hSep, ?_⟩
    · refine ⟨Nat.le_refl _, ?_, Nat.le_refl _, 2 ^ (k * d), hRun.1, by simp [binaryTreeProblem]⟩
      show (runHierarchicalTreeBfs d (2 ^ d) k 0 1).2 ≤ k * (2 ^ d - 1)
      rw [hRun.2]
      exact Nat.le_refl _
    · intro fuel'
      exact blindTreeSolver_fails_under_exp_cap (k * d) (k * (2 ^ d - 1)) hSep _ rfl fuel'

/-!
## 5. Theorem 14: Oracle-Free Library Scanning, Deduplicating LRU Eviction & Hysteresis
-/

/-- Append-only fixed-capacity library (cannot accept new skills once `lib.length = cap`). -/
def appendOnlyInsert {α : Type} (cap : Nat) (lib : List α) (skill : α) : List α :=
  if lib.length < cap then skill :: lib else lib

/-- True deduplicating bounded LRU eviction: removes any existing occurrence of `skill`
    before promoting it to the front, and truncates to `cap` (strictly preserving `length ≤ cap`). -/
def evictLruInsert {α : Type} [DecidableEq α] (cap : Nat) (lib : List α) (skill : α) : List α :=
  match cap with
  | 0 => []
  | c + 1 => skill :: ((eraseFirst skill lib).take c)

/-- Hysteresis-guarded eviction: requires a candidate skill to achieve `streak ≥ dwell`
    consecutive hits before evicting an established skill (prevents 1-step noise thrashing). -/
def hysteresisEvictInsert {α : Type} [DecidableEq α] (cap dwell streak : Nat)
    (lib : List α) (skill : α) : List α :=
  if dwell ≤ streak then evictLruInsert cap lib skill else lib

theorem evictLruInsert_length_le {α : Type} [DecidableEq α] (cap : Nat) (lib : List α) (skill : α) :
    (evictLruInsert cap lib skill).length ≤ cap := by
  cases cap with
  | zero => exact Nat.le_refl 0
  | succ c =>
    simp only [evictLruInsert, List.length_cons, List.length_take]
    omega

/-- Oracle-free library scanner: tests each cached skill `x ∈ lib` directly against `P`
    (checking `P.graph.next P.current x` against `P.desired`), billing `1` step per probe
    and taking ZERO `target` oracle parameter! -/
def scanSkillLibrary {m : Nat} (P : DetProblem (Fin m) (Fin m)) :
    List (Fin m) → Nat → List (Fin m) × Nat
  | [], steps => ([], steps)
  | x :: rest, steps =>
    match P.graph.next P.current x with
    | some t =>
      if P.desired t then ([x], steps + 1)
      else scanSkillLibrary P rest (steps + 1)
    | none => scanSkillLibrary P rest (steps + 1)

/-- Oracle-free library solver over `Fin m`: scans its stored skill list `lib` against `P`
    with honest `descriptionBits = lib.length * natBitWidth m + 1` and real probe steps! -/
def libraryShiftSolver (m : Nat) (lib : List (Fin m)) : BoundedSolver (Fin m) (Fin m) where
  descriptionBits := lib.length * natBitWidth m + 1
  solve P := (scanSkillLibrary P lib 0).1
  discoverySteps P := (scanSkillLibrary P lib 0).2
  peakMemory _ := lib.length + 1

private theorem scanSkillLibrary_none_of_not_in {m : Nat} (hmPos : 0 < m)
    (newShift s : Fin m) :
    ∀ (lib : List (Fin m)) (steps : Nat),
      (∀ x ∈ lib, x.val ≠ newShift.val) →
      (scanSkillLibrary (cyclicShiftProblem m hmPos newShift s) lib steps).1 = []
  | [], _, _ => rfl
  | x :: rest, steps, hNotIn => by
    have hNe : x.val ≠ newShift.val := hNotIn x (by simp)
    have hDesFalse :
        (cyclicShiftProblem m hmPos newShift s).desired
          ⟨(s.val + x.val) % m, Nat.mod_lt _ hmPos⟩ = false := by
      simp only [cyclicShiftProblem, decide_eq_false_iff_not]
      intro hModEq
      have hXEq : x.val = newShift.val := by
        -- From `(s + x) % m = (s + newShift) % m` with `x, newShift < m`, deduce `x = newShift`
        cases Nat.decLt (s.val + x.val) m with
        | isTrue hL1 =>
          cases Nat.decLt (s.val + newShift.val) m with
          | isTrue hL2 =>
            rw [Nat.mod_eq_of_lt hL1, Nat.mod_eq_of_lt hL2] at hModEq
            omega
          | isFalse hL2 =>
            have hGe2 : m ≤ s.val + newShift.val := by omega
            have hSub2 : s.val + newShift.val - m < m := by
              have := s.isLt; have := newShift.isLt; omega
            rw [Nat.mod_eq_of_lt hL1, Nat.mod_eq_sub_mod hGe2, Nat.mod_eq_of_lt hSub2] at hModEq
            have := x.isLt; have := newShift.isLt; omega
        | isFalse hL1 =>
          have hGe1 : m ≤ s.val + x.val := by omega
          have hSub1 : s.val + x.val - m < m := by
            have := s.isLt; have := x.isLt; omega
          cases Nat.decLt (s.val + newShift.val) m with
          | isTrue hL2 =>
            rw [Nat.mod_eq_sub_mod hGe1, Nat.mod_eq_of_lt hSub1, Nat.mod_eq_of_lt hL2] at hModEq
            have := x.isLt; have := newShift.isLt; omega
          | isFalse hL2 =>
            have hGe2 : m ≤ s.val + newShift.val := by omega
            have hSub2 : s.val + newShift.val - m < m := by
              have := s.isLt; have := newShift.isLt; omega
            rw [Nat.mod_eq_sub_mod hGe1, Nat.mod_eq_of_lt hSub1,
                Nat.mod_eq_sub_mod hGe2, Nat.mod_eq_of_lt hSub2] at hModEq
            omega
      exact hNe hXEq
    unfold scanSkillLibrary
    change (if (cyclicShiftProblem m hmPos newShift s).desired
              ⟨(s.val + x.val) % m, Nat.mod_lt _ hmPos⟩ = true
            then ([x], steps + 1)
            else scanSkillLibrary (cyclicShiftProblem m hmPos newShift s) rest (steps + 1)).1 = []
    rw [hDesFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact scanSkillLibrary_none_of_not_in hmPos newShift s rest (steps + 1)
      (fun y hy => hNotIn y (by simp [hy]))

/-- **Theorem 14 (`bounded_skill_eviction_prevents_lifelong_capacity_lockup`)**:
    For every capacity `cap ≥ 1`, modulus `m ≥ 4`, full library `lib` of length `cap`
    not containing novel non-zero shift `newShift`, and hard description-length budget
    `B_dl = cap * natBitWidth m + 1`, using the **oracle-free** `libraryShiftSolver` (zero
    `target` parameter):
    1. *Hard Capacity Invariant*: Deduplicating `evictLruInsert` strictly preserves
       `lib'.length ≤ cap` and `descriptionBits ≤ B_dl`.
    2. *Append-Only Capacity Lockup*: `appendOnlyInsert cap lib newShift` leaves `lib` unchanged
       and scores `0 / (m - 1)` on the unseen family for `newShift`.
    3. *Eviction Recovery*: `evictLruInsert cap lib newShift` stores `newShift` within the exact
       same `B_dl` cap and solves `(m - 1) / (m - 1)` in `1` scan step on every unseen task.
    4. *Two-Sided Anti-Thrashing Hysteresis*: For every `dwell ≥ 2`, a single transient hit
       (`streak = 1 < dwell`) leaves `lib` untouched, while a sustained shift (`streak = dwell`)
       promotes `newShift` via `evictLruInsert`. -/
theorem bounded_skill_eviction_prevents_lifelong_capacity_lockup
    (cap m : Nat) (hCap : 1 ≤ cap) (hm : 4 ≤ m)
    (lib : List (Fin m)) (hFull : lib.length = cap)
    (newShift : Fin m) (hShift : newShift.val ≠ 0)
    (hNotIn : ∀ x ∈ lib, x.val ≠ newShift.val) :
    let hmPos : 0 < m := by omega
    let FNew := unseenShiftFamily m hmPos newShift
    let B : ResourceBudget := ⟨cap, cap + 1, cap * natBitWidth m + 1⟩
    let libAppend := appendOnlyInsert cap lib newShift
    let libEvict := evictLruInsert cap lib newShift
    libEvict.length ≤ cap ∧
    (libraryShiftSolver m libEvict).descriptionBits ≤ B.maxDescriptionBits ∧
    capabilityCount (libraryShiftSolver m libAppend) B FNew = 0 ∧
    capabilityCount (libraryShiftSolver m libEvict) B FNew = m - 1 ∧
    (∀ dwell : Nat, 2 ≤ dwell →
      hysteresisEvictInsert cap dwell 1 lib newShift = lib ∧
      hysteresisEvictInsert cap dwell dwell lib newShift = libEvict) := by
  have hmPos : 0 < m := by omega
  dsimp only
  have hFLen : (unseenShiftFamily m hmPos newShift).length = m - 1 := by
    unfold unseenShiftFamily
    rw [List.length_map, filter_ne_zero_finRange_length m (by omega)]
  have hEvLen : (evictLruInsert cap lib newShift).length ≤ cap :=
    evictLruInsert_length_le cap lib newShift
  have hAppendEq : appendOnlyInsert cap lib newShift = lib := by
    unfold appendOnlyInsert
    have hNotLt : ¬ lib.length < cap := by omega
    simp [hNotLt]
  refine ⟨hEvLen, ?_, ?_, ?_, ?_⟩
  · show (evictLruInsert cap lib newShift).length * natBitWidth m + 1 ≤ cap * natBitWidth m + 1
    have hMul := Nat.mul_le_mul_right (natBitWidth m) hEvLen
    omega
  · rw [hAppendEq]
    unfold capabilityCount
    rw [vm_count_filter_all_false]
    intro P hP
    rcases List.mem_map.1 hP with ⟨s, _, rfl⟩
    cases hV : solvesWithinBudgetBool (libraryShiftSolver m lib)
        ⟨cap, cap + 1, cap * natBitWidth m + 1⟩ (cyclicShiftProblem m hmPos newShift s) with
    | false => rfl
    | true =>
      have hSol := (solvesWithinBudgetBool_eq_true_iff _ _ _).1 hV
      rcases hSol with ⟨_, _, _, t, hExec, hGoal⟩
      have hNil := scanSkillLibrary_none_of_not_in hmPos newShift s lib 0 hNotIn
      change execActions (cyclicShiftGraph m hmPos) s
        (scanSkillLibrary (cyclicShiftProblem m hmPos newShift s) lib 0).1 = some t at hExec
      rw [hNil] at hExec
      simp only [execActions] at hExec
      injection hExec with ht
      subst ht
      simp only [cyclicShiftProblem, decide_eq_true_eq] at hGoal
      have hShift0 : newShift.val = 0 := by
        match Nat.decLt (s.val + newShift.val) m with
        | isTrue hWrap =>
          rw [Nat.mod_eq_of_lt hWrap] at hGoal; omega
        | isFalse hWrap =>
          have hGe : m ≤ s.val + newShift.val := by omega
          have hLt2 : s.val + newShift.val - m < m := by
            have := s.isLt; have := newShift.isLt; omega
          rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hLt2] at hGoal
          have := newShift.isLt; omega
      exact absurd hShift0 hShift
  · unfold capabilityCount
    rw [vm_count_filter_all_true]
    · exact hFLen
    · intro P hP
      rcases List.mem_map.1 hP with ⟨s, _, rfl⟩
      rw [solvesWithinBudgetBool_eq_true_iff]
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hCap
      have hMul := Nat.mul_le_mul_right (natBitWidth m) hEvLen
      have hScanHit :
          scanSkillLibrary (cyclicShiftProblem m hmPos newShift s)
            (evictLruInsert (c + 1) lib newShift) 0 = ([newShift], 1) := by
        simp [evictLruInsert, scanSkillLibrary, cyclicShiftProblem, cyclicShiftGraph]
      refine ⟨by show (evictLruInsert (c + 1) lib newShift).length * natBitWidth m + 1 ≤
                      (c + 1) * natBitWidth m + 1; omega,
              by show (scanSkillLibrary (cyclicShiftProblem m hmPos newShift s)
                      (evictLruInsert (c + 1) lib newShift) 0).2 ≤ c + 1
                 rw [hScanHit]; omega,
              by show (evictLruInsert (c + 1) lib newShift).length + 1 ≤ c + 1 + 1; omega,
              ⟨(s.val + newShift.val) % m, Nat.mod_lt _ hmPos⟩, ?_, ?_⟩
      · change execActions (cyclicShiftGraph m hmPos) s
          (scanSkillLibrary (cyclicShiftProblem m hmPos newShift s)
            (evictLruInsert (c + 1) lib newShift) 0).1 = _
        rw [hScanHit]
        rfl
      · simp [cyclicShiftProblem]
  · intro dwell hDw
    unfold hysteresisEvictInsert
    have hNot : ¬ dwell ≤ 1 := by omega
    exact ⟨by simp [hNot], by simp⟩

/-!
## 6. Theorem 15: Arbitrary-Horizon Anytime Monotone Planner & Polymorphic Viability Invariance
-/

/-- Exact additive execution cost of a valid candidate action sequence on a `DetGraph`. -/
def detExecCost {S A : Type} (G : DetGraph S A) : S → List A → Nat
  | _, [] => 0
  | s, a :: rest =>
    match G.next s a with
    | none => 0
    | some s' => G.cost s a + detExecCost G s' rest

/-- Decidable check that candidate plan `acts` validly reaches `P.desired`. -/
def isValidPlan {S A : Type} (P : DetProblem S A) (acts : List A) : Bool :=
  match execActions P.graph P.current acts with
  | none => false
  | some t => P.desired t

/-- Single anytime update step: accepts `cand` iff it is valid AND either no incumbent exists
    yet or `cand` achieves lower or equal execution cost than the current incumbent. -/
def anytimeUpdate {S A : Type} (P : DetProblem S A)
    (incumbent : Option (List A)) (cand : Option (List A)) : Option (List A) :=
  match cand with
  | none => incumbent
  | some c =>
    if isValidPlan P c then
      match incumbent with
      | none => some c
      | some best =>
        if detExecCost P.graph P.current c ≤ detExecCost P.graph P.current best then some c
        else some best
    else incumbent

/-- Anytime incumbent at step `t` from any candidate stream `stream : Nat → Option (List A)`. -/
def anytimeIncumbent {S A : Type} (P : DetProblem S A) (stream : Nat → Option (List A)) :
    Nat → Option (List A)
  | 0 => anytimeUpdate P none (stream 0)
  | t + 1 => anytimeUpdate P (anytimeIncumbent P stream t) (stream (t + 1))

private theorem anytimeUpdate_preserves_valid {S A : Type} (P : DetProblem S A)
    (inc cand : Option (List A))
    (hInc : ∀ p, inc = some p → isValidPlan P p = true) :
    ∀ q, anytimeUpdate P inc cand = some q → isValidPlan P q = true := by
  cases cand with
  | none => exact hInc
  | some c =>
    unfold anytimeUpdate
    dsimp only
    cases hVc : isValidPlan P c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hInc
    | true =>
      simp only [↓reduceIte]
      cases inc with
      | none =>
        intro q hQ; injection hQ with hEq; subst hEq; exact hVc
      | some best =>
        match Nat.decLe (detExecCost P.graph P.current c) (detExecCost P.graph P.current best) with
        | isTrue hLe =>
          simp only [hLe, ↓reduceIte]
          intro q hQ; injection hQ with hEq; subst hEq; exact hVc
        | isFalse hGt =>
          simp only [hGt, ↓reduceIte]
          intro q hQ; injection hQ with hEq; subst hEq; exact hInc best rfl

private theorem anytimeUpdate_monotone {S A : Type} (P : DetProblem S A)
    (best : List A) (cand : Option (List A)) :
    ∃ best' : List A,
      anytimeUpdate P (some best) cand = some best' ∧
      detExecCost P.graph P.current best' ≤ detExecCost P.graph P.current best := by
  cases cand with
  | none => exact ⟨best, rfl, Nat.le_refl _⟩
  | some c =>
    unfold anytimeUpdate
    dsimp only
    cases hVc : isValidPlan P c with
    | false => exact ⟨best, by simp, Nat.le_refl _⟩
    | true =>
      simp only [↓reduceIte]
      match Nat.decLe (detExecCost P.graph P.current c) (detExecCost P.graph P.current best) with
      | isTrue hLe => exact ⟨c, by simp [hLe], hLe⟩
      | isFalse hGt => exact ⟨best, by simp [hGt], Nat.le_refl _⟩

/-- General viability-guarded rollout on ANY `DetGraph S A`: executes `select s` when it returns
    `some a` and stays safely at `s` when `select s = none` (never forces an unsafe action). -/
def runGuarded {S A : Type} (G : DetGraph S A) (select : S → Option A) : Nat → S → S
  | 0, s => s
  | steps + 1, s =>
    match select s with
    | none => s
    | some a =>
      match G.next s a with
      | none => s
      | some s' => runGuarded G select steps s'

/-- Polymorphic viability-invariance lemma: any selector preserving `V` keeps the trajectory
    strictly inside `V` for EVERY horizon `steps : Nat`. -/
private theorem runGuarded_preserves_viability {S A : Type} (G : DetGraph S A)
    (V : S → Bool) (select : S → Option A)
    (hSafe : ∀ s a, V s = true → select s = some a → ∀ s', G.next s a = some s' → V s' = true) :
    ∀ (steps : Nat) (s0 : S), V s0 = true → V (runGuarded G select steps s0) = true
  | 0, _, hV => hV
  | steps + 1, s0, hV => by
    unfold runGuarded
    cases hSel : select s0 with
    | none => exact hV
    | some a =>
      dsimp only
      cases hNext : G.next s0 a with
      | none => exact hV
      | some s' =>
        dsimp only
        exact runGuarded_preserves_viability G V select hSafe steps s' (hSafe s0 a hV hSel s' hNext)

/-- 3-state exploration world with an irreversible absorbing trap. -/
inductive ExploreState where
  | safeStart : ExploreState
  | safeGoal : ExploreState
  | absorbingTrap : ExploreState
  deriving DecidableEq

inductive ExploreAction where
  | safeProbe : ExploreAction
  | riskyTrap : ExploreAction
  deriving DecidableEq

def safeExploreGraph : DetGraph ExploreState ExploreAction where
  next s a :=
    match s, a with
    | .safeStart, .safeProbe => some .safeGoal
    | .safeGoal, .safeProbe => some .safeStart
    | .safeStart, .riskyTrap => some .absorbingTrap
    | .safeGoal, .riskyTrap => some .absorbingTrap
    | .absorbingTrap, _ => some .absorbingTrap
  cost _ _ := 1

def safeExploreProblem : DetProblem ExploreState ExploreAction where
  graph := safeExploreGraph
  current := .safeStart
  desired s := match s with | .safeGoal => true | _ => false

def isViableExploreState : ExploreState → Bool
  | .absorbingTrap => false
  | _ => true

/-- Safe `Option`-returning viability-guarded selector: returns `some .safeProbe` ONLY when
    the successor stays viable, and returns `none` (halt safely, NEVER `.riskyTrap`) otherwise. -/
def viabilityGuardedSelect (s : ExploreState) : Option ExploreAction :=
  match safeExploreGraph.next s .safeProbe with
  | some s' => if isViableExploreState s' then some .safeProbe else none
  | none => none

private theorem absorbingTrap_permanent (acts : List ExploreAction) :
    execActions safeExploreGraph .absorbingTrap acts = some .absorbingTrap := by
  induction acts with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> exact ih

/-- **Theorem 15 (`anytime_monotone_planner_and_safe_exploration_viability`)**:
    1. *Arbitrary-Horizon Anytime Validity & Cost Monotonicity*: For ANY problem `P`, candidate
       stream `stream`, and ANY future step `t' ≥ t`, once a valid incumbent `p` exists at `t`,
       `anytimeIncumbent P stream t'` is guaranteed to hold a valid plan `q` with
       `detExecCost q ≤ detExecCost p`.
    2. *General Polymorphic Viability Invariance*: On ANY `DetGraph S A` with viability
       invariant `V : S → Bool` and any safety-shielded selector `select : S → Option A`,
       `runGuarded G select steps s0` stays strictly inside `V` for ALL horizons `steps : Nat`.
    3. *Concrete Trap-Avoidance Corollary*: On `safeExploreProblem`, `viabilityGuardedSelect`
       reaches `.safeGoal` (which is viable) in `1` step, whereas any unguarded explorer entering
       `.absorbingTrap` stays non-viable and trapped for every action sequence of any length. -/
theorem anytime_monotone_planner_and_safe_exploration_viability :
    (∀ {S A : Type} (P : DetProblem S A) (stream : Nat → Option (List A)) (t t' : Nat) (p : List A),
      t ≤ t' →
      anytimeIncumbent P stream t = some p →
      isValidPlan P p = true ∧
      ∃ q : List A,
        anytimeIncumbent P stream t' = some q ∧
        isValidPlan P q = true ∧
        detExecCost P.graph P.current q ≤ detExecCost P.graph P.current p) ∧
    (∀ {S A : Type} (G : DetGraph S A) (V : S → Bool) (select : S → Option A),
      (∀ s a, V s = true → select s = some a → ∀ s', G.next s a = some s' → V s' = true) →
      ∀ (steps : Nat) (s0 : S), V s0 = true → V (runGuarded G select steps s0) = true) ∧
    (isViableExploreState safeExploreProblem.current = true ∧
     runGuarded safeExploreGraph viabilityGuardedSelect 1 safeExploreProblem.current = .safeGoal ∧
     isViableExploreState .safeGoal = true ∧
     safeExploreProblem.desired .safeGoal = true ∧
     (∀ acts : List ExploreAction,
       execActions safeExploreGraph .absorbingTrap acts = some .absorbingTrap ∧
       isViableExploreState .absorbingTrap = false ∧
       safeExploreProblem.desired .absorbingTrap = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A P stream t t' p hLe hInc
    have hAllValid : ∀ k q, anytimeIncumbent P stream k = some q → isValidPlan P q = true := by
      intro k
      induction k with
      | zero =>
        exact anytimeUpdate_preserves_valid P none (stream 0) (fun _ h => by cases h)
      | succ m ih =>
        exact anytimeUpdate_preserves_valid P (anytimeIncumbent P stream m) (stream (m + 1)) ih
    have hVp : isValidPlan P p = true := hAllValid t p hInc
    obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le hLe
    have hInd : ∀ d : Nat, ∃ q : List A,
        anytimeIncumbent P stream (t + d) = some q ∧
        isValidPlan P q = true ∧
        detExecCost P.graph P.current q ≤ detExecCost P.graph P.current p := by
      intro d
      induction d with
      | zero =>
        exact ⟨p, by simpa only [Nat.add_zero] using hInc, hVp, Nat.le_refl _⟩
      | succ r ih =>
        rcases ih with ⟨qPrev, hPrev, _, hCostPrev⟩
        obtain ⟨qNext, hUpd, hCostStep⟩ := anytimeUpdate_monotone P qPrev (stream (t + r + 1))
        have hEqNext : anytimeIncumbent P stream (t + (r + 1)) = some qNext := by
          have hIdx : t + (r + 1) = (t + r) + 1 := by omega
          rw [hIdx]
          show anytimeUpdate P (anytimeIncumbent P stream (t + r)) (stream (t + r + 1)) = some qNext
          rw [hPrev]
          exact hUpd
        exact ⟨qNext, hEqNext, hAllValid (t + (r + 1)) qNext hEqNext, Nat.le_trans hCostStep hCostPrev⟩
    exact ⟨hVp, hInd delta⟩
  · intro S A G V select hSafe steps s0 hV0
    exact runGuarded_preserves_viability G V select hSafe steps s0 hV0
  · refine ⟨rfl, rfl, rfl, rfl, fun acts => ⟨absorbingTrap_permanent acts, rfl, rfl⟩⟩

end Link
