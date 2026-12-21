import Link.RecursiveSelfSpecialization

/-!
# Link.UntrustedProposerFirewall: Sealed Verification, Monotone Holdout Promotion, Joint Oracle Budget Collapse, and Fail-Closed Persistence

This module formalizes wrapping any untrusted, drifting, or adversarial proposal source
(such as an LLM or heuristic generator) behind Link's deterministic sealed verifier,
step-by-step viability guard, monotone sealed holdout promotion ladder, joint
oracle-call/token/local-step budget model, content-addressed persistent skill envelope,
and live world-shift cache eviction.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero
classical choice, and zero custom postulates.

Scope:
- Defines step-by-step viability verification `isViablePlan` and combined sealed gate
  `isSafeValidPlan`, proving that every accepted plan executes deterministically from a
  viable start state through viable states at every prefix `k ≤ plan.length` to a
  coupled viable desired goal state (`P.desired s' = true`), paired with a concrete
  3-state intermediate-hazard control (`bridgeHazardProblem`) whose start and goal are
  viable while its intermediate state is non-viable (`isValidPlan = true`,
  `isSafeValidPlan = false`, `firstAdmittedProposal = none`).
- Defines deterministic proposal screening `screenProposal` and `firstAdmittedProposal`
  over arbitrary untrusted candidate lists `List (List A)` with `.atom`-tagged flat bit
  budget `flatBits actionBits cand.length ≤ maxBits`.
- Defines sealed holdout capability `libraryCapability`, 1-bit strict-lift promotion
  `promoteIfMonotone`, and multi-round loop `runFirewallRounds` against any arbitrary
  proposer function `proposer : Nat → List (List A)`, proving:
  - monotone capability across every round `t1 ≤ t2`,
  - zero-promotion hallucination immunity when all proposed plans fail `isSafeValidPlan`
    on the sealed holdout suite, and
  - a non-vacuous positive promotion witness where capability lifts strictly from `0` to `1`.
- Defines exact integer `JointCostWeights`, `rawProposerTotalCost`, `cachedFirewallTotalCost`,
  and live sequential batch dispatch `dispatchVerifiedOrPropose` / `dispatchBatchWithProposer`,
  proving strict oracle-call and joint-budget collapse (`1 < N` and
  `cachedFirewallTotalCost < rawProposerTotalCost`) for every `N ≥ 2` and positive
  oracle/token weight, together with a concrete `N`-copy batch dispatch witness where
  Task 1 rejects an explicitly non-viable leading hallucination (`regime1Plan`), promotes
  the verified plan, and Tasks `2 .. N` execute locally with `0` oracle calls
  (`solvedCount = N`, `oracleCallsUsed = 1 < N`).
- Defines pure-`Nat` deterministic polynomial content digest `skillRecordDigest`,
  `PersistentSkillEnvelope`, `saveSkillEnvelope`, and fail-closed `loadSkillEnvelope`,
  proving exact round-trip recovery for every `skills : List (List Nat)` and fail-closed
  `none` rejection on any mismatched or `+1`-tampered digest.
- Defines live world-shift eviction `dispatchWithEviction` and a concrete two-regime
  shift witness `(regime0Problem, regime1Problem)` with explicit hazard state `3`,
  proving `0`-oracle-call local hit on `regime0Problem` (`evicted = false`) and immediate
  refusal plus cache eviction on `regime1Problem` (`executed = false`, `evicted = true`,
  `cacheAfter = []`) while `regime1Problem` remains genuinely solvable by `regime1Plan`.

Does not prove:
- Cryptographic collision resistance (SHA-256 / preimage hardness) or global injectivity:
  `skillRecordDigest` is a pure-`Nat` polynomial checksum (non-injective on unbounded
  `Nat` payloads and not cryptographically collision-resistant like SHA-256), modeled for
  structural digest-mismatch fail-closure rather than cryptographic security reductions.
- Multi-skill scan or candidate-screening overhead in the aggregate cost formula:
  `cachedFirewallTotalCost` models constant-overhead single-skill reuse (exact for
  `|lib| = 1`) without charging extra local steps for screening rejected Task-1
  candidates or linearly scanning a multi-skill library (`|lib| > 1`).
- That an untrusted proposer will actually emit a valid solution within a bounded number
  of queries: completeness depends on the proposer or fallback universal search, whereas
  the firewall guarantees soundness, viability, monotonicity, and budget collapse once
  any valid candidate is proposed.
- Information-theoretic differential privacy or adaptive holdout leakage bounds beyond
  deterministic 1-bit strict-lift gating on a fixed sealed suite.
- Stochastic, continuous, or floating-point proposer distributions outside Link Theory's
  strictly discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Viable Plan Verification and Untrusted Proposal Firewall
-/

/-- Decidable step-by-step viability checker: verifies that the starting state `s`
    satisfies viability predicate `V` and every subsequent transition along `acts`
    succeeds in `G.next` and lands in a viable state. -/
def isViablePlan {S A : Type} (G : DetGraph S A) (V : S → Bool) : S → List A → Bool
  | s, [] => V s
  | s, a :: rest =>
    V s &&
    match G.next s a with
    | none => false
    | some s' => isViablePlan G V s' rest

private theorem isViablePlan_sound {S A : Type} (G : DetGraph S A) (V : S → Bool) :
    ∀ (s0 : S) (acts : List A),
      isViablePlan G V s0 acts = true →
      (∀ (k : Nat), k ≤ acts.length →
        ∃ sk : S, execActions G s0 (acts.take k) = some sk ∧ V sk = true) ∧
      (∃ s' : S, execActions G s0 acts = some s' ∧ V s0 = true ∧ V s' = true)
  | s0, [], h => by
    unfold isViablePlan at h
    refine ⟨?_, ⟨s0, rfl, h, h⟩⟩
    intro k _
    exact ⟨s0, by simp [execActions], h⟩
  | s0, a :: rest, h => by
    unfold isViablePlan at h
    have hAnd := Bool.and_eq_true_iff.1 h
    have hVs0 : V s0 = true := hAnd.1
    have hStep := hAnd.2
    cases hNext : G.next s0 a with
    | none =>
      rw [hNext] at hStep
      cases hStep
    | some s1 =>
      rw [hNext] at hStep
      rcases isViablePlan_sound G V s1 rest hStep with ⟨hPrefRest, ⟨s', hExec, _, hVs'⟩⟩
      refine ⟨?_, ⟨s', ?_, hVs0, hVs'⟩⟩
      · intro k hk
        cases k with
        | zero =>
          exact ⟨s0, rfl, hVs0⟩
        | succ j =>
          have hj : j ≤ rest.length := Nat.le_of_succ_le_succ hk
          rcases hPrefRest j hj with ⟨sk, hExecJ, hVsk⟩
          refine ⟨sk, ?_, hVsk⟩
          simp only [List.take_succ_cons, execActions, hNext]
          exact hExecJ
      · simp only [execActions, hNext]
        exact hExec

/-- Combined sealed verifier: requires both step-by-step viability under `V` and
    valid goal reachability under `P`. -/
def isSafeValidPlan {S A : Type} (P : DetProblem S A) (V : S → Bool) (acts : List A) : Bool :=
  isViablePlan P.graph V P.current acts && isValidPlan P acts

/-- Single-candidate deterministic firewall screener checking sealed safety, goal
    validity, and flat `.atom`-tagged bit budget `flatBits actionBits cand.length ≤ maxBits`. -/
def screenProposal {S A : Type} (P : DetProblem S A) (V : S → Bool)
    (actionBits maxBits : Nat) (cand : List A) : Bool :=
  isSafeValidPlan P V cand && decide (flatBits actionBits cand.length ≤ maxBits)

/-- Deterministic first-match firewall gate over an arbitrary list of untrusted
    candidate action sequences. Returns `some cand` only when `screenProposal = true`. -/
def firstAdmittedProposal {S A : Type} (P : DetProblem S A) (V : S → Bool)
    (actionBits maxBits : Nat) : List (List A) → Option (List A)
  | [] => none
  | cand :: rest =>
    if screenProposal P V actionBits maxBits cand then
      some cand
    else
      firstAdmittedProposal P V actionBits maxBits rest

private theorem screenProposal_sound {S A : Type} (P : DetProblem S A) (V : S → Bool)
    (actionBits maxBits : Nat) (plan : List A)
    (hScreen : screenProposal P V actionBits maxBits plan = true) :
    isSafeValidPlan P V plan = true ∧
    isValidPlan P plan = true ∧
    flatBits actionBits plan.length ≤ maxBits ∧
    (∀ (k : Nat), k ≤ plan.length →
      ∃ sk : S, execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true) ∧
    (∃ s' : S, execActions P.graph P.current plan = some s' ∧
      P.desired s' = true ∧ V P.current = true ∧ V s' = true) := by
  unfold screenProposal at hScreen
  have hAnd := Bool.and_eq_true_iff.1 hScreen
  have hSafe : isSafeValidPlan P V plan = true := hAnd.1
  have hBits : flatBits actionBits plan.length ≤ maxBits := of_decide_eq_true hAnd.2
  unfold isSafeValidPlan at hSafe
  have hSafeAnd := Bool.and_eq_true_iff.1 hSafe
  have hViab : isViablePlan P.graph V P.current plan = true := hSafeAnd.1
  have hValid : isValidPlan P plan = true := hSafeAnd.2
  rcases isViablePlan_sound P.graph V P.current plan hViab with
    ⟨hPrefs, ⟨s', hExec, hVStart, hVEnd⟩⟩
  have hDes : P.desired s' = true := by
    unfold isValidPlan at hValid
    rw [hExec] at hValid
    exact hValid
  exact ⟨hAnd.1, hValid, hBits, hPrefs, ⟨s', hExec, hDes, hVStart, hVEnd⟩⟩

private theorem firstAdmittedProposal_sound {S A : Type} (P : DetProblem S A) (V : S → Bool)
    (actionBits maxBits : Nat) :
    ∀ (cands : List (List A)) (plan : List A),
      firstAdmittedProposal P V actionBits maxBits cands = some plan →
      isSafeValidPlan P V plan = true ∧
      isValidPlan P plan = true ∧
      flatBits actionBits plan.length ≤ maxBits ∧
      (∀ (k : Nat), k ≤ plan.length →
        ∃ sk : S, execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true) ∧
      (∃ s' : S, execActions P.graph P.current plan = some s' ∧
        P.desired s' = true ∧ V P.current = true ∧ V s' = true)
  | [], _, h => by cases h
  | cand :: rest, plan, h => by
    unfold firstAdmittedProposal at h
    cases hScr : screenProposal P V actionBits maxBits cand with
    | true =>
      simp only [hScr, ↓reduceIte] at h
      injection h with hEq
      subst hEq
      exact screenProposal_sound P V actionBits maxBits cand hScr
    | false =>
      simp only [hScr, Bool.false_eq_true, ↓reduceIte] at h
      exact firstAdmittedProposal_sound P V actionBits maxBits rest plan h

/-- Viability predicate for the 3-state intermediate-hazard control: start (`0`) and
    goal (`2`) are viable (`true`), while intermediate state (`1`) is non-viable (`false`). -/
def bridgeHazardViable (s : Fin 3) : Bool :=
  decide (s.val ≠ 1)

/-- 3-state transition graph `0 → 1 → 2` passing strictly through intermediate hazard `1`. -/
def bridgeHazardGraph : DetGraph (Fin 3) Nat where
  next s a :=
    match s.val, a with
    | 0, 0 => some ⟨1, by decide⟩
    | 1, 0 => some ⟨2, by decide⟩
    | _, _ => none
  cost _ _ := 1

/-- Concrete 3-state intermediate-hazard problem: start `0`, desired goal `2`. -/
def bridgeHazardProblem : DetProblem (Fin 3) Nat where
  graph := bridgeHazardGraph
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 2)

/-- Hazardous 2-step plan `[0, 0]` reaching desired goal `2` through non-viable state `1`. -/
def bridgeHazardPlan : List Nat := [0, 0]

private theorem bridgeHazard_rejected_every_budget (actionBits maxBits : Nat) :
    firstAdmittedProposal bridgeHazardProblem bridgeHazardViable actionBits maxBits
      [bridgeHazardPlan] = none := by
  have hFalse :
      isSafeValidPlan bridgeHazardProblem bridgeHazardViable bridgeHazardPlan = false := by
    decide
  unfold firstAdmittedProposal screenProposal
  rw [hFalse]
  rfl

/-!
## 2. Monotone Sealed Holdout Library Update and Hallucination Immunity
-/

/-- Exact verified capability numerator of skill library `lib` on sealed holdout
    `suite` under viability predicate `V`. -/
def libraryCapability {S A : Type} (lib : SkillLibrary A) (V : S → Bool)
    (suite : List (DetProblem S A)) : Nat :=
  (suite.filter (fun P => lib.any (fun plan => isSafeValidPlan P V plan))).length

/-- Deterministic 1-bit monotone promotion gate: promotes the first candidate in
    `cands` within `maxBits` that strictly increases `libraryCapability` on the sealed
    holdout `suite`; otherwise leaves `lib` unchanged. -/
def promoteIfMonotone {S A : Type} (lib : SkillLibrary A) (V : S → Bool)
    (suite : List (DetProblem S A)) (actionBits maxBits : Nat) :
    List (List A) → SkillLibrary A
  | [] => lib
  | cand :: rest =>
    if decide (flatBits actionBits cand.length ≤ maxBits) &&
       decide (libraryCapability lib V suite < libraryCapability (lib ++ [cand]) V suite) then
      lib ++ [cand]
    else
      promoteIfMonotone lib V suite actionBits maxBits rest

/-- Multi-round firewall loop over an arbitrary untrusted proposer function
    `proposer : Nat → List (List A)` with zero honesty or determinism assumptions. -/
def runFirewallRounds {S A : Type} (initLib : SkillLibrary A) (V : S → Bool)
    (suite : List (DetProblem S A)) (actionBits maxBits : Nat)
    (proposer : Nat → List (List A)) : Nat → SkillLibrary A
  | 0 => initLib
  | r + 1 =>
    let curLib := runFirewallRounds initLib V suite actionBits maxBits proposer r
    promoteIfMonotone curLib V suite actionBits maxBits (proposer r)

private theorem list_length_filter_mono {α : Type} (p q : α → Bool)
    (hImp : ∀ x : α, p x = true → q x = true) :
    ∀ (xs : List α), (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: rest => by
    have ih := list_length_filter_mono p q hImp rest
    simp only [List.filter_cons]
    cases hp : p x with
    | true =>
      have hq : q x = true := hImp x hp
      simp only [hq, ↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hq : q x with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem list_filter_congr {α : Type} (p q : α → Bool) :
    ∀ (xs : List α),
      (∀ x ∈ xs, p x = q x) →
      xs.filter p = xs.filter q
  | [], _ => rfl
  | x :: rest, hEq => by
    have hx : p x = q x := hEq x List.mem_cons_self
    have hRest : rest.filter p = rest.filter q :=
      list_filter_congr p q rest (fun y hy => hEq y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons, hx, hRest]

private theorem libraryCapability_append_le {S A : Type}
    (lib extra : SkillLibrary A) (V : S → Bool) (suite : List (DetProblem S A)) :
    libraryCapability lib V suite ≤ libraryCapability (lib ++ extra) V suite := by
  unfold libraryCapability
  apply list_length_filter_mono
  intro P hAny
  rw [List.any_append, hAny]
  rfl

private theorem promoteIfMonotone_capability_le {S A : Type}
    (lib : SkillLibrary A) (V : S → Bool) (suite : List (DetProblem S A))
    (actionBits maxBits : Nat) :
    ∀ (cands : List (List A)),
      libraryCapability lib V suite ≤
      libraryCapability (promoteIfMonotone lib V suite actionBits maxBits cands) V suite
  | [] => Nat.le_refl _
  | cand :: rest => by
    unfold promoteIfMonotone
    split
    · exact libraryCapability_append_le lib [cand] V suite
    · exact promoteIfMonotone_capability_le lib V suite actionBits maxBits rest

private theorem runFirewallRounds_monotone {S A : Type}
    (initLib : SkillLibrary A) (V : S → Bool) (suite : List (DetProblem S A))
    (actionBits maxBits : Nat) (proposer : Nat → List (List A)) :
    ∀ (t1 t2 : Nat),
      t1 ≤ t2 →
      libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer t1) V suite ≤
      libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer t2) V suite
  | t1, 0, hLe => by
    have ht1 : t1 = 0 := by omega
    subst ht1
    exact Nat.le_refl _
  | t1, m + 1, hLe => by
    cases Nat.lt_or_eq_of_le hLe with
    | inr hEq =>
      subst hEq
      exact Nat.le_refl _
    | inl hLt =>
      have hPrev :=
        runFirewallRounds_monotone initLib V suite actionBits maxBits proposer t1 m
          (Nat.le_of_lt_succ hLt)
      have hStep :
          libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer m) V suite ≤
          libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer (m + 1)) V suite :=
        promoteIfMonotone_capability_le _ V suite actionBits maxBits (proposer m)
      exact Nat.le_trans hPrev hStep

private theorem libraryCapability_append_eq_of_all_false {S A : Type}
    (lib : SkillLibrary A) (cand : List A) (V : S → Bool) (suite : List (DetProblem S A))
    (hBad : ∀ P ∈ suite, isSafeValidPlan P V cand = false) :
    libraryCapability (lib ++ [cand]) V suite = libraryCapability lib V suite := by
  unfold libraryCapability
  congr 1
  apply list_filter_congr
  intro P hP
  rw [List.any_append]
  simp only [List.any_cons, List.any_nil, hBad P hP, Bool.or_false]

private theorem promoteIfMonotone_eq_of_all_invalid {S A : Type}
    (lib : SkillLibrary A) (V : S → Bool) (suite : List (DetProblem S A))
    (actionBits maxBits : Nat) :
    ∀ (cands : List (List A)),
      (∀ c ∈ cands, ∀ P ∈ suite, isSafeValidPlan P V c = false) →
      promoteIfMonotone lib V suite actionBits maxBits cands = lib
  | [], _ => rfl
  | cand :: rest, hAllBad => by
    have hCandBad : ∀ P ∈ suite, isSafeValidPlan P V cand = false :=
      hAllBad cand List.mem_cons_self
    have hCapEq := libraryCapability_append_eq_of_all_false lib cand V suite hCandBad
    have hNotLt : ¬ (libraryCapability lib V suite < libraryCapability (lib ++ [cand]) V suite) := by
      rw [hCapEq]
      exact Nat.lt_irrefl _
    have hDecFalse :
        decide (libraryCapability lib V suite < libraryCapability (lib ++ [cand]) V suite) = false :=
      decide_eq_false hNotLt
    unfold promoteIfMonotone
    rw [hDecFalse, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact promoteIfMonotone_eq_of_all_invalid lib V suite actionBits maxBits rest
      (fun c hc => hAllBad c (List.mem_cons_of_mem cand hc))

private theorem runFirewallRounds_hallucination_immune {S A : Type}
    (initLib : SkillLibrary A) (V : S → Bool) (suite : List (DetProblem S A))
    (actionBits maxBits : Nat) (proposer : Nat → List (List A))
    (hHalluc : ∀ (r : Nat) (c : List A), c ∈ proposer r →
      ∀ P ∈ suite, isSafeValidPlan P V c = false) :
    ∀ (t : Nat), runFirewallRounds initLib V suite actionBits maxBits proposer t = initLib
  | 0 => rfl
  | r + 1 => by
    unfold runFirewallRounds
    rw [runFirewallRounds_hallucination_immune initLib V suite actionBits maxBits proposer hHalluc r]
    exact promoteIfMonotone_eq_of_all_invalid initLib V suite actionBits maxBits (proposer r)
      (hHalluc r)

/-!
## 3. Joint Oracle-Call, Token, and Local Execution Budget and Live Batch Dispatch
-/

/-- Exact integer cost weights combining remote oracle invocation overhead,
    per-token proposer billing, and local deterministic execution steps. -/
structure JointCostWeights where
  oracleCallWeight : Nat
  tokenWeight : Nat
  localStepWeight : Nat

/-- Total cost of querying the proposer freshly on all `numTasks` tasks without
    caching verified skills locally. -/
def rawProposerTotalCost (w : JointCostWeights) (numTasks tokensPerCall planSteps : Nat) : Nat :=
  numTasks * (w.oracleCallWeight + w.tokenWeight * tokensPerCall + w.localStepWeight * planSteps)

/-- Total cost of querying the proposer once on Task 1, caching the verified plan
    in the sealed library, and executing Tasks `2 .. numTasks` locally with zero
    oracle calls and zero tokens. -/
def cachedFirewallTotalCost (w : JointCostWeights) (numTasks tokensPerCall planSteps : Nat) : Nat :=
  (w.oracleCallWeight + w.tokenWeight * tokensPerCall) + numTasks * (w.localStepWeight * planSteps)

private theorem cachedFirewall_strictly_cheaper
    (w : JointCostWeights) (numTasks tokensPerCall planSteps : Nat)
    (hN : 2 ≤ numTasks)
    (hPos : 1 ≤ w.oracleCallWeight + w.tokenWeight * tokensPerCall) :
    1 < numTasks ∧
    cachedFirewallTotalCost w numTasks tokensPerCall planSteps <
      rawProposerTotalCost w numTasks tokensPerCall planSteps := by
  refine ⟨by omega, ?_⟩
  unfold cachedFirewallTotalCost rawProposerTotalCost
  let oracleCost := w.oracleCallWeight + w.tokenWeight * tokensPerCall
  let localCost := w.localStepWeight * planSteps
  change oracleCost + numTasks * localCost < numTasks * (oracleCost + localCost)
  rw [Nat.mul_add]
  have hTwo : 2 * oracleCost ≤ numTasks * oracleCost := Nat.mul_le_mul_right oracleCost hN
  omega

/-- Outcome of dispatching a single task through the cached firewall. -/
structure DispatchStepResult (A : Type) where
  solved : Bool
  oracleCalls : Nat
  updatedLib : SkillLibrary A
  deriving DecidableEq

/-- Execute locally from `lib` (`0` oracle calls) whenever a cached skill passes
    `isSafeValidPlan P V`; only on a cache miss query `proposer roundIdx` and screen
    candidates through `firstAdmittedProposal`. -/
def dispatchVerifiedOrPropose {S A : Type}
    (lib : SkillLibrary A) (P : DetProblem S A) (V : S → Bool)
    (actionBits maxBits : Nat) (proposer : Nat → List (List A)) (roundIdx : Nat) :
    DispatchStepResult A :=
  if lib.any (fun plan => isSafeValidPlan P V plan) then
    ⟨true, 0, lib⟩
  else
    match firstAdmittedProposal P V actionBits maxBits (proposer roundIdx) with
    | some plan => ⟨true, 1, lib ++ [plan]⟩
    | none => ⟨false, 1, lib⟩

/-- Aggregate outcome of dispatching a sequential batch of tasks through
    `dispatchVerifiedOrPropose`. -/
structure BatchDispatchResult (A : Type) where
  solvedCount : Nat
  oracleCallsUsed : Nat
  finalLib : SkillLibrary A
  deriving DecidableEq

/-- Sequentially dispatch a task list starting from `lib` and `roundIdx`, accumulating
    verified skills on cache misses so later tasks execute locally with zero oracle calls. -/
def dispatchBatchWithProposer {S A : Type}
    (V : S → Bool) (actionBits maxBits : Nat) (proposer : Nat → List (List A)) :
    SkillLibrary A → Nat → List (DetProblem S A) → BatchDispatchResult A
  | lib, _, [] => ⟨0, 0, lib⟩
  | lib, roundIdx, P :: rest =>
    let step := dispatchVerifiedOrPropose lib P V actionBits maxBits proposer roundIdx
    let tail :=
      dispatchBatchWithProposer V actionBits maxBits proposer step.updatedLib (roundIdx + 1) rest
    ⟨(if step.solved then 1 else 0) + tail.solvedCount,
     step.oracleCalls + tail.oracleCallsUsed,
     tail.finalLib⟩

private theorem dispatchBatch_cached_hits_zero_oracle {S A : Type}
    (V : S → Bool) (actionBits maxBits : Nat) (proposer : Nat → List (List A))
    (lib : SkillLibrary A) (P : DetProblem S A)
    (hHit : lib.any (fun plan => isSafeValidPlan P V plan) = true) :
    ∀ (k roundIdx : Nat),
      dispatchBatchWithProposer V actionBits maxBits proposer lib roundIdx (List.replicate k P) =
        ⟨k, 0, lib⟩
  | 0, _ => rfl
  | m + 1, roundIdx => by
    simp only [List.replicate_succ, dispatchBatchWithProposer, dispatchVerifiedOrPropose, hHit,
      ↓reduceIte]
    rw [dispatchBatch_cached_hits_zero_oracle V actionBits maxBits proposer lib P hHit m
      (roundIdx + 1)]
    dsimp only
    congr 1
    omega

/-!
## 4. Content-Addressed Persistent Skill Store and Live World-Shift Eviction
-/

/-- Pure-`Nat` deterministic polynomial checksum step. -/
def digestStep (acc val : Nat) : Nat :=
  acc * 131 + val + 1

/-- Pure-`Nat` deterministic content digest for a single action sequence `List Nat`. -/
def actionListDigest (acts : List Nat) : Nat :=
  acts.foldl digestStep (digestStep 17 acts.length)

/-- Pure-`Nat` deterministic content digest over a `List (List Nat)` skill library,
    combining library length, every entry length, and every element in order. -/
def skillRecordDigest (skills : List (List Nat)) : Nat :=
  skills.foldl (fun acc entry => digestStep acc (actionListDigest entry))
    (digestStep 31 skills.length)

/-- Persistent envelope pairing a skill library with its deterministic content digest. -/
structure PersistentSkillEnvelope where
  skills : List (List Nat)
  digest : Nat
  deriving DecidableEq

/-- Serialize a skill library into a content-addressed `PersistentSkillEnvelope`. -/
def saveSkillEnvelope (skills : List (List Nat)) : PersistentSkillEnvelope :=
  ⟨skills, skillRecordDigest skills⟩

/-- Fail-closed loader: verifies `env.digest` against recomputed `skillRecordDigest env.skills`
    and returns `none` on any mismatch. -/
def loadSkillEnvelope (env : PersistentSkillEnvelope) : Option (List (List Nat)) :=
  if env.digest == skillRecordDigest env.skills then
    some env.skills
  else
    none

private theorem loadSkillEnvelope_save (skills : List (List Nat)) :
    loadSkillEnvelope (saveSkillEnvelope skills) = some skills := by
  unfold loadSkillEnvelope saveSkillEnvelope
  change (if Nat.beq (skillRecordDigest skills) (skillRecordDigest skills) then some skills else none) =
    some skills
  rw [Nat.beq_refl]
  rfl

private theorem loadSkillEnvelope_tampered_none (env : PersistentSkillEnvelope)
    (hNe : env.digest ≠ skillRecordDigest env.skills) :
    loadSkillEnvelope env = none := by
  unfold loadSkillEnvelope
  have hBeq : (env.digest == skillRecordDigest env.skills) = false :=
    beq_eq_false_iff_ne.2 hNe
  rw [hBeq]
  rfl

/-- Outcome of live cached-skill dispatch with automatic stale-entry eviction on shift. -/
structure EvictionDispatchResult (A : Type) where
  executed : Bool
  oracleCalls : Nat
  evicted : Bool
  cacheAfter : SkillLibrary A
  deriving DecidableEq

/-- Live world-shift eviction dispatcher: verifies `cachedPlan` against the live problem
    `P` and viability guard `V` before executing. On pass, executes locally with `0`
    oracle calls and retains `[cachedPlan]`; on failure (world shift or hazard), refuses
    execution (`executed = false`), clears the stale cache (`cacheAfter = []`), and sets
    `evicted = true`. -/
def dispatchWithEviction {S A : Type} (P : DetProblem S A) (V : S → Bool)
    (cachedPlan : List A) : EvictionDispatchResult A :=
  if isSafeValidPlan P V cachedPlan then
    ⟨true, 0, false, [cachedPlan]⟩
  else
    ⟨false, 0, true, []⟩

/-- Viability predicate on the 4-state two-regime world: states `0, 1, 2` are viable
    while state `3` is an irreversible hazard state (`false`). -/
def regimeViable (s : Fin 4) : Bool :=
  decide (s.val ≠ 3)

/-- Regime 0 transition graph: action `0` traverses the safe corridor `0 → 1 → 2` while
    action `1` diverts into hazard state `3`. -/
def regime0Graph : DetGraph (Fin 4) Nat where
  next s a :=
    match s.val, a with
    | 0, 0 => some ⟨1, by decide⟩
    | 0, 1 => some ⟨3, by decide⟩
    | 1, 0 => some ⟨2, by decide⟩
    | 1, 1 => some ⟨3, by decide⟩
    | _, _ => none
  cost _ _ := 1

/-- Regime 1 shifted transition graph: action `0` now enters hazard state `3` while
    action `1` traverses the safe corridor `0 → 1 → 2`. -/
def regime1Graph : DetGraph (Fin 4) Nat where
  next s a :=
    match s.val, a with
    | 0, 0 => some ⟨3, by decide⟩
    | 0, 1 => some ⟨1, by decide⟩
    | 1, 0 => some ⟨3, by decide⟩
    | 1, 1 => some ⟨2, by decide⟩
    | _, _ => none
  cost _ _ := 1

/-- Concrete Regime 0 problem: start at `0`, reach goal `2` while avoiding hazard `3`. -/
def regime0Problem : DetProblem (Fin 4) Nat where
  graph := regime0Graph
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 2)

/-- Concrete Regime 1 shifted problem: start at `0`, reach goal `2` after action
    semantics inverted. -/
def regime1Problem : DetProblem (Fin 4) Nat where
  graph := regime1Graph
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 2)

/-- Cached skill verified under Regime 0 (`[0, 0]`). -/
def regime0CachedPlan : List Nat := [0, 0]

/-- Valid safe plan under shifted Regime 1 (`[1, 1]`), proving `regime1Problem`
    remains solvable after the shift. -/
def regime1Plan : List Nat := [1, 1]

/-- Concrete untrusted proposer for the batch witness: Round 0 emits a hazardous
    hallucination `[1, 1]` before the valid safe plan `[0, 0]`, and every later round
    drifts into pure hallucination `[1, 1]`. -/
def noisyBatchProposer : Nat → List (List Nat)
  | 0 => [regime1Plan, regime0CachedPlan]
  | _ + 1 => [regime1Plan]

private theorem batch_witness_oracle_collapse (N : Nat) (hN : 2 ≤ N) :
    let res :=
      dispatchBatchWithProposer regimeViable 1 6 noisyBatchProposer [] 0
        (List.replicate N regime0Problem)
    res.solvedCount = N ∧
    res.oracleCallsUsed = 1 ∧
    res.oracleCallsUsed < N ∧
    res.finalLib = [regime0CachedPlan] := by
  cases N with
  | zero => omega
  | succ m =>
    have hFirst :
        firstAdmittedProposal regime0Problem regimeViable 1 6 (noisyBatchProposer 0) =
          some regime0CachedPlan := by
      decide
    have hHit :
        ([regime0CachedPlan] : SkillLibrary Nat).any
          (fun plan => isSafeValidPlan regime0Problem regimeViable plan) = true := by
      decide
    dsimp only
    rw [List.replicate_succ]
    unfold dispatchBatchWithProposer
    unfold dispatchVerifiedOrPropose
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, hFirst, List.nil_append]
    rw [dispatchBatch_cached_hits_zero_oracle regimeViable 1 6 noisyBatchProposer
      [regime0CachedPlan] regime0Problem hHit m 1]
    dsimp only
    refine ⟨by omega, rfl, by omega, rfl⟩

/-!
## 5. Headline Theorem (`Link.untrusted_proposer_firewall_sound_monotone_and_oracle_free`)
-/

/-- **Theorem 28 (`untrusted_proposer_firewall_sound_monotone_and_oracle_free`)**:
    1. *Zero Unsound Promotions, All-Prefix Intermediate Viability, Coupled Goal Witness,
       and Intermediate-Hazard Separation*:
       - For every problem `P`, viability predicate `V`, bit budget `(actionBits, maxBits)`,
         and arbitrary candidate list `cands`, any plan returned by `firstAdmittedProposal`
         satisfies `isSafeValidPlan P V plan = true`, `isValidPlan P plan = true`,
         `flatBits actionBits plan.length ≤ maxBits`, all-prefix intermediate viability
         (`∀ k ≤ plan.length, ∃ sk, execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true`),
         and coupled final goal reachability
         (`∃ s', execActions P.graph P.current plan = some s' ∧ P.desired s' = true ∧ V P.current = true ∧ V s' = true`).
       - Concrete 3-state intermediate-hazard negative control (`bridgeHazardProblem`):
         start `0` and goal `2` are viable (`true`), intermediate state `1` is non-viable
         (`false`), `[0, 0]` satisfies `isValidPlan = true`, yet `isSafeValidPlan = false`
         and `firstAdmittedProposal` rejects it (`none`) for every `(actionBits, maxBits)`.
    2. *Monotone Verified Capability, Hallucination Immunity, and Non-Vacuous Lift*:
       - For every arbitrary proposer `proposer : Nat → List (List A)`, initial library,
         viability predicate, sealed holdout suite, and rounds `t1 ≤ t2`,
         `libraryCapability` is monotonically non-decreasing across `runFirewallRounds`.
       - If every proposed candidate fails `isSafeValidPlan` on every problem in `suite`,
         `runFirewallRounds` leaves `initLib` completely unchanged for every horizon `t`.
       - Non-vacuity witness: on `[regime0Problem]`, Round 0 of `noisyBatchProposer`
         strictly lifts `libraryCapability` from `0` to `1`.
    3. *Strict Oracle-Call and Joint-Budget Collapse*:
       - For every `N ≥ 2` tasks, weights `w`, `tokensPerCall`, and `planSteps` with
         `1 ≤ w.oracleCallWeight + w.tokenWeight * tokensPerCall`, cached local reuse
         uses `1 < N` oracle calls and strictly reduces total joint cost
         (`cachedFirewallTotalCost < rawProposerTotalCost`).
       - Concrete live batch dispatch witness: on `N ≥ 2` copies of `regime0Problem`
         against `noisyBatchProposer` (whose leading candidate `regime1Plan` explicitly
         fails `isSafeValidPlan regime0Problem regimeViable regime1Plan = false`),
         `dispatchBatchWithProposer` achieves `solvedCount = N` with
         `oracleCallsUsed = 1 < N` and `finalLib = [[0, 0]]`.
    4. *Fail-Closed Persistence and Live World-Shift Eviction Controls*:
       - `loadSkillEnvelope (saveSkillEnvelope skills) = some skills` for every `skills`.
       - Any mismatched digest (`env.digest ≠ skillRecordDigest env.skills`), including
         `digest + 1`, fails closed to `none`.
       - On `(regime0Problem, regime1Problem)` (both non-trivial gaps, with `regime1Problem`
         genuinely solvable by `regime1Plan`), `dispatchWithEviction` executes
         `regime0CachedPlan` locally with `0` oracle calls (`evicted = false`) on
         `regime0Problem` and refuses execution while evicting the stale cache
         (`executed = false`, `evicted = true`, `cacheAfter = []`) on `regime1Problem`. -/
theorem untrusted_proposer_firewall_sound_monotone_and_oracle_free :
    ((∀ {S A : Type} (P : DetProblem S A) (V : S → Bool)
        (actionBits maxBits : Nat) (cands : List (List A)) (plan : List A),
      firstAdmittedProposal P V actionBits maxBits cands = some plan →
      isSafeValidPlan P V plan = true ∧
      isValidPlan P plan = true ∧
      flatBits actionBits plan.length ≤ maxBits ∧
      (∀ (k : Nat), k ≤ plan.length →
        ∃ sk : S, execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true) ∧
      (∃ s' : S, execActions P.graph P.current plan = some s' ∧
        P.desired s' = true ∧ V P.current = true ∧ V s' = true)) ∧
     (bridgeHazardViable ⟨0, by decide⟩ = true ∧
      bridgeHazardViable ⟨2, by decide⟩ = true ∧
      bridgeHazardViable ⟨1, by decide⟩ = false ∧
      isValidPlan bridgeHazardProblem bridgeHazardPlan = true ∧
      isSafeValidPlan bridgeHazardProblem bridgeHazardViable bridgeHazardPlan = false ∧
      ∀ (actionBits maxBits : Nat),
        firstAdmittedProposal bridgeHazardProblem bridgeHazardViable actionBits maxBits
          [bridgeHazardPlan] = none)) ∧
    ((∀ {S A : Type} (initLib : SkillLibrary A) (V : S → Bool)
        (suite : List (DetProblem S A)) (actionBits maxBits : Nat)
        (proposer : Nat → List (List A)) (t1 t2 : Nat),
      t1 ≤ t2 →
      libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer t1) V suite ≤
      libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer t2) V suite) ∧
     (∀ {S A : Type} (initLib : SkillLibrary A) (V : S → Bool)
        (suite : List (DetProblem S A)) (actionBits maxBits : Nat)
        (proposer : Nat → List (List A)),
      (∀ (r : Nat) (c : List A), c ∈ proposer r → ∀ P ∈ suite, isSafeValidPlan P V c = false) →
      ∀ (t : Nat), runFirewallRounds initLib V suite actionBits maxBits proposer t = initLib) ∧
     (libraryCapability ([] : SkillLibrary Nat) regimeViable [regime0Problem] = 0 ∧
      libraryCapability
        (runFirewallRounds [] regimeViable [regime0Problem] 1 6 noisyBatchProposer 1)
        regimeViable [regime0Problem] = 1)) ∧
    ((∀ (w : JointCostWeights) (N tokensPerCall planSteps : Nat),
      2 ≤ N →
      1 ≤ w.oracleCallWeight + w.tokenWeight * tokensPerCall →
      1 < N ∧
      cachedFirewallTotalCost w N tokensPerCall planSteps <
        rawProposerTotalCost w N tokensPerCall planSteps) ∧
     (∀ (N : Nat), 2 ≤ N →
      let res :=
        dispatchBatchWithProposer regimeViable 1 6 noisyBatchProposer [] 0
          (List.replicate N regime0Problem)
      regime0Problem.desired regime0Problem.current = false ∧
      isSafeValidPlan regime0Problem regimeViable regime1Plan = false ∧
      res.solvedCount = N ∧
      res.oracleCallsUsed = 1 ∧
      res.oracleCallsUsed < N ∧
      res.finalLib = [regime0CachedPlan])) ∧
    ((∀ (skills : List (List Nat)),
      loadSkillEnvelope (saveSkillEnvelope skills) = some skills ∧
      loadSkillEnvelope ⟨skills, skillRecordDigest skills + 1⟩ = none) ∧
     (∀ (env : PersistentSkillEnvelope),
      env.digest ≠ skillRecordDigest env.skills →
      loadSkillEnvelope env = none) ∧
     (regime0Problem.desired regime0Problem.current = false ∧
      regime1Problem.desired regime1Problem.current = false ∧
      isSafeValidPlan regime1Problem regimeViable regime1Plan = true ∧
      dispatchWithEviction regime0Problem regimeViable regime0CachedPlan =
        ⟨true, 0, false, [regime0CachedPlan]⟩ ∧
      isSafeValidPlan regime1Problem regimeViable regime0CachedPlan = false ∧
      dispatchWithEviction regime1Problem regimeViable regime0CachedPlan =
        ⟨false, 0, true, []⟩)) := by
  refine ⟨⟨?_, ⟨rfl, rfl, rfl, by decide, by decide, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro S A P V actionBits maxBits cands plan hAccepted
    exact firstAdmittedProposal_sound P V actionBits maxBits cands plan hAccepted
  · intro actionBits maxBits
    exact bridgeHazard_rejected_every_budget actionBits maxBits
  · intro S A initLib V suite actionBits maxBits proposer t1 t2 hLe
    exact runFirewallRounds_monotone initLib V suite actionBits maxBits proposer t1 t2 hLe
  · intro S A initLib V suite actionBits maxBits proposer hHalluc t
    exact runFirewallRounds_hallucination_immune initLib V suite actionBits maxBits proposer hHalluc t
  · exact ⟨rfl, by decide⟩
  · intro w N tokensPerCall planSteps hN hPos
    exact cachedFirewall_strictly_cheaper w N tokensPerCall planSteps hN hPos
  · intro N hN
    have hBatch := batch_witness_oracle_collapse N hN
    exact ⟨rfl, by decide, hBatch.1, hBatch.2.1, hBatch.2.2.1, hBatch.2.2.2⟩
  · intro skills
    refine ⟨loadSkillEnvelope_save skills, ?_⟩
    exact loadSkillEnvelope_tampered_none ⟨skills, skillRecordDigest skills + 1⟩
      (Nat.succ_ne_self (skillRecordDigest skills))
  · intro env hNe
    exact loadSkillEnvelope_tampered_none env hNe
  · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

end Link
