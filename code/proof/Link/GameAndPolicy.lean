import Link.LawvereQuasimetric

set_option autoImplicit false

namespace Link

/-!
## 1. Contingent Policy Trees (AND-OR Morphisms) and Two-Curtain Active Sensing Separation
-/

/-- Contingent AND-OR policy tree over action type `A` and observation type `O`. -/
inductive PolicyTree (A O : Type) where
  | stop : PolicyTree A O
  | branch (a : A) (cont : O → PolicyTree A O) : PolicyTree A O

/-- Maximum of a list of natural numbers (0 on empty list). -/
def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxNatList xs)

/-- Minimax worst-case cost of a contingent policy tree across finite observation alphabet `allObs`. -/
def policyMinimaxCost {A O : Type} (stepCost : A → Nat) (allObs : List O) : PolicyTree A O → Nat
  | .stop => 0
  | .branch a cont =>
    stepCost a + maxNatList (allObs.map (fun o => policyMinimaxCost stepCost allObs (cont o)))

/-- Deterministic closed-loop execution of a contingent policy tree under `(T, obs)`. -/
def execPolicy {S A O : Type} (T : S → A → S) (obs : S → A → O) : PolicyTree A O → S → S
  | .stop, s => s
  | .branch a cont, s => execPolicy T obs (cont (obs s a)) (T s a)

/-- Deterministic open-loop execution of an action word `γ : List A`. -/
def execOpenLoop {S A : Type} (T : S → A → S) : List A → S → S
  | [], s => s
  | a :: rest, s => execOpenLoop T rest (T s a)

/-- Four-state Two-Curtain active-sensing POMDP. -/
inductive TwoCurtainState where
  | hiddenLeft : TwoCurtainState
  | hiddenRight : TwoCurtainState
  | won : TwoCurtainState
  | lost : TwoCurtainState
  deriving DecidableEq, Repr

/-- Actions in the Two-Curtain POMDP. -/
inductive TwoCurtainAction where
  | peek : TwoCurtainAction
  | grabLeft : TwoCurtainAction
  | grabRight : TwoCurtainAction
  deriving DecidableEq, Repr

/-- Observations in the Two-Curtain POMDP. -/
inductive TwoCurtainObs where
  | seeLeft : TwoCurtainObs
  | seeRight : TwoCurtainObs
  | none : TwoCurtainObs
  deriving DecidableEq, Repr

/-- Transition dynamics of the Two-Curtain POMDP. -/
def twoCurtainStep : TwoCurtainState → TwoCurtainAction → TwoCurtainState
  | .hiddenLeft, .peek => .hiddenLeft
  | .hiddenRight, .peek => .hiddenRight
  | .hiddenLeft, .grabLeft => .won
  | .hiddenRight, .grabLeft => .lost
  | .hiddenLeft, .grabRight => .lost
  | .hiddenRight, .grabRight => .won
  | .won, _ => .won
  | .lost, _ => .lost

/-- Observation emission of the Two-Curtain POMDP. -/
def twoCurtainObs : TwoCurtainState → TwoCurtainAction → TwoCurtainObs
  | .hiddenLeft, .peek => .seeLeft
  | .hiddenRight, .peek => .seeRight
  | _, _ => .none

/-- Complete list of observations in the Two-Curtain POMDP. -/
def allTwoCurtainObs : List TwoCurtainObs :=
  [.seeLeft, .seeRight, .none]

/-- Optimal 2-step contingent active-sensing policy: peek first, then branch on the observed curtain. -/
def twoCurtainOptimalPolicy : PolicyTree TwoCurtainAction TwoCurtainObs :=
  .branch .peek fun
    | .seeLeft => .branch .grabLeft (fun _ => .stop)
    | .seeRight => .branch .grabRight (fun _ => .stop)
    | .none => .stop

private theorem twoCurtain_lost_absorbing (γ : List TwoCurtainAction) :
    execOpenLoop twoCurtainStep γ .lost = .lost := by
  induction γ with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> exact ih

/-- Active Sensing Strict Separation (Two-Curtain Theorem): the 2-step contingent policy tree solves both initial belief states `{hiddenLeft, hiddenRight}` with certainty and minimax cost `2`, whereas EVERY open-loop action sequence `γ : List TwoCurtainAction` fails on at least one initial belief state. -/
theorem active_sensing_two_curtain_separation :
    execPolicy twoCurtainStep twoCurtainObs twoCurtainOptimalPolicy .hiddenLeft = .won ∧
    execPolicy twoCurtainStep twoCurtainObs twoCurtainOptimalPolicy .hiddenRight = .won ∧
    policyMinimaxCost (fun _ => 1) allTwoCurtainObs twoCurtainOptimalPolicy = 2 ∧
    (∀ γ : List TwoCurtainAction,
      execOpenLoop twoCurtainStep γ .hiddenLeft ≠ .won ∨
      execOpenLoop twoCurtainStep γ .hiddenRight ≠ .won) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro γ
  induction γ with
  | nil =>
    exact Or.inl (by decide)
  | cons a rest ih =>
    cases a with
    | peek =>
      exact ih
    | grabLeft =>
      right
      change execOpenLoop twoCurtainStep rest .lost ≠ .won
      rw [twoCurtain_lost_absorbing rest]
      decide
    | grabRight =>
      left
      change execOpenLoop twoCurtainStep rest .lost ≠ .won
      rw [twoCurtain_lost_absorbing rest]
      decide

/-!
## 2. Adversarial Determinism Minimax Obstruction (Matching Pennies)
-/

/-- Zero-sum `2 × 2` Matching Pennies payoff to Player 1 (`+1` on match, `-1` on mismatch). -/
def matchingPenniesPayoff (a1 a2 : Bool) : Int :=
  if a1 = a2 then 1 else -1

/-- Cumulative payoff of Player 1 policy `pol` against adversary `adv` over horizon `T`. -/
def cumulativePayoff (pol adv : Nat → Bool) : Nat → Int
  | 0 => 0
  | t + 1 => cumulativePayoff pol adv t + matchingPenniesPayoff (pol t) (adv t)

/-- Adversarial Determinism Minimax Obstruction (Matching Pennies):
1. For EVERY deterministic single-shot action `a1 : Bool`, there exists a counter-action `a2 : Bool` achieving payoff `-1`.
2. Over ANY horizon `T : Nat`, for EVERY deterministic policy `pol : Nat → Bool`, the simulating adversary `adv t = !(pol t)` forces exact cumulative payoff `-T`.
3. By contrast, symmetric balance over `{true, false}` achieves exact equilibrium sum `0` against EVERY adversary action `a2 : Bool`. -/
theorem adversarial_determinism_matching_pennies_obstruction :
    (∀ a1 : Bool, ∃ a2 : Bool, matchingPenniesPayoff a1 a2 = -1) ∧
    (∀ (pol : Nat → Bool) (T : Nat),
      cumulativePayoff pol (fun t => !(pol t)) T = -(T : Int)) ∧
    (∀ a2 : Bool, matchingPenniesPayoff true a2 + matchingPenniesPayoff false a2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a1
    cases a1
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · intro pol T
    induction T with
    | zero => rfl
    | succ t ih =>
      dsimp only [cumulativePayoff]
      rw [ih]
      have hStep : matchingPenniesPayoff (pol t) (!(pol t)) = -1 := by
        cases pol t <;> rfl
      rw [hStep]
      omega
  · intro a2
    cases a2 <;> rfl

/-!
## 3. Lexicographic-Pareto Discrete Cost Quantale (`Cost ×_lex List Cost`)
-/

/-- Strict order `a < b` on extended costs `Cost = ℕ ∪ {∞}`. -/
def Cost.lt (a b : Cost) : Prop :=
  Cost.le a b ∧ a ≠ b

/-- Pointwise extended cost comparison on equal-length task-cost vectors. -/
def listCostLe : List Cost → List Cost → Prop
  | [], [] => True
  | a :: as, b :: bs => Cost.le a b ∧ listCostLe as bs
  | _, _ => False

/-- Lexicographic-Pareto cost vector pairing hard viability cost strictly above Pareto task costs. -/
structure LexParetoCost where
  viability : Cost
  tasks : List Cost

/-- Strict dominance in `Cost ×_lex (List Cost)`: strictly lower viability dominates unconditionally; equal viability compares task vectors Pareto-pointwise. -/
def lexParetoLt (a b : LexParetoCost) : Prop :=
  Cost.lt a.viability b.viability ∨
  (a.viability = b.viability ∧ listCostLe a.tasks b.tasks ∧ a.tasks ≠ b.tasks)

private theorem cost_lt_trans {a b c : Cost} (hab : Cost.lt a b) (hbc : Cost.lt b c) :
    Cost.lt a c := by
  refine ⟨Cost.le_trans hab.1 hbc.1, ?_⟩
  intro hEq
  subst hEq
  exact hab.2 (Cost.le_antisymm hab.1 hbc.1)

private theorem listCostLe_trans {xs ys zs : List Cost}
    (hxy : listCostLe xs ys) (hyz : listCostLe ys zs) :
    listCostLe xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil =>
      cases zs with
      | nil => trivial
      | cons _ _ => exact False.elim hyz
    | cons _ _ => exact False.elim hxy
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim hxy
    | cons b bs =>
      cases zs with
      | nil => exact False.elim hyz
      | cons c cs =>
        exact ⟨Cost.le_trans hxy.1 hyz.1, ih hxy.2 hyz.2⟩

private theorem listCostLe_antisymm {xs ys : List Cost}
    (hxy : listCostLe xs ys) (hyx : listCostLe ys xs) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim hxy
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim hxy
    | cons b bs =>
      rw [Cost.le_antisymm hxy.1 hyx.1, ih hxy.2 hyx.2]

/-- Lexicographic-Pareto Cost Quantale Theorem: `lexParetoLt` is a strict partial order (irreflexive and transitive), and strict viability superiority unconditionally dominates arbitrary task-cost tradeoffs. -/
theorem lex_pareto_quantale_strict_partial_order :
    (∀ a : LexParetoCost, ¬ lexParetoLt a a) ∧
    (∀ a b c : LexParetoCost, lexParetoLt a b → lexParetoLt b c → lexParetoLt a c) ∧
    (∀ (v1 v2 : Cost) (t1 t2 : List Cost),
      Cost.lt v1 v2 → lexParetoLt ⟨v1, t1⟩ ⟨v2, t2⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a h
    rcases h with ⟨_, hne⟩ | ⟨_, _, hne⟩
    · exact hne rfl
    · exact hne rfl
  · intro a b c hab hbc
    rcases hab with hVab | ⟨hVab, hTab, hNeab⟩
    · rcases hbc with hVbc | ⟨hVbc, _, _⟩
      · exact Or.inl (cost_lt_trans hVab hVbc)
      · exact Or.inl (hVbc ▸ hVab)
    · rcases hbc with hVbc | ⟨hVbc, hTbc, _⟩
      · exact Or.inl (hVab.symm ▸ hVbc)
      · right
        refine ⟨hVab.trans hVbc, listCostLe_trans hTab hTbc, ?_⟩
        intro hEq
        rw [hEq] at hTab
        exact hNeab (hEq.trans (listCostLe_antisymm hTab hTbc))
  · intro v1 v2 t1 t2 hLt
    exact Or.inl hLt

/-!
## 4. Bitmask Pareto Frontier Dominance, Specialist Survival, and Arbitrary-Decoy Separation
-/

/-- Strict capability dominance over `m` binary tasks: `p` solves every task solved by `q` and strictly solves at least one extra task. -/
def profileDominates {m : Nat} (p q : Fin m → Bool) : Prop :=
  (∀ t : Fin m, q t = true → p t = true) ∧
  (∃ t : Fin m, p t = true ∧ q t = false)

/-- Computable Boolean check for strict capability dominance. -/
def profileDominatesB {m : Nat} (p q : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun t => !q t || p t) &&
  (List.finRange m).any (fun t => p t && !q t)

/-- Number of tasks solved by capability profile `p : Fin m → Bool` (popcount). -/
def profilePopcount {m : Nat} (p : Fin m → Bool) : Nat :=
  ((List.finRange m).filter p).length

/-- Computable Pareto frontier retaining every candidate not strictly dominated by any candidate in `cands`. -/
def paretoFrontier {m : Nat} (cands : List (Fin m → Bool)) : List (Fin m → Bool) :=
  cands.filter (fun q => !(cands.any (fun p => profileDominatesB p q)))

private theorem profileDominatesB_iff {m : Nat} (p q : Fin m → Bool) :
    profileDominatesB p q = true ↔ profileDominates p q := by
  unfold profileDominatesB profileDominates
  rw [Bool.and_eq_true_iff, List.all_eq_true, List.any_eq_true]
  constructor
  · intro ⟨hAll, t, _, hAny⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      have hU := hAll u (List.mem_finRange u)
      rw [hu] at hU
      cases hp : p u with
      | true => rfl
      | false =>
        rw [hp] at hU
        cases hU
    · rcases Bool.and_eq_true_iff.mp hAny with ⟨hpt, hqt⟩
      refine ⟨t, hpt, ?_⟩
      cases hq : q t with
      | false => rfl
      | true =>
        rw [hq] at hqt
        cases hqt
  · intro ⟨hSub, t, hpt, hqt⟩
    refine ⟨?_, t, List.mem_finRange t, ?_⟩
    · intro u _
      cases hq : q u with
      | false => rfl
      | true =>
        rw [hSub u hq]
        rfl
    · rw [hpt, hqt]
      rfl

private theorem filter_length_lt_of_dom {α : Type} (l : List α) (p q : α → Bool)
    (hSub : ∀ x, x ∈ l → q x = true → p x = true)
    (t : α) (htIn : t ∈ l) (hpt : p t = true) (hqt : q t = false) :
    (l.filter q).length < (l.filter p).length := by
  have hLe : ∀ u : List α, (∀ x, x ∈ u → q x = true → p x = true) →
      (u.filter q).length ≤ (u.filter p).length := by
    intro u
    induction u with
    | nil => intro _; exact Nat.le_refl 0
    | cons x xs ih =>
      intro hS
      have hTail := ih (fun y hy => hS y (List.Mem.tail x hy))
      rw [List.filter_cons, List.filter_cons]
      cases hqx : q x with
      | false =>
        cases hpx : p x with
        | false => exact hTail
        | true => exact Nat.le_succ_of_le hTail
      | true =>
        have hpx : p x = true := hS x (List.Mem.head xs) hqx
        rw [hpx]
        exact Nat.succ_le_succ hTail
  induction l with
  | nil => cases htIn
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases htIn with
    | head =>
      rw [hpt, hqt]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact Nat.lt_succ_of_le (hLe xs (fun y hy => hSub y (List.Mem.tail t hy)))
    | tail _ hInXs =>
      have hTail := ih (fun y hy => hSub y (List.Mem.tail x hy)) hInXs
      cases hqx : q x with
      | false =>
        cases hpx : p x with
        | false => exact hTail
        | true => exact Nat.lt_succ_of_lt hTail
      | true =>
        have hpx : p x = true := hSub x (List.Mem.head xs) hqx
        rw [hpx]
        exact Nat.succ_lt_succ hTail

private theorem profileDominates_popcount_lt {m : Nat} {p q : Fin m → Bool}
    (h : profileDominates p q) :
    profilePopcount q < profilePopcount p := by
  rcases h with ⟨hSub, t, hpt, hqt⟩
  exact filter_length_lt_of_dom (List.finRange m) p q (fun x _ => hSub x) t (List.mem_finRange t) hpt hqt

private theorem popcount_le_m {m : Nat} (p : Fin m → Bool) : profilePopcount p ≤ m := by
  unfold profilePopcount
  have h := List.length_filter_le p (List.finRange m)
  rw [List.length_finRange] at h
  exact h

private theorem find_undominated_in_pool {m : Nat} (cands : List (Fin m → Bool)) :
    ∀ (fuel : Nat) (x : Fin m → Bool),
      x ∈ cands → m - profilePopcount x ≤ fuel →
      ∃ y, y ∈ paretoFrontier cands := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx hFuel
    have hMax : m ≤ profilePopcount x := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    cases hAny : cands.any (fun p => profileDominatesB p x) with
    | false =>
      refine ⟨x, ?_⟩
      unfold paretoFrontier
      exact List.mem_filter.mpr ⟨hx, by rw [hAny]; rfl⟩
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨p, _, hpDom⟩
      have hLt := profileDominates_popcount_lt ((profileDominatesB_iff p x).mp hpDom)
      have hPLe := popcount_le_m p
      exact False.elim (Nat.not_lt_of_ge hPLe (Nat.lt_of_le_of_lt hMax hLt))
  | succ k ih =>
    intro x hx hFuel
    cases hAny : cands.any (fun p => profileDominatesB p x) with
    | false =>
      refine ⟨x, ?_⟩
      unfold paretoFrontier
      exact List.mem_filter.mpr ⟨hx, by rw [hAny]; rfl⟩
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨p, hpIn, hpDom⟩
      have hLt := profileDominates_popcount_lt ((profileDominatesB_iff p x).mp hpDom)
      have hFuel' : m - profilePopcount p ≤ k := by omega
      exact ih p hpIn hFuel'

/-- Decoy profile on `Fin 3` solving the two shared decoy tasks `{0, 1}` (scalar score `2`). -/
def decoyProfile3 (t : Fin 3) : Bool :=
  decide (t.val < 2)

/-- Specialist profile on `Fin 3` uniquely solving rare task `2` (scalar score `1 < 2`). -/
def specialistProfile3 (t : Fin 3) : Bool :=
  t.val == 2

/-- Candidate pool containing `1` unique-task specialist and `D + 1` higher-scalar-score decoys. -/
def decoyPool (D : Nat) : List (Fin 3 → Bool) :=
  specialistProfile3 :: List.replicate (D + 1) decoyProfile3

private theorem mem_replicate_eq {α : Type} {n : Nat} {a x : α} (h : x ∈ List.replicate n a) :
    x = a := by
  induction n with
  | zero => cases h
  | succ k ih =>
    cases h with
    | head => rfl
    | tail _ hIn => exact ih hIn

/-- Bitmask Pareto Frontier Dominance, Non-Emptiness, Specialist Survival, and Arbitrary-Decoy Separation Theorem:
1. `profileDominates` is a strict partial order (irreflexive and transitive).
2. For every non-empty finite candidate list `cands`, `paretoFrontier cands` is constructively non-empty.
3. Unconditional specialist preservation: any candidate `p ∈ cands` uniquely solving some task `t : Fin m` is NEVER dominated and always survives in `paretoFrontier cands`.
4. For EVERY decoy count `D : Nat`, `decoyPool D` gives width-1 scalar greedy a strictly higher-score decoy (`2 > 1`) while `paretoFrontier (decoyPool D)` unconditionally retains `specialistProfile3`. -/
theorem bitmask_pareto_frontier_dominance :
    (∀ {m : Nat} (p : Fin m → Bool), ¬ profileDominates p p) ∧
    (∀ {m : Nat} (p q r : Fin m → Bool),
      profileDominates p q → profileDominates q r → profileDominates p r) ∧
    (∀ {m : Nat} (cands : List (Fin m → Bool)), cands ≠ [] → paretoFrontier cands ≠ []) ∧
    (∀ {m : Nat} (cands : List (Fin m → Bool)) (p : Fin m → Bool) (t : Fin m),
      p ∈ cands → p t = true → (∀ q, q ∈ cands → q t = true → q = p) →
      p ∈ paretoFrontier cands) ∧
    (∀ D : Nat,
      profilePopcount specialistProfile3 = 1 ∧
      profilePopcount decoyProfile3 = 2 ∧
      profilePopcount specialistProfile3 < profilePopcount decoyProfile3 ∧
      decoyProfile3 ∈ decoyPool D ∧
      specialistProfile3 ∈ paretoFrontier (decoyPool D)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m p ⟨_, t, hpt, hpf⟩
    rw [hpt] at hpf
    cases hpf
  · intro m p q r ⟨hSub1, _⟩ ⟨hSub2, t, hqt, hrt⟩
    exact ⟨fun u hu => hSub1 u (hSub2 u hu), t, hSub1 t hqt, hrt⟩
  · intro m cands hne
    cases cands with
    | nil => exact False.elim (hne rfl)
    | cons x xs =>
      rcases find_undominated_in_pool (x :: xs) m x (List.Mem.head xs) (Nat.sub_le m _) with ⟨y, hy⟩
      intro hNil
      rw [hNil] at hy
      cases hy
  · intro m cands p t hpIn hpt hUnique
    unfold paretoFrontier
    refine List.mem_filter.mpr ⟨hpIn, ?_⟩
    cases hAny : cands.any (fun q => profileDominatesB q p) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨q, hqIn, hqDom⟩
      have hDom := (profileDominatesB_iff q p).mp hqDom
      have hqt : q t = true := hDom.1 t hpt
      have hEq : q = p := hUnique q hqIn hqt
      subst hEq
      rcases hDom.2 with ⟨u, hpu, hpf⟩
      rw [hpu] at hpf
      cases hpf
  · intro D
    have hSpecIn : specialistProfile3 ∈ decoyPool D := List.Mem.head _
    have hDecIn : decoyProfile3 ∈ decoyPool D := List.Mem.tail _ (List.Mem.head _)
    have hUnique2 : ∀ q, q ∈ decoyPool D → q ⟨2, by decide⟩ = true → q = specialistProfile3 := by
      intro q hqIn hq2
      cases hqIn with
      | head => rfl
      | tail _ hRep =>
        have hEq := mem_replicate_eq hRep
        subst hEq
        cases hq2
    have hSurv : specialistProfile3 ∈ paretoFrontier (decoyPool D) := by
      unfold paretoFrontier
      refine List.mem_filter.mpr ⟨hSpecIn, ?_⟩
      cases hAny : (decoyPool D).any (fun q => profileDominatesB q specialistProfile3) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp hAny with ⟨q, hqIn, hqDom⟩
        have hDom := (profileDominatesB_iff q specialistProfile3).mp hqDom
        have hEq := hUnique2 q hqIn (hDom.1 ⟨2, by decide⟩ rfl)
        subst hEq
        rcases hDom.2 with ⟨u, hpu, hpf⟩
        rw [hpu] at hpf
        cases hpf
    exact ⟨by decide, by decide, by decide, hDecIn, hSurv⟩

end Link
