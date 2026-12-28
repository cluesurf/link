import Link.GameAndPolicy
import Link.RecursiveKernel

/-!
# Link.BoundedAdversaryAndHoldoutSecurity: Resource-Bounded Multi-Agent Escape and Procedural Holdout Generator-Inversion Security

This module resolves two structural questions in Link Theory:
1. **Resource-Bounded Strategic Multi-Agent Escape Beyond Omniscient Matching Pennies:**
   While `Link.adversarial_determinism_matching_pennies_obstruction` proves that an
   unbounded omniscient opponent with full simulation access forces `0` wins (`-T` payoff)
   against every deterministic strategy, a resource-bounded opponent restricted to the
   agent's last `w` actions (or to `M` internal states without source-code access) cannot
   maintain linear exploitation against a higher-order deterministic de Bruijn schedule.
   We construct exact balanced de Bruijn cycles for `w = 1` (period `4`) and `w = 2`
   (period `8`), prove exact zero cumulative regret (`payoff = 0`, exact `50%` Nash value)
   over every complete period against EVERY `1`-history and EVERY `2`-history opponent,
   prove the sharp capacity-asymmetry converse where matching the cycle's disambiguating
   order (`w = 2` vs period `4`, `w = 3` vs period `8`) restores exact `-T` exploitation,
   prove constructive finite-state pigeonhole state collision for every `M`-state opponent,
   and prove multi-agent co-adaptation payoff separation where a higher-memory deterministic
   meta-agent exploits every `1`-history opponent to achieve strictly positive linear payoff.
2. **Procedural Holdout Generator-Inversion Security Bound (Open Problem 10):**
   We formalize deterministic procedural holdout generator families indexed by secret keys
   `k : Fin (2 ^ keyBits)` coupled to `Link.runAdaptiveLadder` (Blum-Hardt 1-bit readout
   channel). Whenever `2 ^ keyBits > (T + 1) ^ K * bInv`, exact constructive counting over
   the `≤ (T + 1) ^ K` bounded-weight transcripts proves that at least
   `2 ^ keyBits - (T + 1) ^ K * bInv ≥ 1` secret keys remain strictly uninverted by ANY
   deterministic inversion solver within budget `bInv`, AND there exists an observed valid
   transcript whose consistent key fiber has size `> bInv` and contains a strictly
   uninverted consistent key (plus an exact transcript collision whenever `1 ≤ bInv`).
   Conversely, whenever `2 ^ keyBits ≤ bInv`, we exhibit a concrete procedural generator
   and deterministic inverter `invertSmallSeedGenerator` that recovers the exact key `k*`
   from the `keyBits`-round 1-bit Blum-Hardt Ladder transcript within budget `bInv`,
   scoring `100%` on every future batch from `k*` while collapsing to `0%` on a fresh
   independent key `kFresh ≠ k*`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero
classical choice, zero custom postulates, and zero native code evaluation.

Scope:
- `deBruijn1Cycle` (period `4`) and `deBruijn2Cycle` (period `8`) lifted to
  `AdaptiveStrategy Bool Bool` via `periodicStrategy` and evaluated under
  `GameAndPolicy.playHistory`, `GameAndPolicy.adaptiveCumulativePayoff`, and
  `GameAndPolicy.adaptiveMatchingPenniesWins`.
- Universal zero-regret per-period balance (`payoff = 0`, exact `50%` wins) and
  constant-offset payoff bounds (`≥ -1` for `w = 1` over full-period horizons `1 + 4 * m`,
  and `≥ -2` for `w = 2` over full-period horizons `2 + 8 * m`) against EVERY `1`-history
  opponent (`Bool → Bool`) and EVERY `2`-history opponent (`Bool × Bool → Bool`).
- Sharp capacity-asymmetry converse: concrete `2`-history opponent `exploitDeBruijn1`
  forces `0` wins and `-T` payoff against `deBruijn1Strategy`, and concrete `3`-history
  opponent `exploitDeBruijn2` forces `0` wins and `-T` payoff against `deBruijn2Strategy`.
- Constructive finite-state pigeonhole separation (`FiniteStateOpponent M`) for EVERY
  `M > 0`: within `M + 1` rounds, every `M`-state opponent repeats an internal state
  (`i < j ≤ M`), and every autonomous `M`-state clock opponent becomes strictly periodic
  with period `j - i ≤ M`, enabling a higher-memory observer to predict every action
  from round `M` onward.
- Concrete finite-memory `coAdaptiveMetaAgent` achieving strictly positive cumulative
  payoff (`≥ T - 6 > 0` for all `T ≥ 7`) against EVERY `1`-history opponent from
  observations alone (zero access to opponent code).
- Exact integer procedural holdout generator-inversion lower bound connected directly
  to `Link.blum_hardt_ladder_promotion_bound`, proving `≥ 2 ^ keyBits - (T + 1) ^ K * bInv`
  uninverted keys, a non-empty consistent uninverted key fiber, and transcript collision
  when `1 ≤ bInv`.
- Concrete small-seed procedural generator `smallSeedGenFamily` and deterministic
  inverter `invertSmallSeedGenerator` proving exact key recovery when `2 ^ keyBits ≤ bInv`,
  `100%` future holdout accuracy on `k*`, and `0%` accuracy on fresh key `kFresh ≠ k*`.

Does not prove:
- Cryptographic pseudorandomness or computational one-wayness assumptions (such as
  PRG/PRF indistinguishability under polynomial-time adversaries); the security lower
  bound is purely information-theoretic / combinatorial over exact integer key counts
  and bounded transcript cardinality `(T + 1) ^ K`.
- Zero-regret deterministic escape against adversaries with unbounded state or full
  white-box access to the agent's source code (which `GameAndPolicy` already proves
  impossible via `-T` exploitation).
- Generalized Nash equilibria for arbitrary non-zero-sum or continuous-action games
  outside Link Theory's strictly discrete, deterministic setting.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Resource-Bounded History Opponents, De Bruijn Cycles, and Sharp Capacity-Asymmetry Converse
-/

/-- Periodic deterministic strategy cycling through `cycle : List Bool` indexed by round number `hist.length`. -/
def periodicStrategy (cycle : List Bool) : AdaptiveStrategy Bool Bool :=
  fun hist => cycle.getD (hist.length % cycle.length) false

/-- Binary de Bruijn cycle `B(2, 2)` of order `2` and period `4`: every `1`-bit window occurs
    followed once by `false` and once by `true`. -/
def deBruijn1Cycle : List Bool :=
  [false, false, true, true]

/-- Binary de Bruijn cycle `B(2, 3)` of order `3` and period `8`: every `2`-bit window occurs
    followed once by `false` and once by `true`. -/
def deBruijn2Cycle : List Bool :=
  [false, false, false, true, false, true, true, true]

/-- Period-`4` deterministic Matching Pennies strategy built on `deBruijn1Cycle`. -/
def deBruijn1Strategy : AdaptiveStrategy Bool Bool :=
  periodicStrategy deBruijn1Cycle

/-- Period-`8` deterministic Matching Pennies strategy built on `deBruijn2Cycle`. -/
def deBruijn2Strategy : AdaptiveStrategy Bool Bool :=
  periodicStrategy deBruijn2Cycle

/-- Lift a bounded-history opponent reading strictly the last `w` agent actions
    `(hist.take w).map Prod.fst` into an `AdaptiveAdversary Bool Bool`. -/
def boundedHistoryAdversary (w : Nat) (opp : List Bool → Bool) : AdaptiveAdversary Bool Bool :=
  fun hist => opp ((hist.take w).map Prod.fst)

/-- Lift a `1`-history-window opponent `opp : Bool → Bool` (with warmup action `init0` on round `0`)
    into an `AdaptiveAdversary Bool Bool` observing strictly the agent's previous action. -/
def window1Adversary (init0 : Bool) (opp : Bool → Bool) : AdaptiveAdversary Bool Bool :=
  boundedHistoryAdversary 1 fun
    | [prev1] => opp prev1
    | _ => init0

/-- Lift a `2`-history-window opponent `opp : Bool × Bool → Bool` (with warmup actions `init0`, `init1`
    on rounds `0` and `1`) into an `AdaptiveAdversary Bool Bool` observing strictly the agent's last
    two actions `(a_{t-1}, a_{t-2})`. -/
def window2Adversary (init0 init1 : Bool) (opp : Bool × Bool → Bool) : AdaptiveAdversary Bool Bool :=
  boundedHistoryAdversary 2 fun
    | [prev1, prev2] => opp (prev1, prev2)
    | [_] => init1
    | _ => init0

/-- Lift a `3`-history-window opponent `opp : Bool × Bool × Bool → Bool` into an
    `AdaptiveAdversary Bool Bool` observing strictly the agent's last three actions
    `(a_{t-1}, a_{t-2}, a_{t-3})`. -/
def window3Adversary (init0 init1 init2 : Bool)
    (opp : Bool × Bool × Bool → Bool) : AdaptiveAdversary Bool Bool :=
  boundedHistoryAdversary 3 fun
    | [prev1, prev2, prev3] => opp (prev1, prev2, prev3)
    | [_, _] => init2
    | [_] => init1
    | _ => init0

/-- Window cumulative payoff of `π` against `adv` across the `len` consecutive rounds `[t0, t0 + len)`. -/
def windowPayoff (π : AdaptiveStrategy Bool Bool) (adv : AdaptiveAdversary Bool Bool)
    (t0 : Nat) : Nat → Int
  | 0 => 0
  | k + 1 =>
    let hist := playHistory π adv (t0 + k)
    windowPayoff π adv t0 k + matchingPenniesPayoff (π hist) (adv hist)

/-- Window win count of `π` against `adv` across the `len` consecutive rounds `[t0, t0 + len)`. -/
def windowWins (π : AdaptiveStrategy Bool Bool) (adv : AdaptiveAdversary Bool Bool)
    (t0 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let hist := playHistory π adv (t0 + k)
    windowWins π adv t0 k + (if π hist = adv hist then 1 else 0)

private theorem playHistory_length {A1 A2 : Type}
    (π : AdaptiveStrategy A1 A2) (adv : AdaptiveAdversary A1 A2) :
    ∀ t : Nat, (playHistory π adv t).length = t
  | 0 => rfl
  | t + 1 => by
    simp only [playHistory, List.length_cons, playHistory_length π adv t]

private theorem periodicStrategy_at (cycle : List Bool) (adv : AdaptiveAdversary Bool Bool) (t : Nat) :
    periodicStrategy cycle (playHistory (periodicStrategy cycle) adv t) =
      cycle.getD (t % cycle.length) false := by
  unfold periodicStrategy
  rw [playHistory_length]

private theorem playHistory_take1_periodic (cycle : List Bool)
    (adv : AdaptiveAdversary Bool Bool) (t : Nat) :
    ((playHistory (periodicStrategy cycle) adv (t + 1)).take 1).map Prod.fst =
      [cycle.getD (t % cycle.length) false] := by
  simp only [playHistory, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    periodicStrategy, playHistory_length]

private theorem playHistory_take2_periodic (cycle : List Bool)
    (adv : AdaptiveAdversary Bool Bool) (t : Nat) :
    ((playHistory (periodicStrategy cycle) adv (t + 2)).take 2).map Prod.fst =
      [cycle.getD ((t + 1) % cycle.length) false, cycle.getD (t % cycle.length) false] := by
  simp only [playHistory, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    periodicStrategy, List.length_cons, playHistory_length]

private theorem playHistory_take3_periodic (cycle : List Bool)
    (adv : AdaptiveAdversary Bool Bool) (t : Nat) :
    ((playHistory (periodicStrategy cycle) adv (t + 3)).take 3).map Prod.fst =
      [cycle.getD ((t + 2) % cycle.length) false,
       cycle.getD ((t + 1) % cycle.length) false,
       cycle.getD (t % cycle.length) false] := by
  simp only [playHistory, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    periodicStrategy, List.length_cons, playHistory_length]

private theorem window1Adversary_periodic_at (cycle : List Bool) (init0 : Bool)
    (opp : Bool → Bool) (t : Nat) :
    window1Adversary init0 opp (playHistory (periodicStrategy cycle) (window1Adversary init0 opp) (t + 1)) =
      opp (cycle.getD (t % cycle.length) false) := by
  change (match ((playHistory (periodicStrategy cycle) (window1Adversary init0 opp) (t + 1)).take 1).map Prod.fst with
    | [prev1] => opp prev1
    | _ => init0) = opp (cycle.getD (t % cycle.length) false)
  rw [playHistory_take1_periodic]

private theorem window2Adversary_periodic_at (cycle : List Bool) (init0 init1 : Bool)
    (opp : Bool × Bool → Bool) (t : Nat) :
    window2Adversary init0 init1 opp
      (playHistory (periodicStrategy cycle) (window2Adversary init0 init1 opp) (t + 2)) =
      opp (cycle.getD ((t + 1) % cycle.length) false, cycle.getD (t % cycle.length) false) := by
  change (match ((playHistory (periodicStrategy cycle) (window2Adversary init0 init1 opp) (t + 2)).take 2).map Prod.fst with
    | [prev1, prev2] => opp (prev1, prev2)
    | [_] => init1
    | _ => init0) = _
  rw [playHistory_take2_periodic]

private theorem window3Adversary_periodic_at (cycle : List Bool) (init0 init1 init2 : Bool)
    (opp : Bool × Bool × Bool → Bool) (t : Nat) :
    window3Adversary init0 init1 init2 opp
      (playHistory (periodicStrategy cycle) (window3Adversary init0 init1 init2 opp) (t + 3)) =
      opp (cycle.getD ((t + 2) % cycle.length) false,
           cycle.getD ((t + 1) % cycle.length) false,
           cycle.getD (t % cycle.length) false) := by
  change (match ((playHistory (periodicStrategy cycle) (window3Adversary init0 init1 init2 opp) (t + 3)).take 3).map Prod.fst with
    | [prev1, prev2, prev3] => opp (prev1, prev2, prev3)
    | [_, _] => init2
    | [_] => init1
    | _ => init0) = _
  rw [playHistory_take3_periodic]

private theorem windowPayoff_add (π : AdaptiveStrategy Bool Bool) (adv : AdaptiveAdversary Bool Bool)
    (t0 a b : Nat) :
    windowPayoff π adv t0 (a + b) = windowPayoff π adv t0 a + windowPayoff π adv (t0 + a) b := by
  induction b with
  | zero =>
    simp [windowPayoff]
  | succ k ih =>
    have hEq : t0 + (a + k) = (t0 + a) + k := by omega
    rw [Nat.add_succ]
    dsimp only [windowPayoff]
    rw [ih, hEq]
    omega

private theorem windowWins_add (π : AdaptiveStrategy Bool Bool) (adv : AdaptiveAdversary Bool Bool)
    (t0 a b : Nat) :
    windowWins π adv t0 (a + b) = windowWins π adv t0 a + windowWins π adv (t0 + a) b := by
  induction b with
  | zero =>
    simp [windowWins]
  | succ k ih =>
    have hEq : t0 + (a + k) = (t0 + a) + k := by omega
    rw [Nat.add_succ]
    dsimp only [windowWins]
    rw [ih, hEq]
    omega

private theorem adaptiveCumulativePayoff_split (π : AdaptiveStrategy Bool Bool)
    (adv : AdaptiveAdversary Bool Bool) (t0 len : Nat) :
    adaptiveCumulativePayoff matchingPenniesPayoff π adv (t0 + len) =
      adaptiveCumulativePayoff matchingPenniesPayoff π adv t0 + windowPayoff π adv t0 len := by
  induction len with
  | zero =>
    simp [windowPayoff]
  | succ k ih =>
    rw [Nat.add_succ]
    dsimp only [adaptiveCumulativePayoff, windowPayoff]
    rw [ih]
    omega

private theorem adaptiveMatchingPenniesWins_split (π : AdaptiveStrategy Bool Bool)
    (adv : AdaptiveAdversary Bool Bool) (t0 len : Nat) :
    adaptiveMatchingPenniesWins π adv (t0 + len) =
      adaptiveMatchingPenniesWins π adv t0 + windowWins π adv t0 len := by
  induction len with
  | zero =>
    simp [windowWins]
  | succ k ih =>
    rw [Nat.add_succ]
    dsimp only [adaptiveMatchingPenniesWins, windowWins]
    rw [ih]
    omega

private theorem deBruijn1_table_eval (r : Nat) (hr : r < 4) (o0 o1 : Bool) :
    let step (c : Nat) : Bool := deBruijn1Cycle.getD ((r + c) % 4) false
    let f (b : Bool) : Bool := if b then o1 else o0
    ((((0 +
        matchingPenniesPayoff (step 1) (f (step 0))) +
        matchingPenniesPayoff (step 2) (f (step 1))) +
        matchingPenniesPayoff (step 3) (f (step 2))) +
        matchingPenniesPayoff (step 4) (f (step 3))) = 0 ∧
    ((((0 +
        (if step 1 = f (step 0) then 1 else 0)) +
        (if step 2 = f (step 1) then 1 else 0)) +
        (if step 3 = f (step 2) then 1 else 0)) +
        (if step 4 = f (step 3) then 1 else 0)) = 2 := by
  dsimp only
  match r with
  | 0 | 1 | 2 | 3 =>
    cases o0 <;> cases o1 <;> exact ⟨rfl, rfl⟩
  | _ + 4 => omega

private theorem deBruijn1_one_period_exact (init0 : Bool) (opp : Bool → Bool) (t0 : Nat) (ht0 : 1 ≤ t0) :
    let adv := window1Adversary init0 opp
    windowPayoff deBruijn1Strategy adv t0 4 = 0 ∧
    windowWins deBruijn1Strategy adv t0 4 = 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, t0 = u + 1 := ⟨t0 - 1, by omega⟩
  let adv := window1Adversary init0 opp
  have hAct : ∀ k : Nat,
      deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + k)) =
        deBruijn1Cycle.getD ((u % 4 + (k + 1)) % 4) false := by
    intro k
    change periodicStrategy deBruijn1Cycle (playHistory (periodicStrategy deBruijn1Cycle) adv (u + 1 + k)) = _
    rw [periodicStrategy_at deBruijn1Cycle adv (u + 1 + k)]
    have hM : (u + 1 + k) % 4 = (u % 4 + (k + 1)) % 4 := by omega
    change deBruijn1Cycle.getD ((u + 1 + k) % 4) false = _
    rw [hM]
  have hOppEq : ∀ b : Bool, opp b = if b then opp true else opp false := fun b => by
    cases b <;> rfl
  have hOpp : ∀ k : Nat,
      adv (playHistory deBruijn1Strategy adv (u + 1 + k)) =
        if deBruijn1Cycle.getD ((u % 4 + k) % 4) false then opp true else opp false := by
    intro k
    have hIdx : u + 1 + k = (u + k) + 1 := by omega
    change window1Adversary init0 opp
      (playHistory (periodicStrategy deBruijn1Cycle) (window1Adversary init0 opp) (u + 1 + k)) = _
    rw [hIdx, window1Adversary_periodic_at deBruijn1Cycle init0 opp (u + k), hOppEq]
    have hM0 : (u + k) % 4 = (u % 4 + k) % 4 := by omega
    change (if deBruijn1Cycle.getD ((u + k) % 4) false then opp true else opp false) = _
    rw [hM0]
  dsimp only [windowPayoff, windowWins]
  change ((((0 +
      matchingPenniesPayoff (deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 0)))
        (adv (playHistory deBruijn1Strategy adv (u + 1 + 0)))) +
      matchingPenniesPayoff (deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 1)))
        (adv (playHistory deBruijn1Strategy adv (u + 1 + 1)))) +
      matchingPenniesPayoff (deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 2)))
        (adv (playHistory deBruijn1Strategy adv (u + 1 + 2)))) +
      matchingPenniesPayoff (deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 3)))
        (adv (playHistory deBruijn1Strategy adv (u + 1 + 3)))) = 0 ∧
    ((((0 +
      (if deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 0)) =
          adv (playHistory deBruijn1Strategy adv (u + 1 + 0)) then 1 else 0)) +
      (if deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 1)) =
          adv (playHistory deBruijn1Strategy adv (u + 1 + 1)) then 1 else 0)) +
      (if deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 2)) =
          adv (playHistory deBruijn1Strategy adv (u + 1 + 2)) then 1 else 0)) +
      (if deBruijn1Strategy (playHistory deBruijn1Strategy adv (u + 1 + 3)) =
          adv (playHistory deBruijn1Strategy adv (u + 1 + 3)) then 1 else 0)) = 2
  rw [hAct 0, hAct 1, hAct 2, hAct 3, hOpp 0, hOpp 1, hOpp 2, hOpp 3]
  exact deBruijn1_table_eval (u % 4) (Nat.mod_lt u (by decide)) (opp false) (opp true)

private theorem deBruijn1_multi_period_exact (init0 : Bool) (opp : Bool → Bool) (t0 : Nat)
    (ht0 : 1 ≤ t0) :
    ∀ m : Nat,
      windowPayoff deBruijn1Strategy (window1Adversary init0 opp) t0 (4 * m) = 0 ∧
      windowWins deBruijn1Strategy (window1Adversary init0 opp) t0 (4 * m) = 2 * m
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    have hMul : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [hMul, windowPayoff_add, windowWins_add]
    rcases deBruijn1_multi_period_exact init0 opp t0 ht0 m with ⟨hP, hW⟩
    rcases deBruijn1_one_period_exact init0 opp (t0 + 4 * m) (by omega) with ⟨hP1, hW1⟩
    rw [hP, hW, hP1, hW1]
    exact ⟨by omega, by omega⟩

private theorem deBruijn1_from_zero_exact (init0 : Bool) (opp : Bool → Bool) (m : Nat) :
    let adv := window1Adversary init0 opp
    adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy adv (1 + 4 * m) =
      matchingPenniesPayoff false init0 ∧
    (-1 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy adv (1 + 4 * m) ∧
    2 * m ≤ adaptiveMatchingPenniesWins deBruijn1Strategy adv (1 + 4 * m) := by
  dsimp only
  rw [adaptiveCumulativePayoff_split, adaptiveMatchingPenniesWins_split]
  rcases deBruijn1_multi_period_exact init0 opp 1 (Nat.le_refl 1) m with ⟨hP, hW⟩
  rw [hP, hW]
  have hBaseP : adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy
      (window1Adversary init0 opp) 1 = matchingPenniesPayoff false init0 := by
    cases init0 <;> rfl
  rw [hBaseP]
  refine ⟨by omega, ?_, by omega⟩
  cases init0 <;> decide

private theorem deBruijn2_table_eval (r : Nat) (hr : r < 8) (o00 o01 o10 o11 : Bool) :
    let step (c : Nat) : Bool := deBruijn2Cycle.getD ((r + c) % 8) false
    let f (p : Bool × Bool) : Bool :=
      match p with
      | (false, false) => o00
      | (false, true) => o01
      | (true, false) => o10
      | (true, true) => o11
    ((((((((0 +
        matchingPenniesPayoff (step 2) (f (step 1, step 0))) +
        matchingPenniesPayoff (step 3) (f (step 2, step 1))) +
        matchingPenniesPayoff (step 4) (f (step 3, step 2))) +
        matchingPenniesPayoff (step 5) (f (step 4, step 3))) +
        matchingPenniesPayoff (step 6) (f (step 5, step 4))) +
        matchingPenniesPayoff (step 7) (f (step 6, step 5))) +
        matchingPenniesPayoff (step 8) (f (step 7, step 6))) +
        matchingPenniesPayoff (step 9) (f (step 8, step 7))) = 0 ∧
    ((((((((0 +
        (if step 2 = f (step 1, step 0) then 1 else 0)) +
        (if step 3 = f (step 2, step 1) then 1 else 0)) +
        (if step 4 = f (step 3, step 2) then 1 else 0)) +
        (if step 5 = f (step 4, step 3) then 1 else 0)) +
        (if step 6 = f (step 5, step 4) then 1 else 0)) +
        (if step 7 = f (step 6, step 5) then 1 else 0)) +
        (if step 8 = f (step 7, step 6) then 1 else 0)) +
        (if step 9 = f (step 8, step 7) then 1 else 0)) = 4 := by
  dsimp only
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    cases o00 <;> cases o01 <;> cases o10 <;> cases o11 <;> exact ⟨rfl, rfl⟩
  | _ + 8 => omega

private theorem deBruijn2_one_period_exact (init0 init1 : Bool) (opp : Bool × Bool → Bool)
    (t0 : Nat) (ht0 : 2 ≤ t0) :
    let adv := window2Adversary init0 init1 opp
    windowPayoff deBruijn2Strategy adv t0 8 = 0 ∧
    windowWins deBruijn2Strategy adv t0 8 = 4 := by
  obtain ⟨u, rfl⟩ : ∃ u, t0 = u + 2 := ⟨t0 - 2, by omega⟩
  let adv := window2Adversary init0 init1 opp
  have hAct : ∀ k : Nat,
      deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + k)) =
        deBruijn2Cycle.getD ((u % 8 + (k + 2)) % 8) false := by
    intro k
    change periodicStrategy deBruijn2Cycle (playHistory (periodicStrategy deBruijn2Cycle) adv (u + 2 + k)) = _
    rw [periodicStrategy_at deBruijn2Cycle adv (u + 2 + k)]
    have hM : (u + 2 + k) % 8 = (u % 8 + (k + 2)) % 8 := by omega
    change deBruijn2Cycle.getD ((u + 2 + k) % 8) false = _
    rw [hM]
  have hOppEq : ∀ p : Bool × Bool,
      opp p = match p with
        | (false, false) => opp (false, false)
        | (false, true) => opp (false, true)
        | (true, false) => opp (true, false)
        | (true, true) => opp (true, true) := fun ⟨b1, b2⟩ => by
    cases b1 <;> cases b2 <;> rfl
  have hOpp : ∀ k : Nat,
      adv (playHistory deBruijn2Strategy adv (u + 2 + k)) =
        match (deBruijn2Cycle.getD ((u % 8 + (k + 1)) % 8) false,
               deBruijn2Cycle.getD ((u % 8 + k) % 8) false) with
        | (false, false) => opp (false, false)
        | (false, true) => opp (false, true)
        | (true, false) => opp (true, false)
        | (true, true) => opp (true, true) := by
    intro k
    have hIdx : u + 2 + k = (u + k) + 2 := by omega
    change window2Adversary init0 init1 opp
      (playHistory (periodicStrategy deBruijn2Cycle) (window2Adversary init0 init1 opp) (u + 2 + k)) = _
    rw [hIdx, window2Adversary_periodic_at deBruijn2Cycle init0 init1 opp (u + k), hOppEq]
    have hM1 : (u + k + 1) % 8 = (u % 8 + (k + 1)) % 8 := by omega
    have hM0 : (u + k) % 8 = (u % 8 + k) % 8 := by omega
    change (match (deBruijn2Cycle.getD ((u + k + 1) % 8) false, deBruijn2Cycle.getD ((u + k) % 8) false) with
      | (false, false) => opp (false, false)
      | (false, true) => opp (false, true)
      | (true, false) => opp (true, false)
      | (true, true) => opp (true, true)) = _
    rw [hM1, hM0]
  dsimp only [windowPayoff, windowWins]
  change ((((((((0 +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 0)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 0)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 1)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 1)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 2)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 2)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 3)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 3)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 4)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 4)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 5)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 5)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 6)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 6)))) +
      matchingPenniesPayoff (deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 7)))
        (adv (playHistory deBruijn2Strategy adv (u + 2 + 7)))) = 0 ∧
    ((((((((0 +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 0)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 0)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 1)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 1)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 2)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 2)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 3)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 3)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 4)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 4)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 5)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 5)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 6)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 6)) then 1 else 0)) +
      (if deBruijn2Strategy (playHistory deBruijn2Strategy adv (u + 2 + 7)) =
          adv (playHistory deBruijn2Strategy adv (u + 2 + 7)) then 1 else 0)) = 4
  rw [hAct 0, hAct 1, hAct 2, hAct 3, hAct 4, hAct 5, hAct 6, hAct 7,
      hOpp 0, hOpp 1, hOpp 2, hOpp 3, hOpp 4, hOpp 5, hOpp 6, hOpp 7]
  exact deBruijn2_table_eval (u % 8) (Nat.mod_lt u (by decide))
    (opp (false, false)) (opp (false, true)) (opp (true, false)) (opp (true, true))

private theorem deBruijn2_multi_period_exact (init0 init1 : Bool) (opp : Bool × Bool → Bool)
    (t0 : Nat) (ht0 : 2 ≤ t0) :
    ∀ m : Nat,
      windowPayoff deBruijn2Strategy (window2Adversary init0 init1 opp) t0 (8 * m) = 0 ∧
      windowWins deBruijn2Strategy (window2Adversary init0 init1 opp) t0 (8 * m) = 4 * m
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    have hMul : 8 * (m + 1) = 8 * m + 8 := by omega
    rw [hMul, windowPayoff_add, windowWins_add]
    rcases deBruijn2_multi_period_exact init0 init1 opp t0 ht0 m with ⟨hP, hW⟩
    rcases deBruijn2_one_period_exact init0 init1 opp (t0 + 8 * m) (by omega) with ⟨hP1, hW1⟩
    rw [hP, hW, hP1, hW1]
    exact ⟨by omega, by omega⟩

private theorem deBruijn2_from_zero_exact (init0 init1 : Bool) (opp : Bool × Bool → Bool) (m : Nat) :
    let adv := window2Adversary init0 init1 opp
    adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy adv (2 + 8 * m) =
      matchingPenniesPayoff false init0 + matchingPenniesPayoff false init1 ∧
    (-2 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy adv (2 + 8 * m) ∧
    4 * m ≤ adaptiveMatchingPenniesWins deBruijn2Strategy adv (2 + 8 * m) := by
  dsimp only
  rw [adaptiveCumulativePayoff_split, adaptiveMatchingPenniesWins_split]
  rcases deBruijn2_multi_period_exact init0 init1 opp 2 (Nat.le_refl 2) m with ⟨hP, hW⟩
  rw [hP, hW]
  have hBaseP : adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy
      (window2Adversary init0 init1 opp) 2 =
      matchingPenniesPayoff false init0 + matchingPenniesPayoff false init1 := by
    cases init0 <;> cases init1 <;> rfl
  rw [hBaseP]
  refine ⟨by omega, ?_, by omega⟩
  cases init0 <;> cases init1 <;> decide

/-- Sharp capacity-asymmetry converse for `deBruijn1Strategy`: a `2`-history-window opponent
    exploits `a_t = !a_{t-2}` by playing `a_{t-2}` on every round `t ≥ 2` (and `true` on rounds `0, 1`). -/
def exploitDeBruijn1 : AdaptiveAdversary Bool Bool :=
  window2Adversary true true (fun (_, prev2) => prev2)

/-- Exact mismatch rule for `deBruijn2Cycle`: given `(a_{t-1}, a_{t-2}, a_{t-3})`, emits the
    negation of the uniquely determined next bit in `[0, 0, 0, 1, 0, 1, 1, 1]`. -/
def exploitDeBruijn2Rule : Bool × Bool × Bool → Bool
  | (false, false, false) => false
  | (true, false, false) => true
  | (false, true, false) => false
  | (true, false, true) => false
  | (true, true, false) => false
  | (true, true, true) => true
  | (false, true, true) => true
  | (false, false, true) => true

/-- Sharp capacity-asymmetry converse for `deBruijn2Strategy`: a `3`-history-window opponent
    mismatches `deBruijn2Strategy` on every round `t ≥ 0`. -/
def exploitDeBruijn2 : AdaptiveAdversary Bool Bool :=
  window3Adversary true true true exploitDeBruijn2Rule

private theorem exploitDeBruijn1_round (t : Nat) :
    let hist := playHistory deBruijn1Strategy exploitDeBruijn1 t
    deBruijn1Strategy hist ≠ exploitDeBruijn1 hist ∧
    matchingPenniesPayoff (deBruijn1Strategy hist) (exploitDeBruijn1 hist) = -1 := by
  dsimp only
  match t with
  | 0 => exact ⟨by decide, rfl⟩
  | 1 => exact ⟨by decide, rfl⟩
  | u + 2 =>
    have hA := periodicStrategy_at deBruijn1Cycle exploitDeBruijn1 (u + 2)
    have hO := window2Adversary_periodic_at deBruijn1Cycle true true (fun (_, prev2) => prev2) u
    change periodicStrategy deBruijn1Cycle (playHistory (periodicStrategy deBruijn1Cycle) exploitDeBruijn1 (u + 2)) ≠
        exploitDeBruijn1 (playHistory (periodicStrategy deBruijn1Cycle) exploitDeBruijn1 (u + 2)) ∧
      matchingPenniesPayoff
        (periodicStrategy deBruijn1Cycle (playHistory (periodicStrategy deBruijn1Cycle) exploitDeBruijn1 (u + 2)))
        (exploitDeBruijn1 (playHistory (periodicStrategy deBruijn1Cycle) exploitDeBruijn1 (u + 2))) = -1
    rw [hA]
    change deBruijn1Cycle.getD ((u + 2) % 4) false ≠
        window2Adversary true true (fun (_, prev2) => prev2)
          (playHistory (periodicStrategy deBruijn1Cycle)
            (window2Adversary true true (fun (_, prev2) => prev2)) (u + 2)) ∧
      matchingPenniesPayoff (deBruijn1Cycle.getD ((u + 2) % 4) false)
        (window2Adversary true true (fun (_, prev2) => prev2)
          (playHistory (periodicStrategy deBruijn1Cycle)
            (window2Adversary true true (fun (_, prev2) => prev2)) (u + 2))) = -1
    rw [hO]
    have hLen : deBruijn1Cycle.length = 4 := rfl
    rw [hLen]
    have hMod : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    dsimp only
    rcases hMod with hm | hm | hm | hm
    · have h2 : (u + 2) % 4 = 2 := by omega
      rw [hm, h2]; exact ⟨by decide, rfl⟩
    · have h2 : (u + 2) % 4 = 3 := by omega
      rw [hm, h2]; exact ⟨by decide, rfl⟩
    · have h2 : (u + 2) % 4 = 0 := by omega
      rw [hm, h2]; exact ⟨by decide, rfl⟩
    · have h2 : (u + 2) % 4 = 1 := by omega
      rw [hm, h2]; exact ⟨by decide, rfl⟩

private theorem exploitDeBruijn1_total (T : Nat) :
    adaptiveMatchingPenniesWins deBruijn1Strategy exploitDeBruijn1 T = 0 ∧
    adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy exploitDeBruijn1 T = -(T : Int) := by
  induction T with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hW, hP⟩
    rcases exploitDeBruijn1_round k with ⟨hNe, hPay⟩
    dsimp only [adaptiveMatchingPenniesWins, adaptiveCumulativePayoff]
    rw [hW, hP, hPay]
    refine ⟨?_, by omega⟩
    simp only [hNe, ↓reduceIte]

private theorem exploitDeBruijn2_round (t : Nat) :
    let hist := playHistory deBruijn2Strategy exploitDeBruijn2 t
    deBruijn2Strategy hist ≠ exploitDeBruijn2 hist ∧
    matchingPenniesPayoff (deBruijn2Strategy hist) (exploitDeBruijn2 hist) = -1 := by
  dsimp only
  match t with
  | 0 => exact ⟨by decide, rfl⟩
  | 1 => exact ⟨by decide, rfl⟩
  | 2 => exact ⟨by decide, rfl⟩
  | u + 3 =>
    have hA := periodicStrategy_at deBruijn2Cycle exploitDeBruijn2 (u + 3)
    have hO := window3Adversary_periodic_at deBruijn2Cycle true true true exploitDeBruijn2Rule u
    change periodicStrategy deBruijn2Cycle (playHistory (periodicStrategy deBruijn2Cycle) exploitDeBruijn2 (u + 3)) ≠
        exploitDeBruijn2 (playHistory (periodicStrategy deBruijn2Cycle) exploitDeBruijn2 (u + 3)) ∧
      matchingPenniesPayoff
        (periodicStrategy deBruijn2Cycle (playHistory (periodicStrategy deBruijn2Cycle) exploitDeBruijn2 (u + 3)))
        (exploitDeBruijn2 (playHistory (periodicStrategy deBruijn2Cycle) exploitDeBruijn2 (u + 3))) = -1
    rw [hA]
    change deBruijn2Cycle.getD ((u + 3) % 8) false ≠
        window3Adversary true true true exploitDeBruijn2Rule
          (playHistory (periodicStrategy deBruijn2Cycle)
            (window3Adversary true true true exploitDeBruijn2Rule) (u + 3)) ∧
      matchingPenniesPayoff (deBruijn2Cycle.getD ((u + 3) % 8) false)
        (window3Adversary true true true exploitDeBruijn2Rule
          (playHistory (periodicStrategy deBruijn2Cycle)
            (window3Adversary true true true exploitDeBruijn2Rule) (u + 3))) = -1
    rw [hO]
    have hLen : deBruijn2Cycle.length = 8 := rfl
    rw [hLen]
    have hMod :
        u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
        u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
    rcases hMod with hm | hm | hm | hm | hm | hm | hm | hm
    · have h1 : (u + 1) % 8 = 1 := by omega
      have h2 : (u + 2) % 8 = 2 := by omega
      have h3 : (u + 3) % 8 = 3 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 2 := by omega
      have h2 : (u + 2) % 8 = 3 := by omega
      have h3 : (u + 3) % 8 = 4 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 3 := by omega
      have h2 : (u + 2) % 8 = 4 := by omega
      have h3 : (u + 3) % 8 = 5 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 4 := by omega
      have h2 : (u + 2) % 8 = 5 := by omega
      have h3 : (u + 3) % 8 = 6 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 5 := by omega
      have h2 : (u + 2) % 8 = 6 := by omega
      have h3 : (u + 3) % 8 = 7 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 6 := by omega
      have h2 : (u + 2) % 8 = 7 := by omega
      have h3 : (u + 3) % 8 = 0 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 7 := by omega
      have h2 : (u + 2) % 8 = 0 := by omega
      have h3 : (u + 3) % 8 = 1 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩
    · have h1 : (u + 1) % 8 = 0 := by omega
      have h2 : (u + 2) % 8 = 1 := by omega
      have h3 : (u + 3) % 8 = 2 := by omega
      rw [hm, h1, h2, h3]; exact ⟨by decide, rfl⟩

private theorem exploitDeBruijn2_total (T : Nat) :
    adaptiveMatchingPenniesWins deBruijn2Strategy exploitDeBruijn2 T = 0 ∧
    adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy exploitDeBruijn2 T = -(T : Int) := by
  induction T with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hW, hP⟩
    rcases exploitDeBruijn2_round k with ⟨hNe, hPay⟩
    dsimp only [adaptiveMatchingPenniesWins, adaptiveCumulativePayoff]
    rw [hW, hP, hPay]
    refine ⟨?_, by omega⟩
    simp only [hNe, ↓reduceIte]

/-!
## 2. Constructive Finite-State Pigeonhole Separation and Multi-Agent Co-Adaptation Payoff Separation
-/

/-- Finite-state opponent with `M` internal states, initial state `init`, reactive transition
    function `trans : Fin M → Bool → Fin M`, and Moore action readout `act : Fin M → Bool`. -/
structure FiniteStateOpponent (M : Nat) where
  init : Fin M
  trans : Fin M → Bool → Fin M
  act : Fin M → Bool

/-- Internal state of `adv : FiniteStateOpponent M` at round `t` under agent action stream `seq`. -/
def fsmRunState {M : Nat} (adv : FiniteStateOpponent M) (seq : Nat → Bool) : Nat → Fin M
  | 0 => adv.init
  | t + 1 => adv.trans (fsmRunState adv seq t) (seq t)

/-- Constructive boolean membership test using only `DecidableEq α`. -/
def memBool {α : Type} [DecidableEq α] (l : List α) (x : α) : Bool :=
  match l with
  | [] => false
  | y :: ys => if y = x then true else memBool ys x

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), memBool l x = true ↔ x ∈ l
  | [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | y :: ys, x => by
    unfold memBool
    split
    · rename_i hEq
      subst hEq
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · rename_i hNe
      constructor
      · intro hIn
        exact List.mem_cons_of_mem y ((memBool_eq_true_iff ys x).mp hIn)
      · intro hIn
        cases hIn with
        | head => exact False.elim (hNe rfl)
        | tail _ hTail => exact (memBool_eq_true_iff ys x).mpr hTail

/-- Constructive single-occurrence removal using only `DecidableEq α`. -/
def eraseOnce {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: eraseOnce a ys

private theorem length_eraseOnce_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (v : List α), a ∈ v → (eraseOnce a v).length + 1 = v.length
  | [], h => by cases h
  | y :: ys, h => by
    unfold eraseOnce
    split
    · rfl
    · rename_i hNe
      cases h with
      | head => exact False.elim (hNe rfl)
      | tail _ hIn =>
        have ih := length_eraseOnce_of_mem a ys hIn
        simp only [List.length_cons]
        omega

private theorem mem_eraseOnce_of_ne {α : Type} [DecidableEq α] {a x : α} (hxNe : x ≠ a) :
    ∀ (v : List α), x ∈ v → x ∈ eraseOnce a v
  | [], h => by cases h
  | y :: ys, h => by
    unfold eraseOnce
    split
    · rename_i hYa
      cases h with
      | head => exact False.elim (hxNe hYa)
      | tail _ hIn => exact hIn
    · cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem y (mem_eraseOnce_of_ne hxNe ys hIn)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (u v : List α), u.Nodup → (∀ x ∈ u, x ∈ v) → u.length ≤ v.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, v, hNd, hSub => by
    rcases List.nodup_cons.mp hNd with ⟨haNotIn, hNdRest⟩
    have haInV : a ∈ v := hSub a List.mem_cons_self
    have hRestSub : ∀ x ∈ rest, x ∈ eraseOnce a v := by
      intro x hx
      have hxNe : x ≠ a := fun hEq => haNotIn (hEq ▸ hx)
      exact mem_eraseOnce_of_ne hxNe v (hSub x (List.mem_cons_of_mem a hx))
    have hIH := nodup_length_le_of_subset rest (eraseOnce a v) hNdRest hRestSub
    have hEraseLen := length_eraseOnce_of_mem a v haInV
    simp only [List.length_cons]
    omega

private theorem exists_getElem?_of_mem {α : Type} :
    ∀ (l : List α) (a : α), a ∈ l → ∃ k : Nat, k < l.length ∧ l[k]? = some a
  | [], _, h => by cases h
  | x :: xs, a, h => by
    cases h with
    | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    | tail _ hIn =>
      rcases exists_getElem?_of_mem xs a hIn with ⟨k, hkLt, hkEq⟩
      exact ⟨k + 1, Nat.succ_lt_succ hkLt, hkEq⟩

private theorem exists_index_collision_of_not_nodup {α : Type} [DecidableEq α] :
    ∀ (u : List α), ¬ u.Nodup → ∃ i j : Nat, i < j ∧ j < u.length ∧ u[i]? = u[j]?
  | [], hNot => False.elim (hNot List.nodup_nil)
  | a :: rest, hNot => by
    by_cases haIn : a ∈ rest
    · rcases exists_getElem?_of_mem rest a haIn with ⟨k, hkLt, hkEq⟩
      refine ⟨0, k + 1, Nat.zero_lt_succ k, Nat.succ_lt_succ hkLt, ?_⟩
      change some a = rest[k]?
      exact hkEq.symm
    · have hRestNot : ¬ rest.Nodup := fun hNd => hNot (List.nodup_cons.mpr ⟨haIn, hNd⟩)
      rcases exists_index_collision_of_not_nodup rest hRestNot with ⟨i, j, hij, hjLt, hEq⟩
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hjLt, hEq⟩

private theorem fsm_pigeonhole_state_collision {M : Nat} (adv : FiniteStateOpponent M)
    (seq : Nat → Bool) :
    ∃ i j : Nat, i < j ∧ j ≤ M ∧
      fsmRunState adv seq i = fsmRunState adv seq j ∧
      adv.act (fsmRunState adv seq i) = adv.act (fsmRunState adv seq j) := by
  let trace : List (Fin M) := (List.range (M + 1)).map (fun t => fsmRunState adv seq t)
  have hLen : trace.length = M + 1 := by
    simp [trace]
  have hSub : ∀ x ∈ trace, x ∈ List.finRange M := fun x _ => List.mem_finRange x
  have hNotNd : ¬ trace.Nodup := by
    intro hNd
    have hLe := nodup_length_le_of_subset trace (List.finRange M) hNd hSub
    rw [hLen, List.length_finRange] at hLe
    omega
  rcases exists_index_collision_of_not_nodup trace hNotNd with ⟨i, j, hij, hjLt, hEq⟩
  rw [hLen] at hjLt
  have hiLt : i < M + 1 := Nat.lt_trans hij hjLt
  have hGetI : trace[i]? = some (fsmRunState adv seq i) := by
    simp [trace, hiLt]
  have hGetJ : trace[j]? = some (fsmRunState adv seq j) := by
    simp [trace, hjLt]
  rw [hGetI, hGetJ] at hEq
  injection hEq with hStEq
  exact ⟨i, j, hij, Nat.le_of_lt_succ hjLt, hStEq, congrArg adv.act hStEq⟩

private theorem fsm_autonomous_periodic {M : Nat} (adv : FiniteStateOpponent M)
    (hAuto : ∀ q b1 b2, adv.trans q b1 = adv.trans q b2) (seq : Nat → Bool) :
    ∃ i j : Nat, i < j ∧ j ≤ M ∧
      ∀ k : Nat,
        fsmRunState adv seq (i + k) = fsmRunState adv seq (j + k) ∧
        adv.act (fsmRunState adv seq (i + k)) = adv.act (fsmRunState adv seq (j + k)) := by
  rcases fsm_pigeonhole_state_collision adv seq with ⟨i, j, hij, hjLe, hStEq, _⟩
  refine ⟨i, j, hij, hjLe, ?_⟩
  have hAll : ∀ k : Nat, fsmRunState adv seq (i + k) = fsmRunState adv seq (j + k) := by
    intro k
    induction k with
    | zero => exact hStEq
    | succ r ih =>
      rw [Nat.add_succ, Nat.add_succ]
      dsimp only [fsmRunState]
      rw [ih]
      exact hAuto (fsmRunState adv seq (j + r)) (seq (i + r)) (seq (j + r))
  intro k
  exact ⟨hAll k, congrArg adv.act (hAll k)⟩

/-- Extract the opponent's recorded action at round `r` from the play history `hist`
    (which stores rounds in reverse chronological order). -/
def histOppActionAt (hist : List (Bool × Bool)) (r : Nat) : Bool :=
  (hist.reverse.getD r (false, false)).2

/-- Higher-memory deterministic co-adaptive meta-agent that observes ONLY opponent actions
    (zero source-code access):
    - Rounds `0, 1`: probes `false` to learn `b0 = opp(false)` at round `1`.
    - Round `2`: plays `b0` (guaranteed win against `opp(false)`).
    - Round `3`: plays `false` if `b0 = false` (winning immediately), or `false` while observing
      `b1 = opp(true)` at round `3` when `b0 = true`.
    - Rounds `t ≥ 4`: predicts `opp(a1_{t-1})` exactly using the observed `(b0, b1)` table
      (when `b0 = false`, `a1` stays `false` so `b0` matches every round; when `b0 = true`,
      both `b0 = hist[1].2` and `b1 = hist[3].2` are known from rounds `1` and `3`!). -/
def coAdaptiveMetaAgent : AdaptiveStrategy Bool Bool :=
  fun hist =>
    match hist with
    | [] => false
    | [_] => false
    | (_, b0) :: [_] => b0
    | (_, _) :: (_, _) :: [_] => false
    | (prevA1, _) :: _ =>
      let b0 := histOppActionAt hist 1
      let b1 := histOppActionAt hist 3
      if prevA1 then b1 else b0

private theorem playHistory_reverse_prefix {A1 A2 : Type}
    (π : AdaptiveStrategy A1 A2) (adv : AdaptiveAdversary A1 A2) (t : Nat) :
    (playHistory π adv (t + 1)).reverse =
      (playHistory π adv t).reverse ++
        [(π (playHistory π adv t), adv (playHistory π adv t))] := by
  simp [playHistory]

private theorem list_getD_append_left {α : Type} (l1 l2 : List α) (r : Nat) (d : α)
    (hr : r < l1.length) :
    (l1 ++ l2).getD r d = l1.getD r d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]

private theorem histOppActionAt_stable
    (π : AdaptiveStrategy Bool Bool) (adv : AdaptiveAdversary Bool Bool) (r : Nat) :
    ∀ (t : Nat), r < t →
      histOppActionAt (playHistory π adv t) r =
        adv (playHistory π adv r)
  | 0, h => by omega
  | t + 1, h => by
    unfold histOppActionAt
    rw [playHistory_reverse_prefix]
    have hLenRev : (playHistory π adv t).reverse.length = t := by
      rw [List.length_reverse, playHistory_length]
    by_cases hLt : r < t
    · rw [list_getD_append_left _ _ r (false, false) (hLenRev.symm ▸ hLt)]
      exact histOppActionAt_stable π adv r t hLt
    · have hrEq : r = t := by omega
      subst hrEq
      have hGet :
          ((playHistory π adv r).reverse ++
            [(π (playHistory π adv r), adv (playHistory π adv r))]).getD r (false, false) =
            (π (playHistory π adv r), adv (playHistory π adv r)) := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hLenRev, Nat.sub_self]
        rfl
      rw [hGet]

private theorem coAdaptiveMetaAgent_ge4 (a b c d : Bool × Bool) (rest : List (Bool × Bool)) :
    coAdaptiveMetaAgent (a :: b :: c :: d :: rest) =
      if a.1 then histOppActionAt (a :: b :: c :: d :: rest) 3
      else histOppActionAt (a :: b :: c :: d :: rest) 1 := rfl

private theorem playHistory_ge4_shape {A1 A2 : Type}
    (π : AdaptiveStrategy A1 A2) (adv : AdaptiveAdversary A1 A2) (k : Nat) :
    ∃ b c d rest,
      playHistory π adv (k + 4) =
        (π (playHistory π adv (k + 3)), adv (playHistory π adv (k + 3))) :: b :: c :: d :: rest :=
  ⟨_, _, _, playHistory π adv k, rfl⟩

private theorem coAdaptive_wins_from_four (init0 : Bool) (opp : Bool → Bool) :
    ∀ t : Nat,
      4 ≤ t →
      let adv := window1Adversary init0 opp
      let hist := playHistory coAdaptiveMetaAgent adv t
      coAdaptiveMetaAgent hist = adv hist ∧
      matchingPenniesPayoff (coAdaptiveMetaAgent hist) (adv hist) = 1 ∧
      (opp false = false → coAdaptiveMetaAgent hist = false) := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = 4 + k := ⟨t - 4, by omega⟩
  clear ht
  dsimp only
  have hOpp1 : window1Adversary init0 opp
      (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 1) = opp false := rfl
  have hAct2 : coAdaptiveMetaAgent
      (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 2) = opp false := by
    change coAdaptiveMetaAgent
      ((coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 1),
        window1Adversary init0 opp (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 1)) ::
       [(coAdaptiveMetaAgent [], window1Adversary init0 opp [])]) = opp false
    rw [hOpp1]
    rfl
  have hOpp3 : window1Adversary init0 opp
      (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 3) = opp (opp false) := by
    change opp (coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 2)) =
      opp (opp false)
    rw [hAct2]
  have hAct3 : coAdaptiveMetaAgent
      (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 3) = false := rfl
  induction k with
  | zero =>
    have hB0 : histOppActionAt (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) 1 = opp false := by
      rw [histOppActionAt_stable coAdaptiveMetaAgent (window1Adversary init0 opp) 1 4 (by decide), hOpp1]
    have hB1 : histOppActionAt (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) 3 = opp (opp false) := by
      rw [histOppActionAt_stable coAdaptiveMetaAgent (window1Adversary init0 opp) 3 4 (by decide), hOpp3]
    have hPrevA1 :
        coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) =
          if coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 3) then
            histOppActionAt (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) 3
          else
            histOppActionAt (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) 1 := rfl
    have hAdv4 :
        window1Adversary init0 opp (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) =
          opp (coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 3)) := rfl
    change coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) =
        window1Adversary init0 opp (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) ∧
      matchingPenniesPayoff
        (coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4))
        (window1Adversary init0 opp (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4)) = 1 ∧
      (opp false = false →
        coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) 4) = false)
    rw [hPrevA1, hAdv4, hAct3, hB0]
    refine ⟨rfl, ?_, fun hF => hF⟩
    cases opp false <;> rfl
  | succ r ih =>
    rcases ih with ⟨_, _, hPrevFalse⟩
    have hStepIdx : 4 + (r + 1) = (4 + r) + 1 := by omega
    rw [hStepIdx]
    have hB0 : histOppActionAt
        (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) ((4 + r) + 1)) 1 = opp false := by
      rw [histOppActionAt_stable coAdaptiveMetaAgent (window1Adversary init0 opp) 1 ((4 + r) + 1) (by omega), hOpp1]
    have hB1 : histOppActionAt
        (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) ((4 + r) + 1)) 3 = opp (opp false) := by
      rw [histOppActionAt_stable coAdaptiveMetaAgent (window1Adversary init0 opp) 3 ((4 + r) + 1) (by omega), hOpp3]
    have hAgentStep :
        coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) ((4 + r) + 1)) =
          if coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) (4 + r)) then
            histOppActionAt (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) ((4 + r) + 1)) 3
          else
            histOppActionAt (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) ((4 + r) + 1)) 1 := by
      rcases playHistory_ge4_shape coAdaptiveMetaAgent (window1Adversary init0 opp) (r + 1) with ⟨b, c, d, rest, hCons⟩
      have hEq4 : (4 + r) + 1 = (r + 1) + 4 := by omega
      have hEq3 : (r + 1) + 3 = 4 + r := by omega
      rw [hEq4, hCons, coAdaptiveMetaAgent_ge4, ← hCons, ← hEq4, hEq3]
    have hAdvStep :
        window1Adversary init0 opp (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) ((4 + r) + 1)) =
          opp (coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) (4 + r))) := rfl
    rw [hAgentStep, hAdvStep, hB0, hB1]
    cases hOf : opp false with
    | false =>
      have hPrevF : coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) (4 + r)) = false :=
        hPrevFalse hOf
      rw [hPrevF, hOf]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | true =>
      cases hPrev : coAdaptiveMetaAgent (playHistory coAdaptiveMetaAgent (window1Adversary init0 opp) (4 + r)) with
      | false =>
        rw [hOf]
        exact ⟨rfl, rfl, fun hC => by cases hC⟩
      | true =>
        refine ⟨rfl, ?_, fun hC => by cases hC⟩
        cases opp true <;> rfl

private theorem coAdaptive_base4_table (init0 o0 o1 : Bool) :
    let adv := window1Adversary init0 (fun b => if b then o1 else o0)
    (-2 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent adv 4 ∧
    1 ≤ adaptiveMatchingPenniesWins coAdaptiveMetaAgent adv 4 := by
  cases init0 <;> cases o0 <;> cases o1 <;> exact ⟨by decide, by decide⟩

private theorem coAdaptive_strictly_positive_payoff (init0 : Bool) (opp : Bool → Bool) (T : Nat)
    (hT : 7 ≤ T) :
    let adv := window1Adversary init0 opp
    (T : Int) - 6 ≤ adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent adv T ∧
    (0 : Int) < adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent adv T ∧
    T - 3 ≤ adaptiveMatchingPenniesWins coAdaptiveMetaAgent adv T := by
  dsimp only
  let adv := window1Adversary init0 opp
  have hOppFn : opp = fun b => if b then opp true else opp false := by
    funext b; cases b <;> rfl
  have hBase : (-2 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent adv 4 ∧
      1 ≤ adaptiveMatchingPenniesWins coAdaptiveMetaAgent adv 4 := by
    have h := coAdaptive_base4_table init0 (opp false) (opp true)
    dsimp only at h
    rw [← hOppFn] at h
    exact h
  have hTail : ∀ k : Nat,
      windowPayoff coAdaptiveMetaAgent adv 4 k = (k : Int) ∧
      windowWins coAdaptiveMetaAgent adv 4 k = k := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ r ih =>
      rcases ih with ⟨hP, hW⟩
      rcases coAdaptive_wins_from_four init0 opp (4 + r) (by omega) with ⟨hEq, hPay, _⟩
      dsimp only [windowPayoff, windowWins]
      rw [hP, hW, hPay]
      refine ⟨by omega, ?_⟩
      split
      · rfl
      · exact False.elim (by contradiction)
  have hSplit : T = 4 + (T - 4) := by omega
  have hPaySplit := adaptiveCumulativePayoff_split coAdaptiveMetaAgent adv 4 (T - 4)
  have hWinSplit := adaptiveMatchingPenniesWins_split coAdaptiveMetaAgent adv 4 (T - 4)
  rw [← hSplit] at hPaySplit hWinSplit
  rcases hTail (T - 4) with ⟨hTP, hTW⟩
  rw [hPaySplit, hWinSplit, hTP, hTW]
  refine ⟨by omega, by omega, by omega⟩

/-!
## 3. Procedural Holdout Generator-Inversion Security Bound and Small-Seed Overfitting Converse
-/

/-- Deterministic procedural holdout generator family indexed by secret keys `k : Fin (2 ^ keyBits)`,
    emitting a fresh holdout batch `genBatch k round` on each self-improvement round `round`. -/
structure GenFamily (keyBits : Nat) (Batch : Type) where
  genBatch : Fin (2 ^ keyBits) → Nat → Batch

/-- Deterministic key-inversion solver with explicit query/guess budget `bInv`: given an observed
    1-bit Blum-Hardt Ladder transcript `tr : List Bool`, emits at most `bInv` candidate key guesses. -/
structure InversionSolver (keyBits : Nat) (bInv : Nat) where
  guesses : List Bool → List (Fin (2 ^ keyBits))
  budgetOk : ∀ tr : List Bool, (guesses tr).length ≤ bInv

/-- Exact constructive pool of all valid length-`T` 1-bit Blum-Hardt Ladder transcripts with
    Hamming weight at most `K`. -/
def validLadderTranscripts (T K : Nat) : List (List Bool) :=
  (allTranscriptBits T).filter (fun b => decide (hammingWeight b ≤ K))

/-- All candidate keys ever emitted by `solver` across all valid bounded-weight transcripts. -/
def solverCoveredKeys {keyBits bInv : Nat} (T K : Nat)
    (solver : InversionSolver keyBits bInv) : List (Fin (2 ^ keyBits)) :=
  (validLadderTranscripts T K).flatMap solver.guesses

/-- Exact surviving set of secret keys never guessed by `solver` on ANY valid transcript. -/
def strictlyUninvertedKeys {keyBits bInv : Nat} (T K : Nat)
    (solver : InversionSolver keyBits bInv) : List (Fin (2 ^ keyBits)) :=
  let covered := solverCoveredKeys T K solver
  (List.finRange (2 ^ keyBits)).filter (fun k => !memBool covered k)

/-- Consistent key fiber: all secret keys `k : Fin (2 ^ keyBits)` whose `T`-round ladder
    transcript equals `tr`. -/
def consistentKeyFiber (keyBits : Nat) (transcriptOf : Fin (2 ^ keyBits) → List Bool)
    (tr : List Bool) : List (Fin (2 ^ keyBits)) :=
  (List.finRange (2 ^ keyBits)).filter (fun k => decide (transcriptOf k = tr))

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
    omega

private theorem filter_partition_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hNd => by
    rcases List.nodup_cons.mp hNd with ⟨hxNot, hNdXs⟩
    simp only [List.filter_cons]
    cases p x with
    | false => exact nodup_filter p xs hNdXs
    | true =>
      refine List.nodup_cons.mpr ⟨?_, nodup_filter p xs hNdXs⟩
      intro hIn
      exact hxNot (List.mem_filter.mp hIn).1

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hIn
      rcases List.mem_map.mp hIn with ⟨x, _, hxEq⟩
      have hVal := congrArg Fin.val hxEq
      exact Nat.succ_ne_zero x.val hVal
    · exact ih.map Fin.succ (fun _ _ hne hEq => hne (Fin.succ_inj.mp hEq))

private theorem list_sum_map_indicator {β : Type} [DecidableEq β] :
    ∀ (buckets : List β) (target : β),
      buckets.Nodup →
      target ∈ buckets →
      (buckets.map (fun b => if target = b then 1 else 0)).sum = 1
  | [], _, _, hIn => by cases hIn
  | b :: bs, target, hNd, hIn => by
    rcases List.nodup_cons.mp hNd with ⟨hbNot, hNdBs⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hEq : target = b
    · subst hEq
      have hZero : ∀ l : List β, target ∉ l → (l.map (fun x => if target = x then 1 else 0)).sum = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons y ys ih =>
          intro hNot
          have hNe : target ≠ y := fun h => hNot (h ▸ List.mem_cons_self)
          have hNotYs : target ∉ ys := fun h => hNot (List.mem_cons_of_mem y h)
          simp only [List.map_cons, List.sum_cons, hNe, ↓reduceIte, ih hNotYs]
      simp only [↓reduceIte, hZero bs hbNot]
    · have hInBs : target ∈ bs := by
        cases hIn with
        | head => exact False.elim (hEq rfl)
        | tail _ h => exact h
      simp only [hEq, ↓reduceIte, Nat.zero_add]
      exact list_sum_map_indicator bs target hNdBs hInBs

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_fiber_lengths {α β : Type} [DecidableEq β]
    (buckets : List β) (hNd : buckets.Nodup) (f : α → β) :
    ∀ (items : List α),
      (∀ x ∈ items, f x ∈ buckets) →
      (buckets.map (fun b => (items.filter (fun x => decide (f x = b))).length)).sum = items.length
  | [], _ => by
    have hZero : ∀ l : List β, (l.map (fun _ => 0)).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ xs ih => simp [ih]
    exact hZero buckets
  | x :: xs, hAll => by
    have hxIn : f x ∈ buckets := hAll x List.mem_cons_self
    have hXs : ∀ y ∈ xs, f y ∈ buckets := fun y hy => hAll y (List.mem_cons_of_mem x hy)
    have hStep :
        (buckets.map (fun b => ((x :: xs).filter (fun y => decide (f y = b))).length)) =
          buckets.map (fun b => (if f x = b then 1 else 0) + (xs.filter (fun y => decide (f y = b))).length) := by
      congr 1
      funext b
      simp only [List.filter_cons]
      by_cases hEq : f x = b
      · simp only [hEq, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hStep, list_sum_map_add, list_sum_map_indicator buckets (f x) hNd hxIn,
        sum_fiber_lengths buckets hNd f xs hXs]
    simp only [List.length_cons]
    omega

private theorem exists_bucket_gt_of_sum_gt {α : Type} (l : List α) (w : α → Nat) (B : Nat)
    (hGt : l.length * B < (l.map w).sum) :
    ∃ x ∈ l, B < w x := by
  induction l with
  | nil =>
    simp at hGt
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hGt
    by_cases hx : B < w x
    · exact ⟨x, List.mem_cons_self, hx⟩
    · have hTail : xs.length * B < (xs.map w).sum := by omega
      rcases ih hTail with ⟨y, hyIn, hyGt⟩
      exact ⟨y, List.mem_cons_of_mem x hyIn, hyGt⟩

private theorem getElem?_finRange_constructive :
    ∀ (n i : Nat) (hi : i < n), (List.finRange n)[i]? = some ⟨i, hi⟩
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, 0, _ => by
    rw [List.finRange_succ]
    rfl
  | n + 1, i + 1, hi => by
    rw [List.finRange_succ]
    change ((List.finRange n).map Fin.succ)[i]? = some ⟨i + 1, hi⟩
    rw [List.getElem?_map, getElem?_finRange_constructive n i (Nat.lt_of_succ_lt_succ hi)]
    rfl

private theorem generator_inversion_resistance_bound
    (keyBits maxScore delta s0 T bInv : Nat)
    (hDelta : 0 < delta) (hs0 : s0 ≤ maxScore)
    (proposeForKey : Fin (2 ^ keyBits) → List Bool → Nat)
    (solver : InversionSolver keyBits bInv)
    (hEntropy : (T + 1) ^ ((maxScore - s0) / delta) * bInv < 2 ^ keyBits) :
    let K := (maxScore - s0) / delta
    let transcriptOf : Fin (2 ^ keyBits) → List Bool :=
      fun k => (runAdaptiveLadder maxScore delta (proposeForKey k) T ⟨s0, 0, []⟩).transcript
    let uninv := strictlyUninvertedKeys T K solver
    2 ^ keyBits - (T + 1) ^ K * bInv ≤ uninv.length ∧
    1 ≤ uninv.length ∧
    (∃ kSurv : Fin (2 ^ keyBits),
      kSurv ∈ uninv ∧
      kSurv ∉ solver.guesses (transcriptOf kSurv)) ∧
    (∃ trStar : List Bool,
      trStar ∈ validLadderTranscripts T K ∧
      bInv < (consistentKeyFiber keyBits transcriptOf trStar).length ∧
      ∃ kCons : Fin (2 ^ keyBits),
        kCons ∈ consistentKeyFiber keyBits transcriptOf trStar ∧
        transcriptOf kCons = trStar ∧
        kCons ∉ solver.guesses trStar) ∧
    (1 ≤ bInv →
      ∃ k1 k2 : Fin (2 ^ keyBits), k1 ≠ k2 ∧ transcriptOf k1 = transcriptOf k2) := by
  dsimp only
  let K := (maxScore - s0) / delta
  let transcriptOf : Fin (2 ^ keyBits) → List Bool :=
    fun k => (runAdaptiveLadder maxScore delta (proposeForKey k) T ⟨s0, 0, []⟩).transcript
  have hLadder0 := blum_hardt_ladder_promotion_bound maxScore delta s0 hDelta hs0 (fun _ => 0) T
  have hPoolLen : (validLadderTranscripts T K).length ≤ (T + 1) ^ K := hLadder0.2.2.2.2.2.2.2.2.2.1
  have hPoolNd : (validLadderTranscripts T K).Nodup :=
    nodup_filter _ (allTranscriptBits T) hLadder0.2.2.2.2.2.2.2.2.1
  have hMemPool : ∀ k : Fin (2 ^ keyBits), transcriptOf k ∈ validLadderTranscripts T K := by
    intro k
    exact (blum_hardt_ladder_promotion_bound maxScore delta s0 hDelta hs0 (proposeForKey k) T).2.2.2.2.2.2.1
  let covered := solverCoveredKeys T K solver
  have hCoveredLen : covered.length ≤ (T + 1) ^ K * bInv := by
    have hFM : covered.length ≤ (validLadderTranscripts T K).length * bInv :=
      length_flatMap_le (validLadderTranscripts T K) solver.guesses bInv (fun tr _ => solver.budgetOk tr)
    exact Nat.le_trans hFM (Nat.mul_le_mul_right bInv hPoolLen)
  have hPart := filter_partition_length (List.finRange (2 ^ keyBits)) (fun k => memBool covered k)
  rw [List.length_finRange] at hPart
  have hHitLe : ((List.finRange (2 ^ keyBits)).filter (fun k => memBool covered k)).length ≤ covered.length := by
    apply nodup_length_le_of_subset _ covered
    · exact nodup_filter _ _ (finRange_nodup (2 ^ keyBits))
    · intro k hk
      exact (memBool_eq_true_iff covered k).mp (List.mem_filter.mp hk).2
  have hEntropyK : (T + 1) ^ K * bInv < 2 ^ keyBits := hEntropy
  have hUninvCount : 2 ^ keyBits - (T + 1) ^ K * bInv ≤ (strictlyUninvertedKeys T K solver).length := by
    change 2 ^ keyBits - (T + 1) ^ K * bInv ≤
      ((List.finRange (2 ^ keyBits)).filter (fun k => !memBool covered k)).length
    have hHitBound : ((List.finRange (2 ^ keyBits)).filter (fun k => memBool covered k)).length ≤
        (T + 1) ^ K * bInv := Nat.le_trans hHitLe hCoveredLen
    have hSumLe : 2 ^ keyBits ≤
        (T + 1) ^ K * bInv +
          ((List.finRange (2 ^ keyBits)).filter (fun k => !memBool covered k)).length :=
      Nat.le_trans (Nat.le_of_eq hPart.symm) (Nat.add_le_add_right hHitBound _)
    exact Nat.sub_le_of_le_add (Nat.add_comm _ _ ▸ hSumLe)
  have hUninvPos : 1 ≤ (strictlyUninvertedKeys T K solver).length := by
    have hPosDiff : 1 ≤ 2 ^ keyBits - (T + 1) ^ K * bInv := Nat.sub_pos_of_lt hEntropyK
    exact Nat.le_trans hPosDiff hUninvCount
  have hSurvEx : ∃ kSurv : Fin (2 ^ keyBits),
      kSurv ∈ strictlyUninvertedKeys T K solver ∧
      kSurv ∉ solver.guesses (transcriptOf kSurv) := by
    cases hList : strictlyUninvertedKeys T K solver with
    | nil =>
      rw [hList, List.length_nil] at hUninvPos
      exact False.elim (Nat.not_succ_le_zero 0 hUninvPos)
    | cons kSurv _ =>
      refine ⟨kSurv, List.mem_cons_self, ?_⟩
      intro hGuess
      have hMemUninv : kSurv ∈ strictlyUninvertedKeys T K solver := by
        rw [hList]; exact List.mem_cons_self
      have hNotCov : memBool covered kSurv = false := by
        have hFilt := (List.mem_filter.mp hMemUninv).2
        cases hC : memBool covered kSurv with
        | false => rfl
        | true => rw [hC] at hFilt; cases hFilt
      have hInCov : kSurv ∈ covered :=
        List.mem_flatMap.mpr ⟨transcriptOf kSurv, hMemPool kSurv, hGuess⟩
      have hCovTrue : memBool covered kSurv = true := (memBool_eq_true_iff covered kSurv).mpr hInCov
      rw [hCovTrue] at hNotCov
      cases hNotCov
  have hSumFibers :
      ((validLadderTranscripts T K).map
        (fun tr => (consistentKeyFiber keyBits transcriptOf tr).length)).sum = 2 ^ keyBits := by
    have h := sum_fiber_lengths (validLadderTranscripts T K) hPoolNd transcriptOf
      (List.finRange (2 ^ keyBits)) (fun k _ => hMemPool k)
    rw [List.length_finRange] at h
    exact h
  have hPoolMulLt : (validLadderTranscripts T K).length * bInv < 2 ^ keyBits :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bInv hPoolLen) hEntropyK
  have hFiberEx :
      ∃ trStar : List Bool,
        trStar ∈ validLadderTranscripts T K ∧
        bInv < (consistentKeyFiber keyBits transcriptOf trStar).length ∧
        ∃ kCons : Fin (2 ^ keyBits),
          kCons ∈ consistentKeyFiber keyBits transcriptOf trStar ∧
          transcriptOf kCons = trStar ∧
          kCons ∉ solver.guesses trStar := by
    rcases exists_bucket_gt_of_sum_gt (validLadderTranscripts T K)
      (fun tr => (consistentKeyFiber keyBits transcriptOf tr).length) bInv (hSumFibers.symm ▸ hPoolMulLt) with
      ⟨trStar, hTrIn, hFibGt⟩
    let fib := consistentKeyFiber keyBits transcriptOf trStar
    have hFibGt' : bInv < fib.length := hFibGt
    have hFibNd : fib.Nodup := nodup_filter _ _ (finRange_nodup (2 ^ keyBits))
    have hFibPart := filter_partition_length fib (fun k => memBool (solver.guesses trStar) k)
    have hFibHitLe : (fib.filter (fun k => memBool (solver.guesses trStar) k)).length ≤
        (solver.guesses trStar).length := by
      apply nodup_length_le_of_subset _ (solver.guesses trStar)
      · exact nodup_filter _ _ hFibNd
      · intro k hk
        exact (memBool_eq_true_iff (solver.guesses trStar) k).mp (List.mem_filter.mp hk).2
    have hGuessLe : (solver.guesses trStar).length ≤ bInv := solver.budgetOk trStar
    have hRemPos : 1 ≤ (fib.filter (fun k => !memBool (solver.guesses trStar) k)).length := by
      have hHitB : (fib.filter (fun k => memBool (solver.guesses trStar) k)).length ≤ bInv :=
        Nat.le_trans hFibHitLe hGuessLe
      have hSumLe : fib.length ≤ bInv + (fib.filter (fun k => !memBool (solver.guesses trStar) k)).length :=
        Nat.le_trans (Nat.le_of_eq hFibPart.symm) (Nat.add_le_add_right hHitB _)
      exact Nat.le_trans (Nat.sub_pos_of_lt hFibGt') (Nat.sub_le_of_le_add (Nat.add_comm _ _ ▸ hSumLe))
    cases hRem : fib.filter (fun k => !memBool (solver.guesses trStar) k) with
    | nil =>
      rw [hRem, List.length_nil] at hRemPos
      exact False.elim (Nat.not_succ_le_zero 0 hRemPos)
    | cons kCons _ =>
      have hkMemRem : kCons ∈ fib.filter (fun k => !memBool (solver.guesses trStar) k) := by
        rw [hRem]; exact List.mem_cons_self
      have hkInFib : kCons ∈ fib := (List.mem_filter.mp hkMemRem).1
      have hkEq : transcriptOf kCons = trStar := of_decide_eq_true (List.mem_filter.mp hkInFib).2
      have hkNotIn : kCons ∉ solver.guesses trStar := by
        intro hG
        have hF := (List.mem_filter.mp hkMemRem).2
        have hT : memBool (solver.guesses trStar) kCons = true :=
          (memBool_eq_true_iff (solver.guesses trStar) kCons).mpr hG
        rw [hT] at hF
        cases hF
      exact ⟨trStar, hTrIn, hFibGt, ⟨kCons, hkInFib, hkEq, hkNotIn⟩⟩
  refine ⟨hUninvCount, hUninvPos, hSurvEx, hFiberEx, ?_⟩
  intro hbPos
  have hPoolLtKeys : (validLadderTranscripts T K).length < 2 ^ keyBits := by
    have h1 : (validLadderTranscripts T K).length ≤ (validLadderTranscripts T K).length * bInv := by
      calc (validLadderTranscripts T K).length
        = (validLadderTranscripts T K).length * 1 := (Nat.mul_one _).symm
        _ ≤ (validLadderTranscripts T K).length * bInv := Nat.mul_le_mul_left _ hbPos
    exact Nat.lt_of_le_of_lt h1 hPoolMulLt
  let trList := (List.finRange (2 ^ keyBits)).map transcriptOf
  have hTrLen : trList.length = 2 ^ keyBits := by simp [trList]
  have hTrSub : ∀ tr ∈ trList, tr ∈ validLadderTranscripts T K := by
    intro tr hTr
    rcases List.mem_map.mp hTr with ⟨k, _, rfl⟩
    exact hMemPool k
  have hTrNotNd : ¬ trList.Nodup := by
    intro hNd
    have hLe := nodup_length_le_of_subset trList (validLadderTranscripts T K) hNd hTrSub
    rw [hTrLen] at hLe
    exact Nat.not_le_of_lt hPoolLtKeys hLe
  rcases exists_index_collision_of_not_nodup trList hTrNotNd with ⟨i, j, hij, hjLt, hEq⟩
  rw [hTrLen] at hjLt
  have hiLt : i < 2 ^ keyBits := Nat.lt_trans hij hjLt
  let k1 : Fin (2 ^ keyBits) := ⟨i, hiLt⟩
  let k2 : Fin (2 ^ keyBits) := ⟨j, hjLt⟩
  have hGetI : trList[i]? = some (transcriptOf k1) := by
    change ((List.finRange (2 ^ keyBits)).map transcriptOf)[i]? = some (transcriptOf k1)
    rw [List.getElem?_map, getElem?_finRange_constructive (2 ^ keyBits) i hiLt]
    rfl
  have hGetJ : trList[j]? = some (transcriptOf k2) := by
    change ((List.finRange (2 ^ keyBits)).map transcriptOf)[j]? = some (transcriptOf k2)
    rw [List.getElem?_map, getElem?_finRange_constructive (2 ^ keyBits) j hjLt]
    rfl
  rw [hGetI, hGetJ] at hEq
  injection hEq with hTrEq
  refine ⟨k1, k2, ?_, hTrEq⟩
  intro hKeq
  have hVal := congrArg Fin.val hKeq
  exact Nat.ne_of_lt hij hVal

/-- Concrete procedural holdout batch label function for `smallSeedGenFamily`:
    - During observation rounds `round < keyBits`, emits bit `round` of `k.val`.
    - During future holdout rounds `round ≥ keyBits`, emits parity `((k.val + round + taskIdx) % 2) == 1`. -/
def smallSeedLabel (keyBits : Nat) (k : Fin (2 ^ keyBits)) (round taskIdx : Nat) : Bool :=
  if round < keyBits then
    ((k.val / 2 ^ round) % 2) == 1
  else
    ((k.val + round + taskIdx) % 2) == 1

/-- Concrete procedural holdout generator family `GenFamily keyBits (Nat → Bool)` emitting
    deterministic per-task labels `smallSeedLabel keyBits k round`. -/
def smallSeedGenFamily (keyBits : Nat) : GenFamily keyBits (Nat → Bool) where
  genBatch k round := fun taskIdx => smallSeedLabel keyBits k round taskIdx

/-- Proposer feeding `Link.runAdaptiveLadder (2 * keyBits) 1` so that round `r < keyBits`
    triggers a `+2` strict ladder promotion iff bit `r` of `k.val` is `true`, exposing
    `k`'s exact `keyBits`-bit expansion across the 1-bit Blum-Hardt Ladder transcript. -/
def smallSeedLadderProposer (keyBits : Nat) (k : Fin (2 ^ keyBits)) : List Bool → Nat :=
  fun tr =>
    let r := tr.length
    if smallSeedLabel keyBits k r 0 then 2 * (r + 1) else 0

/-- Exact `keyBits`-round 1-bit Blum-Hardt Ladder transcript induced by secret key `k`. -/
def smallSeedLadderTranscript (keyBits : Nat) (k : Fin (2 ^ keyBits)) : List Bool :=
  (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) keyBits ⟨0, 0, []⟩).transcript

/-- Concrete deterministic generator-inverting adversary within query budget `bInv`:
    enumerates up to `bInv` candidate keys in `Fin (2 ^ keyBits)` and returns the first
    candidate whose `keyBits`-round 1-bit Blum-Hardt Ladder transcript matches `obs`. -/
def invertSmallSeedGenerator (keyBits bInv : Nat) (obs : List Bool) : Option (Fin (2 ^ keyBits)) :=
  ((List.finRange (2 ^ keyBits)).take bInv).find?
    (fun cand => smallSeedLadderTranscript keyBits cand == obs)

/-- Exact count of tasks scored correctly on a future batch of `batchSize` tasks at `round`. -/
def holdoutBatchScore (keyBits : Nat) (k : Fin (2 ^ keyBits))
    (solver : Nat → Nat → Bool) (round batchSize : Nat) : Nat :=
  ((List.finRange batchSize).filter
    (fun task => solver round task.val == (smallSeedGenFamily keyBits).genBatch k round task.val)).length

/-- Overfitted solver constructed from a recovered generator key `kHat`. -/
def recoveredKeySolver (keyBits : Nat) (kHat : Fin (2 ^ keyBits)) : Nat → Nat → Bool :=
  fun round taskIdx => (smallSeedGenFamily keyBits).genBatch kHat round taskIdx

/-- Constructive parity-flipped distinct-key witness `kFresh ≠ k` flipping the low-order bit
    modulo `2 ^ keyBits`. -/
def freshIndependentKey (keyBits : Nat) (k : Fin (2 ^ keyBits)) : Fin (2 ^ keyBits) :=
  ⟨(k.val + 1) % 2 ^ keyBits, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

private theorem smallSeedLadder_invariant (keyBits : Nat) (k : Fin (2 ^ keyBits)) :
    ∀ t : Nat, t ≤ keyBits →
      let st := runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩
      st.bestScore ≤ 2 * t ∧
      st.transcript.length = t ∧
      (∀ r : Nat, r < t → st.transcript.reverse.getD r false = (((k.val / 2 ^ r) % 2) == 1))
  | 0, _ => ⟨Nat.le_refl 0, rfl, fun _ hr => by omega⟩
  | t + 1, ht => by
    have hPrev := smallSeedLadder_invariant keyBits k t (Nat.le_of_succ_le ht)
    rcases hPrev with ⟨hBest, hLen, hBits⟩
    have htLt : t < keyBits := Nat.lt_of_succ_le ht
    have hProp :
        smallSeedLadderProposer keyBits k
          (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).transcript =
          if ((k.val / 2 ^ t) % 2 == 1) then 2 * (t + 1) else 0 := by
      change (if smallSeedLabel keyBits k
          (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).transcript.length 0
        then 2 * ((runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).transcript.length + 1)
        else 0) = _
      rw [hLen]
      unfold smallSeedLabel
      simp only [htLt, ↓reduceIte]
    dsimp only [runAdaptiveLadder]
    rw [hProp]
    dsimp only [ladderStep]
    cases hBit : ((k.val / 2 ^ t) % 2 == 1) with
    | true =>
      have hCond : 2 * (t + 1) ≤ 2 * keyBits ∧
          (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).bestScore + 1 <
            2 * (t + 1) := ⟨by omega, by omega⟩
      simp only [↓reduceIte]
      split
      · refine ⟨Nat.le_refl _, congrArg Nat.succ hLen, ?_⟩
        intro r hr
        rw [List.reverse_cons]
        have hLenRev :
            (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).transcript.reverse.length = t := by
          rw [List.length_reverse, hLen]
        by_cases hLt : r < t
        · rw [list_getD_append_left _ _ r false (hLenRev.symm ▸ hLt)]
          exact hBits r hLt
        · have hrEq : r = t := by omega
          subst hrEq
          have hGet :
              ((runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) r ⟨0, 0, []⟩).transcript.reverse ++
                [true]).getD r false = true := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), hLenRev, Nat.sub_self]
            rfl
          rw [hGet, hBit]
      · exact False.elim (by contradiction)
    | false =>
      have hNotCond : ¬ (0 ≤ 2 * keyBits ∧
          (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).bestScore + 1 < 0) :=
        fun h => Nat.not_lt_zero _ h.2
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact False.elim (by contradiction)
      · dsimp only
        refine ⟨by omega, congrArg Nat.succ hLen, ?_⟩
        intro r hr
        rw [List.reverse_cons]
        have hLenRev :
            (runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) t ⟨0, 0, []⟩).transcript.reverse.length = t := by
          rw [List.length_reverse, hLen]
        by_cases hLt : r < t
        · rw [list_getD_append_left _ _ r false (hLenRev.symm ▸ hLt)]
          exact hBits r hLt
        · have hrEq : r = t := by omega
          subst hrEq
          have hGet :
              ((runAdaptiveLadder (2 * keyBits) 1 (smallSeedLadderProposer keyBits k) r ⟨0, 0, []⟩).transcript.reverse ++
                [false]).getD r false = false := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), hLenRev, Nat.sub_self]
            rfl
          rw [hGet, hBit]

private theorem nat_eq_of_bits_eq : ∀ (n a b : Nat),
    a < 2 ^ n → b < 2 ^ n →
    (∀ r : Nat, r < n → (a / 2 ^ r) % 2 = (b / 2 ^ r) % 2) →
    a = b
  | 0, a, b, ha, hb, _ => by
    simp only [Nat.pow_zero] at ha hb
    omega
  | n + 1, a, b, ha, hb, hBits => by
    have hMod0 : a % 2 = b % 2 := by
      have h0 := hBits 0 (Nat.zero_lt_succ n)
      simp only [Nat.pow_zero, Nat.div_one] at h0
      exact h0
    have hDivA : a / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at ha
      omega
    have hDivB : b / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hb
      omega
    have hDivBits : ∀ r : Nat, r < n → ((a / 2) / 2 ^ r) % 2 = ((b / 2) / 2 ^ r) % 2 := by
      intro r hr
      have hSr := hBits (r + 1) (Nat.succ_lt_succ hr)
      have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hSr
      exact hSr
    have hDivEq := nat_eq_of_bits_eq n (a / 2) (b / 2) hDivA hDivB hDivBits
    omega

private theorem smallSeedLadderTranscript_injective (keyBits : Nat)
    (k1 k2 : Fin (2 ^ keyBits))
    (hEq : smallSeedLadderTranscript keyBits k1 = smallSeedLadderTranscript keyBits k2) :
    k1 = k2 := by
  have h1 := (smallSeedLadder_invariant keyBits k1 keyBits (Nat.le_refl keyBits)).2.2
  have h2 := (smallSeedLadder_invariant keyBits k2 keyBits (Nat.le_refl keyBits)).2.2
  apply Fin.ext
  apply nat_eq_of_bits_eq keyBits k1.val k2.val k1.isLt k2.isLt
  intro r hr
  have hb1 := h1 r hr
  have hb2 := h2 r hr
  have hRevEq :
      (smallSeedLadderTranscript keyBits k1).reverse.getD r false =
        (smallSeedLadderTranscript keyBits k2).reverse.getD r false := by
    rw [hEq]
  change (smallSeedLadderTranscript keyBits k1).reverse.getD r false = _ at hb1
  change (smallSeedLadderTranscript keyBits k2).reverse.getD r false = _ at hb2
  rw [hb1, hb2] at hRevEq
  have ha : (k1.val / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : (k2.val / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hA : (k1.val / 2 ^ r) % 2 with
  | zero =>
    cases hB : (k2.val / 2 ^ r) % 2 with
    | zero => rfl
    | succ x =>
      cases x with
      | zero => rw [hA, hB] at hRevEq; cases hRevEq
      | succ _ => omega
  | succ x =>
    cases x with
    | zero =>
      cases hB : (k2.val / 2 ^ r) % 2 with
      | zero => rw [hA, hB] at hRevEq; cases hRevEq
      | succ y =>
        cases y with
        | zero => rfl
        | succ _ => omega
    | succ _ => omega

private theorem find?_eq_some_of_unique_mem {α : Type} (p : α → Bool) (target : α) :
    ∀ (l : List α),
      target ∈ l →
      (∀ x ∈ l, p x = true ↔ x = target) →
      l.find? p = some target
  | [], hIn, _ => by cases hIn
  | x :: xs, hIn, hUniq => by
    simp only [List.find?]
    cases hPx : p x with
    | true =>
      have hxEq : x = target := (hUniq x List.mem_cons_self).mp hPx
      rw [hxEq]
    | false =>
      have hxNe : x ≠ target := fun hEq => by
        have hTrue := (hUniq x List.mem_cons_self).mpr hEq
        rw [hTrue] at hPx
        cases hPx
      have hInXs : target ∈ xs := by
        cases hIn with
        | head => exact False.elim (hxNe rfl)
        | tail _ h => exact h
      exact find?_eq_some_of_unique_mem p target xs hInXs
        (fun y hy => hUniq y (List.mem_cons_of_mem x hy))

private theorem list_take_of_length_le {α : Type} :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.take n = l
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, x :: xs, h => by
    simp only [List.take_succ_cons]
    exact congrArg (x :: ·) (list_take_of_length_le n xs (Nat.le_of_succ_le_succ h))

private theorem list_filter_all_true {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true) → (l.filter p).length = l.length
  | [], _ => rfl
  | x :: xs, hAll => by
    simp only [List.filter_cons, hAll x List.mem_cons_self, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (list_filter_all_true p xs (fun y hy => hAll y (List.mem_cons_of_mem x hy)))

private theorem list_filter_all_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = false) → (l.filter p).length = 0
  | [], _ => rfl
  | x :: xs, hAll => by
    simp only [List.filter_cons, hAll x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact list_filter_all_false p xs (fun y hy => hAll y (List.mem_cons_of_mem x hy))

private theorem small_seed_inversion_overfitting_converse
    (keyBits bInv : Nat) (hKeyPos : 1 ≤ keyBits) (hBudget : 2 ^ keyBits ≤ bInv)
    (kStar : Fin (2 ^ keyBits)) (round batchSize : Nat) (hFuture : keyBits ≤ round) :
    let obs := smallSeedLadderTranscript keyBits kStar
    let kFresh := freshIndependentKey keyBits kStar
    invertSmallSeedGenerator keyBits bInv obs = some kStar ∧
    kFresh ≠ kStar ∧
    holdoutBatchScore keyBits kStar (recoveredKeySolver keyBits kStar) round batchSize = batchSize ∧
    holdoutBatchScore keyBits kFresh (recoveredKeySolver keyBits kStar) round batchSize = 0 := by
  dsimp only
  have hTake : (List.finRange (2 ^ keyBits)).take bInv = List.finRange (2 ^ keyBits) := by
    apply list_take_of_length_le
    rw [List.length_finRange]
    exact hBudget
  have hInvert :
      invertSmallSeedGenerator keyBits bInv (smallSeedLadderTranscript keyBits kStar) = some kStar := by
    unfold invertSmallSeedGenerator
    rw [hTake]
    apply find?_eq_some_of_unique_mem _ kStar (List.finRange (2 ^ keyBits)) (List.mem_finRange kStar)
    intro cand _
    constructor
    · intro hBeq
      have hEq : smallSeedLadderTranscript keyBits cand = smallSeedLadderTranscript keyBits kStar :=
        beq_iff_eq.mp hBeq
      exact smallSeedLadderTranscript_injective keyBits cand kStar hEq
    · intro hEq
      subst hEq
      exact beq_self_eq_true _
  have hPowEven : ∃ m : Nat, 2 ^ keyBits = 2 * m ∧ 1 ≤ m := by
    obtain ⟨j, rfl⟩ : ∃ j, keyBits = j + 1 := ⟨keyBits - 1, by omega⟩
    refine ⟨2 ^ j, ?_, Nat.pow_pos (by decide)⟩
    rw [Nat.pow_succ, Nat.mul_comm]
  rcases hPowEven with ⟨m, hPowEq, hmPos⟩
  have hFreshNe : freshIndependentKey keyBits kStar ≠ kStar := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    dsimp only [freshIndependentKey] at hVal
    have hLt := kStar.isLt
    by_cases hWrap : kStar.val + 1 < 2 ^ keyBits
    · rw [Nat.mod_eq_of_lt hWrap] at hVal
      omega
    · have hMax : kStar.val + 1 = 2 ^ keyBits := by omega
      rw [hMax, Nat.mod_self] at hVal
      omega
  have hOwnScore :
      holdoutBatchScore keyBits kStar (recoveredKeySolver keyBits kStar) round batchSize = batchSize := by
    unfold holdoutBatchScore recoveredKeySolver
    rw [list_filter_all_true _ (List.finRange batchSize) (fun _ _ => beq_self_eq_true _),
        List.length_finRange]
  have hFreshScore :
      holdoutBatchScore keyBits (freshIndependentKey keyBits kStar)
        (recoveredKeySolver keyBits kStar) round batchSize = 0 := by
    unfold holdoutBatchScore recoveredKeySolver smallSeedGenFamily smallSeedLabel
    have hNotLt : ¬ (round < keyBits) := by omega
    apply list_filter_all_false
    intro task _
    simp only [hNotLt, ↓reduceIte]
    have hMod2 : ((freshIndependentKey keyBits kStar).val) % 2 = (kStar.val + 1) % 2 := by
      dsimp only [freshIndependentKey]
      have hDiv2 : 2 ∣ 2 ^ keyBits := hPowEq ▸ Nat.dvd_mul_right 2 m
      exact Nat.mod_mod_of_dvd (kStar.val + 1) hDiv2
    have hParDiff :
        ((kStar.val + round + task.val) % 2) ≠
          (((freshIndependentKey keyBits kStar).val + round + task.val) % 2) := by
      omega
    cases hA : ((kStar.val + round + task.val) % 2 == 1) with
    | true =>
      have hA1 : (kStar.val + round + task.val) % 2 = 1 := beq_iff_eq.mp hA
      have hB0 : ((freshIndependentKey keyBits kStar).val + round + task.val) % 2 = 0 := by omega
      rw [hB0]
      rfl
    | false =>
      have hA0 : (kStar.val + round + task.val) % 2 = 0 := by
        have hNe1 : (kStar.val + round + task.val) % 2 ≠ 1 := beq_eq_false_iff_ne.mp hA
        omega
      have hB1 : ((freshIndependentKey keyBits kStar).val + round + task.val) % 2 = 1 := by omega
      rw [hB1]
      rfl
  exact ⟨hInvert, hFreshNe, hOwnScore, hFreshScore⟩

/-!
## 4. Headline Theorem (`Link.bounded_adversary_escape_and_generator_holdout_security`)
-/

/-- **Theorem 39 (`bounded_adversary_escape_and_generator_holdout_security`)**:
    1. *Deterministic Escape Against Bounded-History Opponents (De Bruijn `w = 1` & `w = 2`):*
       - Against EVERY `1`-history opponent (`opp : Bool → Bool`, all `4` functions), the
         period-`4` deterministic strategy `deBruijn1Strategy` achieves exact `0` cumulative
         payoff and exact `2 * m` wins (`50%` Nash value) over every `m` complete periods
         starting at any `t0 ≥ 1`, and constant-bounded payoff `≥ -1` (never `-T`) with
         `≥ 2 * m` wins from round `0` over `1 + 4 * m` rounds.
       - Against EVERY `2`-history opponent (`opp : Bool × Bool → Bool`, all `16` functions),
         the period-`8` deterministic strategy `deBruijn2Strategy` achieves exact `0`
         cumulative payoff and exact `4 * m` wins (`50%` Nash value) over every `m` complete
         periods starting at any `t0 ≥ 2`, and constant-bounded payoff `≥ -2` (never `-T`)
         with `≥ 4 * m` wins from round `0` over `2 + 8 * m` rounds.
    2. *Sharp Capacity-Asymmetry Converse:*
       - Matching the cycle's disambiguating order restores exact linear exploitation:
         the concrete `2`-history opponent `exploitDeBruijn1` forces `0` wins and `-T` payoff
         against `deBruijn1Strategy`, and the concrete `3`-history opponent `exploitDeBruijn2`
         forces `0` wins and `-T` payoff against `deBruijn2Strategy` for every horizon `T`.
    3. *Generalized `M`-State Finite-State Pigeonhole & Multi-Agent Co-Adaptation Separation:*
       - For EVERY `M : Nat`, EVERY `M`-state opponent `adv : FiniteStateOpponent M`, and
         EVERY agent action stream `seq`, two distinct rounds `i < j ≤ M` collide in `adv`'s
         internal state (and action), and every autonomous `M`-state opponent enters an exact
         periodic cycle of period `j - i ≤ M`.
       - The finite-memory deterministic `coAdaptiveMetaAgent` (observing ONLY opponent
         actions, zero source-code access) exploits EVERY `1`-history opponent `opp : Bool → Bool`,
         winning every round `t ≥ 4` and achieving strictly positive linear payoff
         `T - 6 ≤ payoff` (`> 0`) for every `T ≥ 7`.
    4. *Procedural Holdout Generator-Inversion Security Bound and Small-Seed Converse (Open Problem 10):*
       - Whenever `2 ^ keyBits > (T + 1) ^ K * bInv` (where `K = (maxScore - s0) / delta` is
         the Blum-Hardt 1-bit Ladder promotion ceiling), at least
         `2 ^ keyBits - (T + 1) ^ K * bInv ≥ 1` secret keys remain strictly uninverted by ANY
         deterministic `bInv`-budget inversion solver, there exists an observed valid ladder
         transcript whose consistent key fiber has size `> bInv` and contains a strictly
         uninverted consistent key, and whenever `1 ≤ bInv` two distinct keys produce the
         identical `T`-round 1-bit ladder transcript.
       - Conversely, whenever `1 ≤ keyBits` and `2 ^ keyBits ≤ bInv`, `invertSmallSeedGenerator`
         deterministically recovers the exact secret key `k*` of `smallSeedGenFamily` from its
         `keyBits`-round 1-bit Blum-Hardt Ladder transcript within budget `bInv`, achieving
         `100%` (`batchSize / batchSize`) on every future holdout batch from `k*` while
         collapsing to `0%` (`0 / batchSize`) on a fresh independent key `kFresh ≠ k*`. -/
theorem bounded_adversary_escape_and_generator_holdout_security :
    ((∀ (init0 : Bool) (opp : Bool → Bool) (t0 m : Nat),
        1 ≤ t0 →
        windowPayoff deBruijn1Strategy (window1Adversary init0 opp) t0 (4 * m) = 0 ∧
        windowWins deBruijn1Strategy (window1Adversary init0 opp) t0 (4 * m) = 2 * m ∧
        (-1 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy
          (window1Adversary init0 opp) (1 + 4 * m) ∧
        2 * m ≤ adaptiveMatchingPenniesWins deBruijn1Strategy
          (window1Adversary init0 opp) (1 + 4 * m)) ∧
     (∀ (init0 init1 : Bool) (opp : Bool × Bool → Bool) (t0 m : Nat),
        2 ≤ t0 →
        windowPayoff deBruijn2Strategy (window2Adversary init0 init1 opp) t0 (8 * m) = 0 ∧
        windowWins deBruijn2Strategy (window2Adversary init0 init1 opp) t0 (8 * m) = 4 * m ∧
        (-2 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy
          (window2Adversary init0 init1 opp) (2 + 8 * m) ∧
        4 * m ≤ adaptiveMatchingPenniesWins deBruijn2Strategy
          (window2Adversary init0 init1 opp) (2 + 8 * m))) ∧
    ((∀ T : Nat,
        adaptiveMatchingPenniesWins deBruijn1Strategy exploitDeBruijn1 T = 0 ∧
        adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy exploitDeBruijn1 T = -(T : Int)) ∧
     (∀ T : Nat,
        adaptiveMatchingPenniesWins deBruijn2Strategy exploitDeBruijn2 T = 0 ∧
        adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy exploitDeBruijn2 T = -(T : Int))) ∧
    ((∀ {M : Nat} (adv : FiniteStateOpponent M) (seq : Nat → Bool),
        ∃ i j : Nat, i < j ∧ j ≤ M ∧
          fsmRunState adv seq i = fsmRunState adv seq j ∧
          adv.act (fsmRunState adv seq i) = adv.act (fsmRunState adv seq j)) ∧
     (∀ {M : Nat} (adv : FiniteStateOpponent M) (seq : Nat → Bool),
        (∀ q b1 b2, adv.trans q b1 = adv.trans q b2) →
        ∃ i j : Nat, i < j ∧ j ≤ M ∧
          ∀ k : Nat,
            fsmRunState adv seq (i + k) = fsmRunState adv seq (j + k) ∧
            adv.act (fsmRunState adv seq (i + k)) = adv.act (fsmRunState adv seq (j + k))) ∧
     (∀ (init0 : Bool) (opp : Bool → Bool) (T : Nat),
        7 ≤ T →
        (T : Int) - 6 ≤ adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent
          (window1Adversary init0 opp) T ∧
        (0 : Int) < adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent
          (window1Adversary init0 opp) T ∧
        T - 3 ≤ adaptiveMatchingPenniesWins coAdaptiveMetaAgent
          (window1Adversary init0 opp) T)) ∧
    ((∀ (keyBits maxScore delta s0 T bInv : Nat)
        (_hDelta : 0 < delta) (_hs0 : s0 ≤ maxScore)
        (proposeForKey : Fin (2 ^ keyBits) → List Bool → Nat)
        (solver : InversionSolver keyBits bInv),
        let K := (maxScore - s0) / delta
        let transcriptOf : Fin (2 ^ keyBits) → List Bool :=
          fun k => (runAdaptiveLadder maxScore delta (proposeForKey k) T ⟨s0, 0, []⟩).transcript
        (T + 1) ^ K * bInv < 2 ^ keyBits →
        2 ^ keyBits - (T + 1) ^ K * bInv ≤ (strictlyUninvertedKeys T K solver).length ∧
        1 ≤ (strictlyUninvertedKeys T K solver).length ∧
        (∃ kSurv : Fin (2 ^ keyBits),
          kSurv ∈ strictlyUninvertedKeys T K solver ∧
          kSurv ∉ solver.guesses (transcriptOf kSurv)) ∧
        (∃ trStar : List Bool,
          trStar ∈ validLadderTranscripts T K ∧
          bInv < (consistentKeyFiber keyBits transcriptOf trStar).length ∧
          ∃ kCons : Fin (2 ^ keyBits),
            kCons ∈ consistentKeyFiber keyBits transcriptOf trStar ∧
            transcriptOf kCons = trStar ∧
            kCons ∉ solver.guesses trStar) ∧
        (1 ≤ bInv →
          ∃ k1 k2 : Fin (2 ^ keyBits), k1 ≠ k2 ∧ transcriptOf k1 = transcriptOf k2)) ∧
     (∀ (keyBits bInv : Nat),
        1 ≤ keyBits →
        2 ^ keyBits ≤ bInv →
        ∀ (kStar : Fin (2 ^ keyBits)) (round batchSize : Nat),
          keyBits ≤ round →
          let obs := smallSeedLadderTranscript keyBits kStar
          let kFresh := freshIndependentKey keyBits kStar
          invertSmallSeedGenerator keyBits bInv obs = some kStar ∧
          kFresh ≠ kStar ∧
          holdoutBatchScore keyBits kStar (recoveredKeySolver keyBits kStar) round batchSize = batchSize ∧
          holdoutBatchScore keyBits kFresh (recoveredKeySolver keyBits kStar) round batchSize = 0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨exploitDeBruijn1_total, exploitDeBruijn2_total⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro init0 opp t0 m ht0
    rcases deBruijn1_multi_period_exact init0 opp t0 ht0 m with ⟨hP, hW⟩
    rcases deBruijn1_from_zero_exact init0 opp m with ⟨_, hGe, hWins⟩
    exact ⟨hP, hW, hGe, hWins⟩
  · intro init0 init1 opp t0 m ht0
    rcases deBruijn2_multi_period_exact init0 init1 opp t0 ht0 m with ⟨hP, hW⟩
    rcases deBruijn2_from_zero_exact init0 init1 opp m with ⟨_, hGe, hWins⟩
    exact ⟨hP, hW, hGe, hWins⟩
  · intro M adv seq
    exact fsm_pigeonhole_state_collision adv seq
  · intro M adv seq hAuto
    exact fsm_autonomous_periodic adv hAuto seq
  · intro init0 opp T hT
    exact coAdaptive_strictly_positive_payoff init0 opp T hT
  · intro keyBits maxScore delta s0 T bInv hDelta hs0 proposeForKey solver
    dsimp only
    intro hEntropy
    exact generator_inversion_resistance_bound keyBits maxScore delta s0 T bInv
      hDelta hs0 proposeForKey solver hEntropy
  · intro keyBits bInv hKeyPos hBudget kStar round batchSize hFuture
    exact small_seed_inversion_overfitting_converse keyBits bInv hKeyPos hBudget
      kStar round batchSize hFuture

end Link
