import Link.RecursiveSelfSpecialization

/-!
# Link.BranchingParameterizedSkills: Branching, Fuel-Bounded Loops & Parameterized Skills

This module extends the straight-line compositional specialist DSL of
`Link.RecursiveSelfSpecialization` with live observation-conditioned branching (`ifObs`),
fuel-bounded halting loops (`whileFuel`), and argument-parameterized skill templates
(`param` / `call`), backed by exact Kraft-McMillan prefix-free bit-length accounting and
total live execution semantics over deterministic problem graphs.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero
classical choice, and zero custom postulates.

Scope:
- Defines the six-constructor branching and parameterized skill AST `BranchSkillExpr O A`
  (`atom`, `seq`, `param`, `call`, `ifObs`, `whileFuel`) and skill library type
  `BranchSkillLibrary O A := List (BranchSkillExpr O A)`.
- Defines exact prefix-free Kraft-McMillan bit lengths `branchExprBits` (constructor tags:
  2 bits for `atom` (`00`) and `seq` (`01`), 3 bits for `param` (`100`), `call` (`101`),
  `ifObs` (`110`), and `whileFuel` (`111`), satisfying `2⁻² + 2⁻² + 4 * 2⁻³ = 1` exactly),
  self-delimiting library cost `branchLibBits` (1-bit continuation per entry plus 1-bit
  terminator, Kraft sum `≤ 1`), self-delimiting parameterized invocation cost
  `branchInvocationBits`, and fixed-family-size two-part MDL `branchFamilyTotalMdlBits`.
  Injective fixed-width encoding of finite alphabets requires `actionBits ≥ natBitWidth |A|`
  (and `obsBits ≥ natBitWidth |O|` for observation-using expressions, noting `targetTemplate m`
  uses `O = Unit` and contains no `ifObs` or `whileFuel` nodes). Moreover,
  `branchFamilyTotalMdlBits` is prefix-free conditioned on a fixed, known family size
  `m = invocations.length` supplied out-of-band (matching the fixed-`m` flat baseline
  `m * flatBits actionBits 5`, where any shared `eliasGammaBits m` header cancels identically
  on both sides).
- Defines total, structurally recursive live execution `execBranchSkill` over any
  `DetGraph S A` with decidable observation function `obs : S → O`, returning both the
  terminal state and exact executed action trace `Option (S × List A)`, with fail-closed
  call depth metering and fuel-bounded loop termination. Internal `.call idx` forwards the
  ambient `args` frame unchanged (argument binding occurs at top-level invocation, not
  nested call-site argument re-binding).
- Proves general execution soundness (`execBranchSkill ... = some (sFinal, trace)` implies
  `execActions G s0 trace = some sFinal`, and `isValidPlan P trace = true` whenever
  `P.desired sFinal = true`) and bounded loop trace length (`trace.length ≤ fuel` for
  `.whileFuel guardObs fuel (.atom a)`).
- Proves concrete witness separation and compression theorems:
  - *Branching vs. Straight-Line Separation (`branchingGateWorld`)*: a single `ifObs`
    skill `gateSkill` solves both `.leftGate` and `.rightGate` to `.done`, whereas no
    straight-line `List GateAction` solves both start states simultaneously.
  - *Observation-Gated Fuel-Bounded Loop Witness (`countdownWorld n`)*: for every `n ≤ fuel`,
    a single dynamic loop `countdownLoop fuel` solves `countdownWorld n` in exact `n` steps
    with `isValidPlan = true` and `detExecCost = n` (when `fuel > n`, the loop reaches `0`
    with nonzero remaining fuel, observes `countdownObs 0 = false ≠ true`, and exits cleanly
    via the `else` branch without stepping into `countdownGraph.next 0 () = none`).
  - *Parameterized Template Generalization & Two-Part Family Compression (`targetTaskWorld`)*:
    for every `m ≥ 3`, one parameterized template `targetTemplate m` stored once in
    `[targetTemplate m]` solves `targetTaskWorld m target` for EVERY `target : Fin m` at
    exact `detExecCost = 5` (whereas distinct targets' flat plans fail on each other);
    injective encoding of `Fin (m + 2)` requires `actionBits ≥ natBitWidth (m + 2) ≥ 3`
    (with `3 ≤ natBitWidth (m + 2)` and `2 ≤ natBitWidth (m + 2)` kernel-checked directly),
    which is subsumed by the stronger algebraic bound `2 ≤ actionBits`; and for every
    `actionBits ≥ 2` and `obsBits : Nat`, storing the library plus all `m` parameterized
    invocations strictly beats storing `m` flat `.atom`-tagged 5-step plans:
    `branchLibBits actionBits obsBits [targetTemplate m] + m * branchInvocationBits actionBits 0 1 < m * flatBits actionBits 5`.
- Proves fail-closed negative controls: out-of-bounds `param slot` (`args.length ≤ slot`),
  out-of-bounds `call idx` (`lib.length ≤ idx`), and zero call depth (`depth = 0`) all
  return `none`, while exhausted `countdownLoop 0` on `countdownWorld (n + 1)` halts
  cleanly at `n + 1` with `desired (n + 1) = false`.

Does not prove:
- Automatic synthesis or search over arbitrary `BranchSkillExpr` programs (synthesizer
  discovery is proved for straight-line compositional skills in
  `Link.RecursiveSelfSpecialization`, while this module certifies live execution semantics,
  expressive separation, parameterized generalization, and exact Kraft-McMillan two-part
  compression for branching and parameterized skill libraries).
- Self-delimiting variable-length invocation lists without an out-of-band family size `m`:
  `branchFamilyTotalMdlBits` is prefix-free conditioned on fixed `m = invocations.length`
  supplied out-of-band (matching `m * flatBits actionBits 5`, where any shared
  `eliasGammaBits m` length header cancels identically on both sides).
- Nested call-site argument re-binding: internal `.call idx` nodes forward the ambient
  `args` frame unchanged, with concrete argument binding occurring at top-level invocation.
- Unbounded Turing-complete recursion or halting without explicit call-depth and loop-fuel
  bounds (excluded by construction so every execution is total).
- Exact bit-level bitstream encoder/decoder round-trip proofs beyond the Kraft-McMillan
  prefix-free length definitions.
- Non-deterministic, stochastic, or continuous control policies outside Link Theory's
  strictly discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Branching & Parameterized Skill DSL and Kraft-McMillan Prefix-Free Bit Accounting
-/

/-- Branching, fuel-bounded loop, and argument-parameterized skill AST over observation
    type `O` and primitive action type `A`. -/
inductive BranchSkillExpr (O A : Type) : Type where
  | atom (a : A)
  | seq (p q : BranchSkillExpr O A)
  | param (slot : Nat)
  | call (idx : Nat)
  | ifObs (wantObs : O) (thenBr elseBr : BranchSkillExpr O A)
  | whileFuel (guardObs : O) (fuel : Nat) (body : BranchSkillExpr O A)
  deriving DecidableEq

/-- Evolving library of branching and parameterized skill templates. -/
abbrev BranchSkillLibrary (O A : Type) : Type := List (BranchSkillExpr O A)

/-- Exact Kraft-McMillan prefix-free bit length for `BranchSkillExpr O A`:
    - `atom`: 2-bit tag (`00`) + `actionBits`
    - `seq`: 2-bit tag (`01`) + child lengths
    - `param`: 3-bit tag (`100`) + `eliasGammaBits slot`
    - `call`: 3-bit tag (`101`) + `eliasGammaBits idx`
    - `ifObs`: 3-bit tag (`110`) + `obsBits` + both branch lengths
    - `whileFuel`: 3-bit tag (`111`) + `obsBits` + `eliasGammaBits fuel` + body length
    Constructor tag Kraft sum equals `2⁻² + 2⁻² + 4 * 2⁻³ = 1` exactly.
    Injective fixed-width encoding of finite alphabets requires `actionBits ≥ natBitWidth |A|`
    (and `obsBits ≥ natBitWidth |O|` for observation-using expressions, noting `targetTemplate m`
    uses `O = Unit` and contains no `ifObs` or `whileFuel` nodes). -/
def branchExprBits {O A : Type} (actionBits obsBits : Nat) : BranchSkillExpr O A → Nat
  | .atom _ => 2 + actionBits
  | .seq p q => 2 + branchExprBits actionBits obsBits p + branchExprBits actionBits obsBits q
  | .param slot => 3 + eliasGammaBits slot
  | .call idx => 3 + eliasGammaBits idx
  | .ifObs _ t e =>
    3 + obsBits + branchExprBits actionBits obsBits t + branchExprBits actionBits obsBits e
  | .whileFuel _ fuel b =>
    3 + obsBits + eliasGammaBits fuel + branchExprBits actionBits obsBits b

/-- Prefix-free bit length of one self-delimiting library template entry. -/
def branchLibEntryBits {O A : Type} (actionBits obsBits : Nat) (e : BranchSkillExpr O A) : Nat :=
  branchExprBits actionBits obsBits e

/-- Prefix-free bit length of storing a `BranchSkillLibrary`: one `1` continuation bit per
    entry plus one `0` terminator bit (`lib.length + 1`) followed by self-delimiting entries
    (Kraft sum `≤ 1`). -/
def branchLibBits {O A : Type} (actionBits obsBits : Nat) (lib : BranchSkillLibrary O A) : Nat :=
  lib.length + 1 + (lib.map (branchLibEntryBits actionBits obsBits)).sum

/-- Prefix-free bit length of one parameterized invocation of library skill `idx` with
    `argCount` concrete action arguments: 3-bit `101` invocation header, Elias-gamma `idx`,
    Elias-gamma `argCount`, and `argCount * actionBits` payload bits.
    In a two-part `(lib, invocations)` bitstream, this 3-bit `101` header sits strictly AFTER
    the `0` stop-bit terminator of `branchLibBits`, so it never collides with
    `BranchSkillExpr.call` tags inside library entries. -/
def branchInvocationBits (actionBits : Nat) (idx argCount : Nat) : Nat :=
  3 + eliasGammaBits idx + eliasGammaBits argCount + argCount * actionBits

/-- Two-part multi-task MDL bit length: storing `lib` once plus every `(idx, argCount)`
    parameterized invocation in `invocations`. Prefix-free conditioned on a fixed, known
    family size `m = invocations.length` supplied out-of-band (matching the fixed-`m` flat
    baseline `m * flatBits actionBits 5`, where any shared `eliasGammaBits m` header cancels
    identically on both sides), rather than self-delimiting variable-length invocation lists. -/
def branchFamilyTotalMdlBits {O A : Type} (actionBits obsBits : Nat)
    (lib : BranchSkillLibrary O A) (invocations : List (Nat × Nat)) : Nat :=
  branchLibBits actionBits obsBits lib +
    (invocations.map (fun p => branchInvocationBits actionBits p.1 p.2)).sum

/-!
## 2. Total Live Execution Semantics, Soundness & Bounded-Loop Halting
-/

/-- Structurally recursive fuel-bounded loop executor: halts immediately with `some (s, [])`
    when `fuel = 0` or `obs s ≠ guardObs`, otherwise runs `execBody` and continues with
    decremented fuel. -/
def execWhileFuel {S O A : Type} [DecidableEq O] (obs : S → O)
    (execBody : S → Option (S × List A)) (guardObs : O) :
    Nat → S → Option (S × List A)
  | 0, s => some (s, [])
  | fuel + 1, s =>
    if obs s = guardObs then
      match execBody s with
      | none => none
      | some (s1, tr1) =>
        match execWhileFuel obs execBody guardObs fuel s1 with
        | none => none
        | some (s2, tr2) => some (s2, tr1 ++ tr2)
    else
      some (s, [])

/-- Structurally recursive live expression executor parameterized by call handler `recCall`. -/
def execBranchSkillAux {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (args : List A)
    (recCall : Nat → S → Option (S × List A)) :
    BranchSkillExpr O A → S → Option (S × List A)
  | .atom a, s =>
    match G.next s a with
    | none => none
    | some s' => some (s', [a])
  | .seq p q, s =>
    match execBranchSkillAux G obs args recCall p s with
    | none => none
    | some (s1, tr1) =>
      match execBranchSkillAux G obs args recCall q s1 with
      | none => none
      | some (s2, tr2) => some (s2, tr1 ++ tr2)
  | .param slot, s =>
    match args[slot]? with
    | none => none
    | some a =>
      match G.next s a with
      | none => none
      | some s' => some (s', [a])
  | .call idx, s => recCall idx s
  | .ifObs wantObs thenBr elseBr, s =>
    if obs s = wantObs then
      execBranchSkillAux G obs args recCall thenBr s
    else
      execBranchSkillAux G obs args recCall elseBr s
  | .whileFuel guardObs fuel body, s =>
    execWhileFuel obs (execBranchSkillAux G obs args recCall body) guardObs fuel s

/-- Total live executor for `BranchSkillExpr O A` against deterministic graph `G`,
    observation map `obs`, skill library `lib`, concrete parameter list `args`, and call
    depth budget `depth`. Internal `.call idx` forwards the ambient `args` frame unchanged
    (argument binding occurs at top-level invocation). Out-of-bounds parameters, out-of-bounds
    library indices, illegal transitions, and exhausted call depth (`depth = 0` at `.call`)
    all fail closed to `none`. -/
def execBranchSkill {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (lib : BranchSkillLibrary O A) (args : List A) :
    Nat → BranchSkillExpr O A → S → Option (S × List A)
  | 0, expr, s =>
    execBranchSkillAux G obs args (fun _ _ => none) expr s
  | depth + 1, expr, s =>
    execBranchSkillAux G obs args
      (fun idx s' =>
        match lib[idx]? with
        | none => none
        | some body => execBranchSkill G obs lib args depth body s')
      expr s

private theorem execActions_append_bps {S A : Type} (G : DetGraph S A) :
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
    | some s' => exact execActions_append_bps G rest l2 s'

private theorem list_getElem?_none_of_ge_bps {α : Type} :
    ∀ (xs : List α) (idx : Nat),
      xs.length ≤ idx → xs[idx]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, idx + 1, h =>
    list_getElem?_none_of_ge_bps xs idx (by simp at h; omega)

private theorem execWhileFuel_sound {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O)
    (execBody : S → Option (S × List A))
    (hBody : ∀ s s' tr, execBody s = some (s', tr) → execActions G s tr = some s')
    (guardObs : O) :
    ∀ (fuel : Nat) (s0 sFinal : S) (trace : List A),
      execWhileFuel obs execBody guardObs fuel s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | 0, s0, sFinal, trace, h => by
    simp only [execWhileFuel] at h
    injection h with hPair
    injection hPair with hS hTr
    subst hS
    subst hTr
    rfl
  | fuel + 1, s0, sFinal, trace, h => by
    unfold execWhileFuel at h
    split at h
    · cases hB : execBody s0 with
      | none =>
        rw [hB] at h
        cases h
      | some p1 =>
        rcases p1 with ⟨s1, tr1⟩
        simp only [hB] at h
        cases hW : execWhileFuel obs execBody guardObs fuel s1 with
        | none =>
          simp only [hW] at h
          cases h
        | some p2 =>
          rcases p2 with ⟨s2, tr2⟩
          simp only [hW] at h
          injection h with hPair
          injection hPair with hS hTr
          subst hS
          subst hTr
          rw [execActions_append_bps, hBody s0 s1 tr1 hB]
          exact execWhileFuel_sound G obs execBody hBody guardObs fuel s1 s2 tr2 hW
    · injection h with hPair
      injection hPair with hS hTr
      subst hS
      subst hTr
      rfl

private theorem execBranchSkillAux_sound {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (args : List A)
    (recCall : Nat → S → Option (S × List A))
    (hCall : ∀ idx s s' tr, recCall idx s = some (s', tr) → execActions G s tr = some s') :
    ∀ (expr : BranchSkillExpr O A) (s0 sFinal : S) (trace : List A),
      execBranchSkillAux G obs args recCall expr s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | .atom a, s0, sFinal, trace, h => by
    unfold execBranchSkillAux at h
    cases hNext : G.next s0 a with
    | none =>
      rw [hNext] at h
      cases h
    | some s' =>
      rw [hNext] at h
      injection h with hPair
      injection hPair with hS hTr
      subst hS
      subst hTr
      simp only [execActions, hNext]
  | .seq p q, s0, sFinal, trace, h => by
    unfold execBranchSkillAux at h
    cases hp : execBranchSkillAux G obs args recCall p s0 with
    | none =>
      rw [hp] at h
      cases h
    | some p1 =>
      rcases p1 with ⟨s1, tr1⟩
      simp only [hp] at h
      cases hq : execBranchSkillAux G obs args recCall q s1 with
      | none =>
        simp only [hq] at h
        cases h
      | some p2 =>
        rcases p2 with ⟨s2, tr2⟩
        simp only [hq] at h
        injection h with hPair
        injection hPair with hS hTr
        subst hS
        subst hTr
        rw [execActions_append_bps, execBranchSkillAux_sound G obs args recCall hCall p s0 s1 tr1 hp]
        exact execBranchSkillAux_sound G obs args recCall hCall q s1 s2 tr2 hq
  | .param slot, s0, sFinal, trace, h => by
    unfold execBranchSkillAux at h
    cases hArg : args[slot]? with
    | none =>
      simp only [hArg] at h
      cases h
    | some a =>
      simp only [hArg] at h
      cases hNext : G.next s0 a with
      | none =>
        simp only [hNext] at h
        cases h
      | some s' =>
        simp only [hNext] at h
        injection h with hPair
        injection hPair with hS hTr
        subst hS
        subst hTr
        simp only [execActions, hNext]
  | .call idx, s0, sFinal, trace, h =>
    hCall idx s0 sFinal trace h
  | .ifObs wantObs thenBr elseBr, s0, sFinal, trace, h => by
    unfold execBranchSkillAux at h
    split at h
    · exact execBranchSkillAux_sound G obs args recCall hCall thenBr s0 sFinal trace h
    · exact execBranchSkillAux_sound G obs args recCall hCall elseBr s0 sFinal trace h
  | .whileFuel guardObs fuel body, s0, sFinal, trace, h => by
    unfold execBranchSkillAux at h
    exact execWhileFuel_sound G obs (execBranchSkillAux G obs args recCall body)
      (fun s s' tr hb => execBranchSkillAux_sound G obs args recCall hCall body s s' tr hb)
      guardObs fuel s0 sFinal trace h

private theorem execBranchSkill_sound {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (lib : BranchSkillLibrary O A) (args : List A) :
    ∀ (depth : Nat) (expr : BranchSkillExpr O A) (s0 sFinal : S) (trace : List A),
      execBranchSkill G obs lib args depth expr s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | 0, expr, s0, sFinal, trace, h =>
    execBranchSkillAux_sound G obs args (fun _ _ => none)
      (fun _ _ _ _ hc => by cases hc) expr s0 sFinal trace h
  | depth + 1, expr, s0, sFinal, trace, h =>
    execBranchSkillAux_sound G obs args
      (fun idx s' =>
        match lib[idx]? with
        | none => none
        | some body => execBranchSkill G obs lib args depth body s')
      (fun idx s s' tr hc => by
        cases hLib : lib[idx]? with
        | none =>
          rw [hLib] at hc
          cases hc
        | some body =>
          rw [hLib] at hc
          exact execBranchSkill_sound G obs lib args depth body s s' tr hc)
      expr s0 sFinal trace h

private theorem execBranchSkill_validPlan {S O A : Type} [DecidableEq O]
    (P : DetProblem S A) (obs : S → O) (lib : BranchSkillLibrary O A) (args : List A)
    (depth : Nat) (expr : BranchSkillExpr O A) (sFinal : S) (trace : List A)
    (hExec : execBranchSkill P.graph obs lib args depth expr P.current = some (sFinal, trace))
    (hDes : P.desired sFinal = true) :
    isValidPlan P trace = true := by
  unfold isValidPlan
  rw [execBranchSkill_sound P.graph obs lib args depth expr P.current sFinal trace hExec]
  exact hDes

private theorem execWhileFuel_bounded_length {S O A : Type} [DecidableEq O]
    (obs : S → O) (execBody : S → Option (S × List A))
    (hStep : ∀ s s' tr, execBody s = some (s', tr) → tr.length ≤ 1)
    (guardObs : O) :
    ∀ (fuel : Nat) (s0 sFinal : S) (trace : List A),
      execWhileFuel obs execBody guardObs fuel s0 = some (sFinal, trace) →
      trace.length ≤ fuel
  | 0, _, _, _, h => by
    simp only [execWhileFuel] at h
    injection h with hPair
    injection hPair with _ hTr
    subst hTr
    exact Nat.le_refl 0
  | fuel + 1, s0, sFinal, trace, h => by
    unfold execWhileFuel at h
    split at h
    · cases hB : execBody s0 with
      | none =>
        rw [hB] at h
        cases h
      | some p1 =>
        rcases p1 with ⟨s1, tr1⟩
        simp only [hB] at h
        cases hW : execWhileFuel obs execBody guardObs fuel s1 with
        | none =>
          simp only [hW] at h
          cases h
        | some p2 =>
          rcases p2 with ⟨s2, tr2⟩
          simp only [hW] at h
          injection h with hPair
          injection hPair with _ hTr
          subst hTr
          have h1 := hStep s0 s1 tr1 hB
          have h2 := execWhileFuel_bounded_length obs execBody hStep guardObs fuel s1 s2 tr2 hW
          rw [List.length_append]
          omega
    · injection h with hPair
      injection hPair with _ hTr
      subst hTr
      simp

private theorem execBranchSkill_whileFuel_atom_length_le {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (lib : BranchSkillLibrary O A) (args : List A)
    (depth : Nat) (guardObs : O) (fuel : Nat) (a : A) (s0 sFinal : S) (trace : List A)
    (h : execBranchSkill G obs lib args depth (.whileFuel guardObs fuel (.atom a)) s0 =
      some (sFinal, trace)) :
    trace.length ≤ fuel := by
  have hAtomStep :
      ∀ (recCall : Nat → S → Option (S × List A)) (s s' : S) (tr : List A),
        execBranchSkillAux G obs args recCall (.atom a) s = some (s', tr) →
        tr.length ≤ 1 := by
    intro recCall s s' tr hb
    unfold execBranchSkillAux at hb
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at hb
      cases hb
    | some s1 =>
      rw [hNext] at hb
      injection hb with hPair
      injection hPair with _ hTr
      subst hTr
      exact Nat.le_refl 1
  cases depth with
  | zero =>
    exact execWhileFuel_bounded_length obs _ (hAtomStep _) guardObs fuel s0 sFinal trace h
  | succ d =>
    exact execWhileFuel_bounded_length obs _ (hAtomStep _) guardObs fuel s0 sFinal trace h

/-!
## 3. Witness A: Branching vs. Straight-Line Separation (`branchingGateWorld`)
-/

/-- Three-state gate world distinguishing left-gate and right-gate starts. -/
inductive GateState : Type where
  | leftGate
  | rightGate
  | done
  deriving DecidableEq

/-- Two-action alphabet for `branchingGateWorld`. -/
inductive GateAction : Type where
  | goLeft
  | goRight
  deriving DecidableEq

/-- Observation classifying `.leftGate` as `true` and `.rightGate` as `false`. -/
def gateObs : GateState → Bool
  | .leftGate => true
  | .rightGate => false
  | .done => true

/-- Deterministic gate graph: `.leftGate` requires `.goLeft`, `.rightGate` requires `.goRight`;
    mismatched moves fail closed to `none`. -/
def gateGraph : DetGraph GateState GateAction where
  next
    | .leftGate, .goLeft => some .done
    | .rightGate, .goRight => some .done
    | _, _ => none
  cost _ _ := 1

/-- Branching gate problem starting at `start` with goal `.done`. -/
def branchingGateWorld (start : GateState) : DetProblem GateState GateAction where
  graph := gateGraph
  current := start
  desired s := decide (s = .done)

/-- Single observation-branching skill solving both `.leftGate` and `.rightGate`. -/
def gateSkill : BranchSkillExpr Bool GateAction :=
  .ifObs true (.atom .goLeft) (.atom .goRight)

private theorem gateSkill_solves_left (lib : BranchSkillLibrary Bool GateAction)
    (args : List GateAction) (depth : Nat) :
    execBranchSkill gateGraph gateObs lib args depth gateSkill .leftGate =
      some (.done, [.goLeft]) := by
  cases depth <;> rfl

private theorem gateSkill_solves_right (lib : BranchSkillLibrary Bool GateAction)
    (args : List GateAction) (depth : Nat) :
    execBranchSkill gateGraph gateObs lib args depth gateSkill .rightGate =
      some (.done, [.goRight]) := by
  cases depth <;> rfl

private theorem no_straightline_plan_solves_both_gates :
    ∀ acts : List GateAction,
      ¬ (execActions gateGraph .leftGate acts = some .done ∧
         execActions gateGraph .rightGate acts = some .done) := by
  intro acts hBoth
  cases acts with
  | nil =>
    cases hBoth.1
  | cons a rest =>
    cases a with
    | goLeft =>
      have hRight : execActions gateGraph .rightGate (.goLeft :: rest) = none := rfl
      rw [hRight] at hBoth
      cases hBoth.2
    | goRight =>
      have hLeft : execActions gateGraph .leftGate (.goRight :: rest) = none := rfl
      rw [hLeft] at hBoth
      cases hBoth.1

/-!
## 4. Witness B: Fuel-Bounded Loop (`countdownWorld`) & Exhaustion Control
-/

/-- Deterministic countdown graph on `Nat`: `n + 1` steps to `n` on `()`, `0` halts (`none`). -/
def countdownGraph : DetGraph Nat Unit where
  next
    | 0, () => none
    | n + 1, () => some n
  cost _ _ := 1

/-- Observation testing whether the counter is strictly positive. -/
def countdownObs (s : Nat) : Bool :=
  decide (0 < s)

/-- Countdown problem starting at `n` with goal `0`. -/
def countdownWorld (n : Nat) : DetProblem Nat Unit where
  graph := countdownGraph
  current := n
  desired s := decide (s = 0)

/-- Fuel-bounded countdown loop: step while `obs s = true`, up to `fuel` iterations. -/
def countdownLoop (fuel : Nat) : BranchSkillExpr Bool Unit :=
  .whileFuel true fuel (.atom ())

private theorem execWhileFuel_countdown_any_args (args : List Unit)
    (recCall : Nat → Nat → Option (Nat × List Unit)) :
    ∀ (n fuel : Nat), n ≤ fuel →
      execWhileFuel countdownObs
        (execBranchSkillAux countdownGraph countdownObs args recCall (.atom ()))
        true fuel n = some (0, List.replicate n ())
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => by
    have hObs0 : countdownObs 0 = false := rfl
    unfold execWhileFuel
    simp only [hObs0, Bool.false_eq_true, ↓reduceIte, List.replicate_zero]
  | _ + 1, 0, hLe => by omega
  | n + 1, fuel + 1, hLe => by
    have hObs : countdownObs (n + 1) = true := decide_eq_true (Nat.zero_lt_succ n)
    have hAtom :
        execBranchSkillAux countdownGraph countdownObs args recCall (.atom ()) (n + 1) =
          some (n, [()]) := rfl
    unfold execWhileFuel
    simp only [hObs, ↓reduceIte, hAtom]
    rw [execWhileFuel_countdown_any_args args recCall n fuel (by omega)]
    rfl

private theorem countdownLoop_solves (n fuel : Nat) (hLe : n ≤ fuel)
    (lib : BranchSkillLibrary Bool Unit) (args : List Unit) (depth : Nat) :
    execBranchSkill countdownGraph countdownObs lib args depth (countdownLoop fuel) n =
      some (0, List.replicate n ()) := by
  cases depth with
  | zero => exact execWhileFuel_countdown_any_args args _ n fuel hLe
  | succ d => exact execWhileFuel_countdown_any_args args _ n fuel hLe

private theorem detExecCost_countdown :
    ∀ (n : Nat), detExecCost countdownGraph n (List.replicate n ()) = n
  | 0 => rfl
  | n + 1 => by
    have hNext : countdownGraph.next (n + 1) () = some n := rfl
    have hCost : countdownGraph.cost (n + 1) () = 1 := rfl
    simp only [List.replicate_succ, detExecCost, hNext, hCost]
    rw [detExecCost_countdown n]
    omega

private theorem countdownLoop_zero_exhausted (n : Nat) (lib : BranchSkillLibrary Bool Unit)
    (args : List Unit) (depth : Nat) :
    execBranchSkill countdownGraph countdownObs lib args depth (countdownLoop 0) (n + 1) =
      some (n + 1, []) := by
  cases depth <;> rfl

/-!
## 5. Witness C: Parameterized Template Generalization & Two-Part Family Compression
-/

/-- Shared setup action `m` inside `Fin (m + 2)`. -/
def setupAction (m : Nat) : Fin (m + 2) :=
  ⟨m, by omega⟩

/-- Shared teardown action `m + 1` inside `Fin (m + 2)`. -/
def teardownAction (m : Nat) : Fin (m + 2) :=
  ⟨m + 1, by omega⟩

/-- Task-specific middle action `target.val < m` embedded inside `Fin (m + 2)`. -/
def targetAction {m : Nat} (target : Fin m) : Fin (m + 2) :=
  ⟨target.val, by omega⟩

/-- Concrete 5-step task graph on `Fin 6` over `Fin (m + 2)`:
    `0 -setup-> 1 -setup-> 2 -target-> 3 -teardown-> 4 -teardown-> 5`. -/
def targetTaskGraph (m : Nat) (target : Fin m) : DetGraph (Fin 6) (Fin (m + 2)) where
  next s a :=
    match s.val with
    | 0 => if a = setupAction m then some ⟨1, by decide⟩ else none
    | 1 => if a = setupAction m then some ⟨2, by decide⟩ else none
    | 2 => if a = targetAction target then some ⟨3, by decide⟩ else none
    | 3 => if a = teardownAction m then some ⟨4, by decide⟩ else none
    | 4 => if a = teardownAction m then some ⟨5, by decide⟩ else none
    | _ => none
  cost _ _ := 1

/-- Concrete 5-step task problem for family size `m` and slot target `target : Fin m`. -/
def targetTaskWorld (m : Nat) (target : Fin m) : DetProblem (Fin 6) (Fin (m + 2)) where
  graph := targetTaskGraph m target
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 5)

/-- Single parameterized skill template solving every `targetTaskWorld m target`:
    two setup atoms, parameter slot `0`, and two teardown atoms. -/
def targetTemplate (m : Nat) : BranchSkillExpr Unit (Fin (m + 2)) :=
  .seq (.seq (.atom (setupAction m)) (.atom (setupAction m)))
       (.seq (.param 0) (.seq (.atom (teardownAction m)) (.atom (teardownAction m))))

/-- Concrete 5-step trace produced by invoking `targetTemplate m` with `[targetAction target]`. -/
def targetPlan (m : Nat) (target : Fin m) : List (Fin (m + 2)) :=
  [setupAction m, setupAction m, targetAction target, teardownAction m, teardownAction m]

private theorem targetTemplate_solves_all (m : Nat) (target : Fin m) :
    execBranchSkill (targetTaskGraph m target) (fun _ => ()) [targetTemplate m]
      [targetAction target] 2 (.call 0) ⟨0, by decide⟩ =
      some (⟨5, by decide⟩, targetPlan m target) := by
  simp only [execBranchSkill, execBranchSkillAux, targetTemplate, targetTaskGraph,
    targetPlan, ↓reduceIte, List.getElem?_cons_zero, List.cons_append, List.nil_append]

private theorem targetPlan_cost_five (m : Nat) (target : Fin m) :
    detExecCost (targetTaskGraph m target) ⟨0, by decide⟩ (targetPlan m target) = 5 := by
  simp only [targetPlan, detExecCost, targetTaskGraph, ↓reduceIte]

private theorem targetPlan_distinct_fails (m : Nat) (t1 t2 : Fin m) (hNe : t1 ≠ t2) :
    execActions (targetTaskGraph m t2) ⟨0, by decide⟩ (targetPlan m t1) = none := by
  have hActNe : targetAction t1 ≠ targetAction t2 := by
    intro hEq
    apply hNe
    apply Fin.ext
    exact congrArg (Fin.val (n := m + 2)) hEq
  simp only [targetPlan, execActions, targetTaskGraph, ↓reduceIte, hActNe]

private theorem branchFamilyTotalMdlBits_replicate {O A : Type} (actionBits obsBits : Nat)
    (lib : BranchSkillLibrary O A) (m idx argCount : Nat) :
    branchFamilyTotalMdlBits actionBits obsBits lib (List.replicate m (idx, argCount)) =
      branchLibBits actionBits obsBits lib + m * branchInvocationBits actionBits idx argCount := by
  unfold branchFamilyTotalMdlBits
  congr 1
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.succ_mul]
    omega

private theorem natBitWidth_target_ge_three (m : Nat) (hm : 3 ≤ m) :
    3 ≤ natBitWidth (m + 2) := by
  unfold natBitWidth
  have hNot : ¬ m + 2 ≤ 1 := by omega
  simp only [hNot, ↓reduceIte]
  have hLe : 2 ^ 2 ≤ m + 2 - 1 := by omega
  have hLog : 2 ≤ Nat.log2 (m + 2 - 1) := (Nat.le_log2 (by omega)).2 hLe
  omega

private theorem targetTemplate_beats_flat_family (m actionBits obsBits : Nat)
    (hm : 3 ≤ m) (hAct : 2 ≤ actionBits) :
    branchLibBits actionBits obsBits [targetTemplate m] +
        m * branchInvocationBits actionBits 0 1 <
      m * flatBits actionBits 5 := by
  have hLib :
      branchLibBits actionBits obsBits [targetTemplate m] = 22 + 4 * actionBits := by
    have hG0 : eliasGammaBits 0 = 1 := rfl
    simp only [branchLibBits, branchLibEntryBits, targetTemplate, branchExprBits,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hG0]
    omega
  have hInv : branchInvocationBits actionBits 0 1 = 7 + actionBits := by
    have hG0 : eliasGammaBits 0 = 1 := rfl
    have hG1 : eliasGammaBits 1 = 3 := rfl
    unfold branchInvocationBits
    rw [hG0, hG1]
    omega
  have hFlat : flatBits actionBits 5 = 10 + 5 * actionBits := by
    unfold flatBits
    omega
  rw [hLib, hInv, hFlat]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hAct
  have hLhsMul : (r + 3) * (7 + (b + 2)) = r * b + 9 * r + 3 * b + 27 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hRhsMul : (r + 3) * (10 + 5 * (b + 2)) = 5 * (r * b) + 20 * r + 15 * b + 60 := by
    have hRight : 10 + 5 * (b + 2) = 5 * b + 20 := by omega
    rw [hRight, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hAssoc : r * (5 * b) = 5 * (r * b) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r 5, Nat.mul_assoc]
    omega
  omega

/-!
## 6. Fail-Closed Negative Control Lemmas
-/

private theorem execBranchSkill_param_oob {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (lib : BranchSkillLibrary O A) (args : List A)
    (depth slot : Nat) (s : S) (hGe : args.length ≤ slot) :
    execBranchSkill G obs lib args depth (.param slot) s = none := by
  have hNone : args[slot]? = none := list_getElem?_none_of_ge_bps args slot hGe
  cases depth with
  | zero =>
    unfold execBranchSkill execBranchSkillAux
    rw [hNone]
  | succ d =>
    unfold execBranchSkill execBranchSkillAux
    rw [hNone]

private theorem execBranchSkill_call_oob {S O A : Type} [DecidableEq O]
    (G : DetGraph S A) (obs : S → O) (lib : BranchSkillLibrary O A) (args : List A)
    (depth idx : Nat) (s : S) (hGe : lib.length ≤ idx) :
    execBranchSkill G obs lib args depth (.call idx) s = none := by
  have hNone : lib[idx]? = none := list_getElem?_none_of_ge_bps lib idx hGe
  cases depth with
  | zero => rfl
  | succ d =>
    unfold execBranchSkill execBranchSkillAux
    rw [hNone]

/-!
## 7. Headline Theorem (`Link.branching_parameterized_skills_sound_and_compress`)
-/

/-- **Theorem 27 (`branching_parameterized_skills_sound_and_compress`)**:
    1. *Execution Soundness & Observation-Gated Bounded-Loop Halting*:
       - Every successful live execution `execBranchSkill G obs lib args depth expr s0 = some (sFinal, trace)`
         produces a graph-legal trace (`execActions G s0 trace = some sFinal`), and therefore
         a verified `isValidPlan P trace = true` whenever `P.desired sFinal = true`.
       - Every `.whileFuel guardObs fuel (.atom a)` loop produces a trace of length `≤ fuel`.
       - For every `n ≤ fuel`, a single dynamic loop `countdownLoop fuel` solves `countdownWorld n`
         in exact `n` steps with `isValidPlan = true` and `detExecCost = n` (exiting cleanly
         via `countdownObs 0 = false` on the `else` branch whenever `fuel > n`).
    2. *Branching vs. Straight-Line Separation*:
       - Both `.leftGate` and `.rightGate` have non-trivial problem gaps (`desired = false`).
       - The single observation-branching skill `gateSkill` solves BOTH `.leftGate` and
         `.rightGate` to `.done` with verified 1-step traces.
       - No straight-line `List GateAction` solves both `.leftGate` and `.rightGate`.
    3. *Parameterized Template Generalization & Kraft-McMillan Two-Part Family Compression*:
       - For every `m ≥ 3` and EVERY `target : Fin m`, `targetTaskWorld m target` has a
         non-trivial problem gap, the single template `targetTemplate m` stored once in
         `[targetTemplate m]` solves `targetTaskWorld m target` via `.call 0` with
         `args = [targetAction target]` at exact `detExecCost = 5` and `isValidPlan = true`,
         and distinct targets' flat plans fail on each other.
       - Injective fixed-width encoding of `Fin (m + 2)` requires
         `actionBits ≥ natBitWidth (m + 2) ≥ 3` (with `3 ≤ natBitWidth (m + 2)` and
         `2 ≤ natBitWidth (m + 2)` proved directly, noting `targetTemplate m` uses
         `O = Unit` with no observation nodes), subsumed by `2 ≤ actionBits`.
       - Conditioned on fixed out-of-band family size `m` (matching the fixed-`m` flat
         baseline `m * flatBits actionBits 5`, where any shared `eliasGammaBits m` header
         cancels identically on both sides), for every `m ≥ 3`, `actionBits ≥ 2`, and
         `obsBits : Nat`, `branchFamilyTotalMdlBits` over `m` invocations of `(0, 1)` equals
         `branchLibBits actionBits obsBits [targetTemplate m] + m * branchInvocationBits actionBits 0 1`
         and is strictly less than `m * flatBits actionBits 5`.
    4. *Fail-Closed Negative Controls*:
       - Out-of-bounds `param slot` (`args.length ≤ slot`) returns `none`.
       - Out-of-bounds `call idx` (`lib.length ≤ idx`) returns `none`.
       - Zero call depth (`depth = 0`) on `.call idx` returns `none`.
       - Exhausted `countdownLoop 0` on `countdownWorld (n + 1)` halts cleanly at `n + 1`
         with empty trace `[]` and `(countdownWorld (n + 1)).desired (n + 1) = false`. -/
theorem branching_parameterized_skills_sound_and_compress :
    ((∀ {S O A : Type} [DecidableEq O] (G : DetGraph S A) (obs : S → O)
        (lib : BranchSkillLibrary O A) (args : List A) (depth : Nat)
        (expr : BranchSkillExpr O A) (s0 sFinal : S) (trace : List A),
        execBranchSkill G obs lib args depth expr s0 = some (sFinal, trace) →
        execActions G s0 trace = some sFinal) ∧
     (∀ {S O A : Type} [DecidableEq O] (P : DetProblem S A) (obs : S → O)
        (lib : BranchSkillLibrary O A) (args : List A) (depth : Nat)
        (expr : BranchSkillExpr O A) (sFinal : S) (trace : List A),
        execBranchSkill P.graph obs lib args depth expr P.current = some (sFinal, trace) →
        P.desired sFinal = true →
        isValidPlan P trace = true) ∧
     (∀ {S O A : Type} [DecidableEq O] (G : DetGraph S A) (obs : S → O)
        (lib : BranchSkillLibrary O A) (args : List A) (depth : Nat)
        (guardObs : O) (fuel : Nat) (a : A) (s0 sFinal : S) (trace : List A),
        execBranchSkill G obs lib args depth (.whileFuel guardObs fuel (.atom a)) s0 =
          some (sFinal, trace) →
        trace.length ≤ fuel) ∧
     (∀ (n fuel : Nat) (lib : BranchSkillLibrary Bool Unit) (args : List Unit) (depth : Nat),
        n ≤ fuel →
        execBranchSkill countdownGraph countdownObs lib args depth (countdownLoop fuel) n =
          some (0, List.replicate n ()) ∧
        (List.replicate n ()).length = n ∧
        isValidPlan (countdownWorld n) (List.replicate n ()) = true ∧
        detExecCost countdownGraph n (List.replicate n ()) = n)) ∧
    ((branchingGateWorld .leftGate).desired .leftGate = false ∧
     (branchingGateWorld .rightGate).desired .rightGate = false ∧
     (∀ (lib : BranchSkillLibrary Bool GateAction) (args : List GateAction) (depth : Nat),
        execBranchSkill gateGraph gateObs lib args depth gateSkill .leftGate =
          some (.done, [.goLeft]) ∧
        execBranchSkill gateGraph gateObs lib args depth gateSkill .rightGate =
          some (.done, [.goRight])) ∧
     isValidPlan (branchingGateWorld .leftGate) [.goLeft] = true ∧
     isValidPlan (branchingGateWorld .rightGate) [.goRight] = true ∧
     (∀ acts : List GateAction,
        ¬ (execActions gateGraph .leftGate acts = some .done ∧
           execActions gateGraph .rightGate acts = some .done))) ∧
    (∀ (m : Nat), 3 ≤ m →
      3 ≤ natBitWidth (m + 2) ∧
      2 ≤ natBitWidth (m + 2) ∧
      (∀ (target : Fin m),
        (targetTaskWorld m target).desired (targetTaskWorld m target).current = false ∧
        execBranchSkill (targetTaskGraph m target) (fun _ => ()) [targetTemplate m]
          [targetAction target] 2 (.call 0) ⟨0, by decide⟩ =
          some (⟨5, by decide⟩, targetPlan m target) ∧
        isValidPlan (targetTaskWorld m target) (targetPlan m target) = true ∧
        detExecCost (targetTaskGraph m target) ⟨0, by decide⟩ (targetPlan m target) = 5) ∧
      (∀ (t1 t2 : Fin m), t1 ≠ t2 →
        execActions (targetTaskGraph m t2) ⟨0, by decide⟩ (targetPlan m t1) = none) ∧
      (∀ (actionBits obsBits : Nat), 2 ≤ actionBits →
        branchFamilyTotalMdlBits actionBits obsBits [targetTemplate m] (List.replicate m (0, 1)) =
          branchLibBits actionBits obsBits [targetTemplate m] +
            m * branchInvocationBits actionBits 0 1 ∧
        branchLibBits actionBits obsBits [targetTemplate m] +
            m * branchInvocationBits actionBits 0 1 <
          m * flatBits actionBits 5)) ∧
    ((∀ {S O A : Type} [DecidableEq O] (G : DetGraph S A) (obs : S → O)
        (lib : BranchSkillLibrary O A) (args : List A) (depth slot : Nat) (s : S),
        args.length ≤ slot →
        execBranchSkill G obs lib args depth (.param slot) s = none) ∧
     (∀ {S O A : Type} [DecidableEq O] (G : DetGraph S A) (obs : S → O)
        (lib : BranchSkillLibrary O A) (args : List A) (depth idx : Nat) (s : S),
        lib.length ≤ idx →
        execBranchSkill G obs lib args depth (.call idx) s = none) ∧
     (∀ {S O A : Type} [DecidableEq O] (G : DetGraph S A) (obs : S → O)
        (lib : BranchSkillLibrary O A) (args : List A) (idx : Nat) (s : S),
        execBranchSkill G obs lib args 0 (.call idx) s = none) ∧
     (∀ (n : Nat) (lib : BranchSkillLibrary Bool Unit) (args : List Unit) (depth : Nat),
        execBranchSkill countdownGraph countdownObs lib args depth (countdownLoop 0) (n + 1) =
          some (n + 1, []) ∧
        (countdownWorld (n + 1)).desired (n + 1) = false)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro S O A _ G obs lib args depth expr s0 sFinal trace hExec
    exact execBranchSkill_sound G obs lib args depth expr s0 sFinal trace hExec
  · intro S O A _ P obs lib args depth expr sFinal trace hExec hDes
    exact execBranchSkill_validPlan P obs lib args depth expr sFinal trace hExec hDes
  · intro S O A _ G obs lib args depth guardObs fuel a s0 sFinal trace hExec
    exact execBranchSkill_whileFuel_atom_length_le G obs lib args depth guardObs fuel a s0 sFinal trace hExec
  · intro n fuel lib args depth hLe
    have hSol := countdownLoop_solves n fuel hLe lib args depth
    have hValid : isValidPlan (countdownWorld n) (List.replicate n ()) = true :=
      execBranchSkill_validPlan (countdownWorld n) countdownObs lib args depth
        (countdownLoop fuel) 0 (List.replicate n ()) hSol rfl
    exact ⟨hSol, List.length_replicate, hValid, detExecCost_countdown n⟩
  · intro lib args depth
    exact ⟨gateSkill_solves_left lib args depth, gateSkill_solves_right lib args depth⟩
  · exact no_straightline_plan_solves_both_gates
  · intro m hm
    have hW3 : 3 ≤ natBitWidth (m + 2) := natBitWidth_target_ge_three m hm
    refine ⟨hW3, by omega, ?_, ?_, ?_⟩
    · intro target
      have hSol := targetTemplate_solves_all m target
      have hValid : isValidPlan (targetTaskWorld m target) (targetPlan m target) = true :=
        execBranchSkill_validPlan (targetTaskWorld m target) (fun _ => ()) [targetTemplate m]
          [targetAction target] 2 (.call 0) ⟨5, by decide⟩ (targetPlan m target) hSol rfl
      exact ⟨rfl, hSol, hValid, targetPlan_cost_five m target⟩
    · intro t1 t2 hNe
      exact targetPlan_distinct_fails m t1 t2 hNe
    · intro actionBits obsBits hAct
      exact ⟨branchFamilyTotalMdlBits_replicate actionBits obsBits [targetTemplate m] m 0 1,
        targetTemplate_beats_flat_family m actionBits obsBits hm hAct⟩
  · intro S O A _ G obs lib args depth slot s hGe
    exact execBranchSkill_param_oob G obs lib args depth slot s hGe
  · intro S O A _ G obs lib args depth idx s hGe
    exact execBranchSkill_call_oob G obs lib args depth idx s hGe
  · intro S O A _ G obs lib args idx s
    rfl
  · intro n lib args depth
    exact ⟨countdownLoop_zero_exhausted n lib args depth, rfl⟩

end Link
