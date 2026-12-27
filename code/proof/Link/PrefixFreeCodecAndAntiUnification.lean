import Link.BranchingParameterizedSkills

/-!
# Link.PrefixFreeCodecAndAntiUnification: Executable Bit Codec, Call-Site Arguments & Structural Anti-Unification

This module closes three foundational gaps left open by `Link.BranchingParameterizedSkills`:
1. **Executable bit-level prefix-free codec (`List Bool`)** with kernel-checked self-delimiting
   prefix-free left-inverse round-trips (`decode (encode x ++ rest) = some (x, rest)`) and exact
   length identities for fixed-width unsigned integers, Elias-gamma codes, parameterized skill ASTs
   with call-site argument lists, and multi-entry skill libraries.
2. **True call-site argument passing (`ParamSkillExpr.call idx argActions`)** with fresh
   argument frame binding at every nested call site and total depth-bounded execution soundness,
   witnessed by a 2-level nested hierarchical composition passing distinct arguments to two
   sibling calls of a shared inner skill.
3. **Constructive Plotkin structural anti-unification (`antiUnifyPair`)** with universal
   template-reproduction soundness and automatic zero-hint skill synthesis plus verified actual
   bitstream MDL compression on `targetTaskWorld` for every family size `m ≥ 3`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Defines executable fixed-width unsigned binary coding (`encodeNatFixed` / `decodeNatFixed`),
  executable self-delimiting Elias-gamma coding (`encodeEliasGamma` / `decodeEliasGamma`),
  and fixed-width action-list coding (`encodeNatFixedList` / `decodeNatFixedList`), proving
  exact bitstream lengths and exact `++ rest` self-delimiting prefix-free left-inverse round-trips.
- Defines `ParamSkillExpr` over `Nat` action codes with four constructors:
  - `.atom a` (2-bit tag `00` + `actionBits` fixed-width code),
  - `.seq p q` (2-bit tag `01` + child bitstreams),
  - `.param slot` (2-bit tag `10` + Elias-gamma `slot`),
  - `.call idx argActions` (2-bit tag `11` + Elias-gamma `idx` + Elias-gamma `argActions.length`
    + `argActions.length * actionBits` fixed-width action codes),
  whose constructor tag Kraft sum equals `4 * 2⁻² = 1` exactly.
- Defines executable `encodeParamSkill` / `decodeParamSkill` and `encodeParamLibrary` /
  `decodeParamLibrary` (1-bit `true` continuation flag per entry plus 1-bit `false` stop bit),
  proving exact length identities (`paramSkillBits` and `paramLibBits`) and exact self-delimiting
  prefix-free left-inverse round-trips for every `WellFormedParamExpr actionBits` expression and
  library.
- Defines total depth-bounded execution `execParamSkill` where `.call idx callArgs` evaluates
  `lib[idx]?` under freshly bound `callArgs` (never leaking stale ambient `args`), proving
  universal `execActions` and `isValidPlan` soundness plus a concrete 2-level nested dual-call
  witness (`dualStageWorld`, `dualStageLibrary`) solving a 6-step dual-stage task at exact cost `6`.
- Defines constructive Plotkin structural anti-unification `antiUnifyPair` (with co-varying slot
  reuse over equal-length non-empty traces, witnessed concretely on `[0, 1, 2, 1]` vs
  `[0, 3, 4, 3]`), proving universal reproduction soundness
  (`evalParamTemplate args1 tmpl = some t1 ∧ evalParamTemplate args2 tmpl = some t2`) and
  automatic synthesis + generalization + actual encoded bitstream compression on
  `targetTaskWorldNat m target` for every `m ≥ 3` and every injective `actionBits ≥ natBitWidth (m + 2)`
  against `m * flatBits actionBits 5` (where `flatBits actionBits 5 = 5 * (2 + actionBits)` is
  the `.atom`-tagged flat baseline, which is strictly shorter/stricter than flat `ParamSkillExpr`
  trees that also pay four 2-bit `.seq` tags).
- Proves fail-closed negative controls: truncated bitstreams decode to `none`, empty or
  unequal-length traces make `antiUnifyPair` return `none`, and out-of-bounds `.param`,
  out-of-bounds `.call`, and zero call depth (`depth = 0`) all fail closed to `none`.

Does not prove:
- Automatic anti-unification of variable-length traces, branching `ifObs` programs, or loop
  `whileFuel` bodies beyond equal-length straight-line action traces.
- Self-delimiting encoding of variable-length multi-task invocation lists without an out-of-band
  family size `m` (matching the fixed-`m` flat baseline `m * flatBits actionBits 5`, where any
  shared `eliasGammaBits m` count header cancels identically on both sides).
- Unbounded recursion or non-terminating evaluation without an explicit call-depth bound.
- Stochastic, continuous, or real-valued codecs outside Link Theory's strictly discrete,
  deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Executable Fixed-Width & Elias-Gamma Bitstream Codecs (`List Bool`)
-/

/-- Encode natural number `n` in `width` bits (LSB-first). Exact for all `n < 2 ^ width`. -/
def encodeNatFixed : Nat → Nat → List Bool
  | 0, _ => []
  | width + 1, n => decide (n % 2 = 1) :: encodeNatFixed width (n / 2)

/-- Decode a `width`-bit LSB-first unsigned integer from the front of `bits`, returning the
    decoded number and remaining tail bits, or `none` if fewer than `width` bits remain. -/
def decodeNatFixed : Nat → List Bool → Option (Nat × List Bool)
  | 0, bits => some (0, bits)
  | _ + 1, [] => none
  | width + 1, b :: bits =>
    match decodeNatFixed width bits with
    | none => none
    | some (val, rest) => some (2 * val + (if b then 1 else 0), rest)

private theorem encodeNatFixed_length :
    ∀ (width n : Nat), (encodeNatFixed width n).length = width
  | 0, _ => rfl
  | width + 1, n => by
    simp only [encodeNatFixed, List.length_cons, encodeNatFixed_length width (n / 2)]

private theorem decodeNatFixed_roundtrip :
    ∀ (width n : Nat) (rest : List Bool),
      n < 2 ^ width →
      decodeNatFixed width (encodeNatFixed width n ++ rest) = some (n, rest)
  | 0, n, rest, hLt => by
    have hZero : n = 0 := by
      simp only [Nat.pow_zero] at hLt
      omega
    subst hZero
    rfl
  | width + 1, n, rest, hLt => by
    have hDivLt : n / 2 < 2 ^ width := by
      have hPow : 2 ^ (width + 1) = 2 ^ width * 2 := Nat.pow_succ 2 width
      omega
    simp only [encodeNatFixed, List.cons_append, decodeNatFixed]
    rw [decodeNatFixed_roundtrip width (n / 2) rest hDivLt]
    dsimp only
    have hRec : 2 * (n / 2) + (if decide (n % 2 = 1) = true then 1 else 0) = n := by
      by_cases hMod : n % 2 = 1
      · simp only [hMod, decide_true, ↓reduceIte]
        omega
      · simp only [hMod, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    rw [hRec]

/-- Count leading `false` bits until the first `true` delimiter bit. Fails closed to `none`
    if no `true` delimiter appears before end-of-stream. -/
def countLeadingZerosAux (acc : Nat) : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => countLeadingZerosAux (acc + 1) rest
  | true :: rest => some (acc, rest)

/-- Executable self-delimiting Elias-gamma encoder for `n : Nat` (encoding positive integer
    `m = n + 1 ≥ 1` using `k = Nat.log2 m` leading `false` bits, a `true` delimiter bit,
    and `k` fixed-width LSB-first bits for `m - 2 ^ k`). -/
def encodeEliasGamma (n : Nat) : List Bool :=
  let m := n + 1
  let k := Nat.log2 m
  List.replicate k false ++ (true :: encodeNatFixed k (m - 2 ^ k))

/-- Executable self-delimiting Elias-gamma decoder returning `(n, rest)` or `none` on any
    truncated bitstream. -/
def decodeEliasGamma (bits : List Bool) : Option (Nat × List Bool) :=
  match countLeadingZerosAux 0 bits with
  | none => none
  | some (k, afterOne) =>
    match decodeNatFixed k afterOne with
    | none => none
    | some (rem, rest) => some (2 ^ k + rem - 1, rest)

private theorem countLeadingZerosAux_replicate :
    ∀ (k acc : Nat) (tail : List Bool),
      countLeadingZerosAux acc (List.replicate k false ++ (true :: tail)) = some (acc + k, tail)
  | 0, acc, tail => by
    simp only [List.replicate_zero, List.nil_append, countLeadingZerosAux, Nat.add_zero]
  | k + 1, acc, tail => by
    simp only [List.replicate_succ, List.cons_append, countLeadingZerosAux]
    rw [countLeadingZerosAux_replicate k (acc + 1) tail]
    have hEq : acc + 1 + k = acc + (k + 1) := by omega
    rw [hEq]

private theorem encodeEliasGamma_length (n : Nat) :
    (encodeEliasGamma n).length = eliasGammaBits n := by
  unfold encodeEliasGamma eliasGammaBits
  simp only [List.length_append, List.length_replicate, List.length_cons, encodeNatFixed_length]
  omega

private theorem decodeEliasGamma_roundtrip (n : Nat) (rest : List Bool) :
    decodeEliasGamma (encodeEliasGamma n ++ rest) = some (n, rest) := by
  unfold encodeEliasGamma decodeEliasGamma
  have hNe : n + 1 ≠ 0 := by omega
  have hPowLe : 2 ^ Nat.log2 (n + 1) ≤ n + 1 :=
    (Nat.le_log2 hNe).1 (Nat.le_refl (Nat.log2 (n + 1)))
  have hPowLt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) :=
    (Nat.log2_lt hNe).1 (Nat.lt_succ_self (Nat.log2 (n + 1)))
  have hRemLt : n + 1 - 2 ^ Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) := by
    have hPowSucc : 2 ^ (Nat.log2 (n + 1) + 1) = 2 ^ Nat.log2 (n + 1) * 2 :=
      Nat.pow_succ 2 (Nat.log2 (n + 1))
    omega
  rw [List.append_assoc, List.cons_append]
  rw [countLeadingZerosAux_replicate (Nat.log2 (n + 1)) 0
    (encodeNatFixed (Nat.log2 (n + 1)) (n + 1 - 2 ^ Nat.log2 (n + 1)) ++ rest)]
  simp only [Nat.zero_add]
  rw [decodeNatFixed_roundtrip (Nat.log2 (n + 1)) (n + 1 - 2 ^ Nat.log2 (n + 1)) rest hRemLt]
  dsimp only
  have hVal : 2 ^ Nat.log2 (n + 1) + (n + 1 - 2 ^ Nat.log2 (n + 1)) - 1 = n := by omega
  rw [hVal]

/-- Encode a list of `Nat` action codes using `width` fixed bits per element. -/
def encodeNatFixedList (width : Nat) : List Nat → List Bool
  | [] => []
  | a :: xs => encodeNatFixed width a ++ encodeNatFixedList width xs

/-- Decode `count` fixed-width `width`-bit unsigned integers from the front of `bits`. -/
def decodeNatFixedList (width : Nat) : Nat → List Bool → Option (List Nat × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits =>
    match decodeNatFixed width bits with
    | none => none
    | some (a, bits1) =>
      match decodeNatFixedList width count bits1 with
      | none => none
      | some (xs, rest) => some (a :: xs, rest)

private theorem encodeNatFixedList_length (width : Nat) :
    ∀ (xs : List Nat), (encodeNatFixedList width xs).length = xs.length * width
  | [] => by simp only [encodeNatFixedList, List.length_nil, Nat.zero_mul]
  | a :: xs => by
    simp only [encodeNatFixedList, List.length_append, encodeNatFixed_length,
      encodeNatFixedList_length width xs, List.length_cons, Nat.succ_mul]
    omega

private theorem decodeNatFixedList_roundtrip (width : Nat) :
    ∀ (xs : List Nat) (rest : List Bool),
      (∀ a, a ∈ xs → a < 2 ^ width) →
      decodeNatFixedList width xs.length (encodeNatFixedList width xs ++ rest) = some (xs, rest)
  | [], rest, _ => rfl
  | a :: xs, rest, hWf => by
    have hA : a < 2 ^ width := hWf a (List.mem_cons_self)
    have hXs : ∀ x, x ∈ xs → x < 2 ^ width := fun x hx =>
      hWf x (List.mem_cons_of_mem a hx)
    simp only [encodeNatFixedList, List.length_cons, decodeNatFixedList, List.append_assoc]
    rw [decodeNatFixed_roundtrip width a (encodeNatFixedList width xs ++ rest) hA]
    dsimp only
    rw [decodeNatFixedList_roundtrip width xs rest hXs]

/-!
## 2. Parameterized Skill AST with Call-Site Arguments & Executable Prefix-Free Codec
-/

/-- Parameterized skill expression AST over `Nat` action codes supporting true call-site
    argument passing (`.call idx argActions`). -/
inductive ParamSkillExpr : Type where
  | atom (a : Nat)
  | seq (p q : ParamSkillExpr)
  | param (slot : Nat)
  | call (idx : Nat) (argActions : List Nat)
  deriving DecidableEq

/-- Structural node count of a `ParamSkillExpr` (strictly positive for every expression). -/
def paramExprSize : ParamSkillExpr → Nat
  | .atom _ => 1
  | .seq p q => 1 + paramExprSize p + paramExprSize q
  | .param _ => 1
  | .call _ _ => 1

/-- Well-formedness predicate ensuring every action code inside `e` fits in `actionBits` bits. -/
def WellFormedParamExpr (actionBits : Nat) : ParamSkillExpr → Prop
  | .atom a => a < 2 ^ actionBits
  | .seq p q => WellFormedParamExpr actionBits p ∧ WellFormedParamExpr actionBits q
  | .param _ => True
  | .call _ argActions => ∀ a, a ∈ argActions → a < 2 ^ actionBits

/-- Exact prefix-free bit length of `ParamSkillExpr` (tag Kraft sum `4 * 2⁻² = 1`):
    - `.atom a`: `2 + actionBits` (tag `00`)
    - `.seq p q`: `2 + dl p + dl q` (tag `01`)
    - `.param slot`: `2 + eliasGammaBits slot` (tag `10`)
    - `.call idx args`: `2 + eliasGammaBits idx + eliasGammaBits args.length + args.length * actionBits` (tag `11`). -/
def paramSkillBits (actionBits : Nat) : ParamSkillExpr → Nat
  | .atom _ => 2 + actionBits
  | .seq p q => 2 + paramSkillBits actionBits p + paramSkillBits actionBits q
  | .param slot => 2 + eliasGammaBits slot
  | .call idx argActions =>
    2 + eliasGammaBits idx + eliasGammaBits argActions.length + argActions.length * actionBits

/-- Exact prefix-free bit length of a parameterized skill library: 1-bit `true` continuation
    before each entry plus a 1-bit `false` stop bit (`lib.length + 1 + sum`). -/
def paramLibBits (actionBits : Nat) (lib : List ParamSkillExpr) : Nat :=
  lib.length + 1 + (lib.map (paramSkillBits actionBits)).sum

/-- Executable prefix-free bitstream encoder for `ParamSkillExpr`. -/
def encodeParamSkill (actionBits : Nat) : ParamSkillExpr → List Bool
  | .atom a =>
    false :: false :: encodeNatFixed actionBits a
  | .seq p q =>
    false :: true :: (encodeParamSkill actionBits p ++ encodeParamSkill actionBits q)
  | .param slot =>
    true :: false :: encodeEliasGamma slot
  | .call idx argActions =>
    true :: true ::
      (encodeEliasGamma idx ++
        encodeEliasGamma argActions.length ++
        encodeNatFixedList actionBits argActions)

/-- Total fuel-bounded executable prefix-free bitstream decoder for `ParamSkillExpr`.
    Fails closed to `none` on exhausted fuel or any truncated bitstream. -/
def decodeParamSkill (actionBits : Nat) :
    Nat → List Bool → Option (ParamSkillExpr × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: bits =>
    match decodeNatFixed actionBits bits with
    | none => none
    | some (a, rest) => some (.atom a, rest)
  | fuel + 1, false :: true :: bits =>
    match decodeParamSkill actionBits fuel bits with
    | none => none
    | some (p, bits1) =>
      match decodeParamSkill actionBits fuel bits1 with
      | none => none
      | some (q, rest) => some (.seq p q, rest)
  | _ + 1, true :: false :: bits =>
    match decodeEliasGamma bits with
    | none => none
    | some (slot, rest) => some (.param slot, rest)
  | _ + 1, true :: true :: bits =>
    match decodeEliasGamma bits with
    | none => none
    | some (idx, bits1) =>
      match decodeEliasGamma bits1 with
      | none => none
      | some (argCount, bits2) =>
        match decodeNatFixedList actionBits argCount bits2 with
        | none => none
        | some (argActions, rest) => some (.call idx argActions, rest)
  | _ + 1, _ => none

/-- Executable self-delimiting bitstream encoder for a skill library (`true` continuation
    before each entry, `false` terminator after the last entry). -/
def encodeParamLibrary (actionBits : Nat) : List ParamSkillExpr → List Bool
  | [] => [false]
  | e :: restLib =>
    true :: (encodeParamSkill actionBits e ++ encodeParamLibrary actionBits restLib)

/-- Total fuel-bounded executable self-delimiting bitstream decoder for a skill library. -/
def decodeParamLibrary (actionBits exprFuel : Nat) :
    Nat → List Bool → Option (List ParamSkillExpr × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | libFuel + 1, true :: bits =>
    match decodeParamSkill actionBits exprFuel bits with
    | none => none
    | some (e, bits1) =>
      match decodeParamLibrary actionBits exprFuel libFuel bits1 with
      | none => none
      | some (es, rest) => some (e :: es, rest)

private theorem encodeParamSkill_length (actionBits : Nat) :
    ∀ (e : ParamSkillExpr),
      (encodeParamSkill actionBits e).length = paramSkillBits actionBits e
  | .atom a => by
    simp only [encodeParamSkill, paramSkillBits, List.length_cons, encodeNatFixed_length]
    omega
  | .seq p q => by
    simp only [encodeParamSkill, paramSkillBits, List.length_cons, List.length_append,
      encodeParamSkill_length actionBits p, encodeParamSkill_length actionBits q]
    omega
  | .param slot => by
    simp only [encodeParamSkill, paramSkillBits, List.length_cons, encodeEliasGamma_length]
    omega
  | .call idx argActions => by
    simp only [encodeParamSkill, paramSkillBits, List.length_cons, List.length_append,
      encodeEliasGamma_length, encodeNatFixedList_length]
    omega

private theorem decodeParamSkill_roundtrip (actionBits : Nat) :
    ∀ (e : ParamSkillExpr) (fuel : Nat) (rest : List Bool),
      WellFormedParamExpr actionBits e →
      paramExprSize e ≤ fuel →
      decodeParamSkill actionBits fuel (encodeParamSkill actionBits e ++ rest) = some (e, rest)
  | .atom a, 0, _, _, hFuel => by
    simp only [paramExprSize] at hFuel
    omega
  | .atom a, _ + 1, rest, hWf, _ => by
    simp only [encodeParamSkill, List.cons_append, decodeParamSkill]
    rw [decodeNatFixed_roundtrip actionBits a rest hWf]
  | .seq p q, 0, _, _, hFuel => by
    simp only [paramExprSize] at hFuel
    omega
  | .seq p q, fuel + 1, rest, hWf, hFuel => by
    have hPSize : paramExprSize p ≤ fuel := by
      simp only [paramExprSize] at hFuel
      omega
    have hQSize : paramExprSize q ≤ fuel := by
      simp only [paramExprSize] at hFuel
      omega
    simp only [encodeParamSkill, List.cons_append, List.append_assoc, decodeParamSkill]
    rw [decodeParamSkill_roundtrip actionBits p fuel
      (encodeParamSkill actionBits q ++ rest) hWf.1 hPSize]
    dsimp only
    rw [decodeParamSkill_roundtrip actionBits q fuel rest hWf.2 hQSize]
  | .param slot, 0, _, _, hFuel => by
    simp only [paramExprSize] at hFuel
    omega
  | .param slot, _ + 1, rest, _, _ => by
    simp only [encodeParamSkill, List.cons_append, decodeParamSkill]
    rw [decodeEliasGamma_roundtrip slot rest]
  | .call idx argActions, 0, _, _, hFuel => by
    simp only [paramExprSize] at hFuel
    omega
  | .call idx argActions, _ + 1, rest, hWf, _ => by
    simp only [encodeParamSkill, List.cons_append, List.append_assoc, decodeParamSkill]
    rw [decodeEliasGamma_roundtrip idx
      (encodeEliasGamma argActions.length ++
        (encodeNatFixedList actionBits argActions ++ rest))]
    dsimp only
    rw [decodeEliasGamma_roundtrip argActions.length
      (encodeNatFixedList actionBits argActions ++ rest)]
    dsimp only
    rw [decodeNatFixedList_roundtrip actionBits argActions rest hWf]

private theorem encodeParamLibrary_length (actionBits : Nat) :
    ∀ (lib : List ParamSkillExpr),
      (encodeParamLibrary actionBits lib).length = paramLibBits actionBits lib
  | [] => rfl
  | e :: restLib => by
    simp only [encodeParamLibrary, paramLibBits, List.length_cons, List.length_append,
      List.map_cons, List.sum_cons, encodeParamSkill_length]
    have ih := encodeParamLibrary_length actionBits restLib
    unfold paramLibBits at ih
    omega

private theorem decodeParamLibrary_roundtrip (actionBits exprFuel : Nat) :
    ∀ (lib : List ParamSkillExpr) (libFuel : Nat) (rest : List Bool),
      (∀ e, e ∈ lib → WellFormedParamExpr actionBits e ∧ paramExprSize e ≤ exprFuel) →
      lib.length + 1 ≤ libFuel →
      decodeParamLibrary actionBits exprFuel libFuel
        (encodeParamLibrary actionBits lib ++ rest) = some (lib, rest)
  | [], 0, _, _, hFuel => by
    simp only [List.length_nil] at hFuel
    omega
  | [], _ + 1, rest, _, _ => rfl
  | e :: restLib, 0, _, _, hFuel => by
    simp only [List.length_cons] at hFuel
    omega
  | e :: restLib, libFuel + 1, rest, hWf, hFuel => by
    have hE := hWf e List.mem_cons_self
    have hRest : ∀ x, x ∈ restLib → WellFormedParamExpr actionBits x ∧ paramExprSize x ≤ exprFuel :=
      fun x hx => hWf x (List.mem_cons_of_mem e hx)
    have hRestFuel : restLib.length + 1 ≤ libFuel := by
      simp only [List.length_cons] at hFuel
      omega
    simp only [encodeParamLibrary, List.cons_append, List.append_assoc, decodeParamLibrary]
    rw [decodeParamSkill_roundtrip actionBits e exprFuel
      (encodeParamLibrary actionBits restLib ++ rest) hE.1 hE.2]
    dsimp only
    rw [decodeParamLibrary_roundtrip actionBits exprFuel restLib libFuel rest hRest hRestFuel]

/-!
## 3. True Call-Site Argument Passing & Nested Hierarchical Execution Soundness
-/

/-- Structurally recursive expression executor parameterized by call handler `recCall`. -/
def execParamSkillAux {S : Type} (G : DetGraph S Nat) (args : List Nat)
    (recCall : Nat → List Nat → S → Option (S × List Nat)) :
    ParamSkillExpr → S → Option (S × List Nat)
  | .atom a, s =>
    match G.next s a with
    | none => none
    | some s' => some (s', [a])
  | .seq p q, s =>
    match execParamSkillAux G args recCall p s with
    | none => none
    | some (s1, tr1) =>
      match execParamSkillAux G args recCall q s1 with
      | none => none
      | some (s2, tr2) => some (s2, tr1 ++ tr2)
  | .param slot, s =>
    match args[slot]? with
    | none => none
    | some a =>
      match G.next s a with
      | none => none
      | some s' => some (s', [a])
  | .call idx callArgs, s => recCall idx callArgs s

/-- Total depth-bounded executor for `ParamSkillExpr` over deterministic graph `G : DetGraph S Nat`.
    Every `.call idx callArgs` evaluates `lib[idx]?` with **fresh bound arguments `callArgs`**
    (never leaking stale ambient `args`) and decremented call depth. Out-of-bounds `.param`,
    out-of-bounds `.call`, illegal transitions, and exhausted call depth (`depth = 0`) all fail
    closed to `none`. -/
def execParamSkill {S : Type} (G : DetGraph S Nat) (lib : List ParamSkillExpr)
    (args : List Nat) : Nat → ParamSkillExpr → S → Option (S × List Nat)
  | 0, expr, s =>
    execParamSkillAux G args (fun _ _ _ => none) expr s
  | depth + 1, expr, s =>
    execParamSkillAux G args
      (fun idx callArgs s' =>
        match lib[idx]? with
        | none => none
        | some body => execParamSkill G lib callArgs depth body s')
      expr s

private theorem execActions_append_pfc {S : Type} (G : DetGraph S Nat) :
    ∀ (l1 l2 : List Nat) (s : S),
      execActions G s (l1 ++ l2) =
      match execActions G s l1 with
      | none => none
      | some s' => execActions G s' l2
  | [], _, _ => rfl
  | a :: rest, l2, s => by
    simp only [List.cons_append, execActions]
    cases G.next s a with
    | none => rfl
    | some s' => exact execActions_append_pfc G rest l2 s'

private theorem execParamSkillAux_sound {S : Type} (G : DetGraph S Nat) (args : List Nat)
    (recCall : Nat → List Nat → S → Option (S × List Nat))
    (hRec : ∀ idx callArgs s0 sFinal trace,
      recCall idx callArgs s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal) :
    ∀ (expr : ParamSkillExpr) (s0 sFinal : S) (trace : List Nat),
      execParamSkillAux G args recCall expr s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | .atom a, s0, sFinal, trace, hExec => by
    simp only [execParamSkillAux] at hExec
    cases hNext : G.next s0 a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some s1 =>
      rw [hNext] at hExec
      injection hExec with hPair
      have hS : s1 = sFinal := congrArg Prod.fst hPair
      have hT : [a] = trace := congrArg Prod.snd hPair
      subst hS
      subst hT
      simp only [execActions, hNext]
  | .seq p q, s0, sFinal, trace, hExec => by
    simp only [execParamSkillAux] at hExec
    cases hP : execParamSkillAux G args recCall p s0 with
    | none =>
      rw [hP] at hExec
      cases hExec
    | some res1 =>
      rcases res1 with ⟨s1, tr1⟩
      rw [hP] at hExec
      dsimp only at hExec
      cases hQ : execParamSkillAux G args recCall q s1 with
      | none =>
        rw [hQ] at hExec
        cases hExec
      | some res2 =>
        rcases res2 with ⟨s2, tr2⟩
        rw [hQ] at hExec
        dsimp only at hExec
        injection hExec with hPair
        have hS : s2 = sFinal := congrArg Prod.fst hPair
        have hT : tr1 ++ tr2 = trace := congrArg Prod.snd hPair
        subst hS
        subst hT
        have hExec1 := execParamSkillAux_sound G args recCall hRec p s0 s1 tr1 hP
        have hExec2 := execParamSkillAux_sound G args recCall hRec q s1 s2 tr2 hQ
        rw [execActions_append_pfc, hExec1]
        exact hExec2
  | .param slot, s0, sFinal, trace, hExec => by
    simp only [execParamSkillAux] at hExec
    cases hArg : args[slot]? with
    | none =>
      rw [hArg] at hExec
      cases hExec
    | some a =>
      rw [hArg] at hExec
      dsimp only at hExec
      cases hNext : G.next s0 a with
      | none =>
        rw [hNext] at hExec
        cases hExec
      | some s1 =>
        rw [hNext] at hExec
        dsimp only at hExec
        injection hExec with hPair
        have hS : s1 = sFinal := congrArg Prod.fst hPair
        have hT : [a] = trace := congrArg Prod.snd hPair
        subst hS
        subst hT
        simp only [execActions, hNext]
  | .call idx callArgs, s0, sFinal, trace, hExec =>
    hRec idx callArgs s0 sFinal trace hExec

private theorem execParamSkill_sound {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) :
    ∀ (depth : Nat) (args : List Nat) (expr : ParamSkillExpr) (s0 sFinal : S) (trace : List Nat),
      execParamSkill G lib args depth expr s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | 0, args, expr, s0, sFinal, trace, hExec =>
    execParamSkillAux_sound G args (fun _ _ _ => none)
      (fun _ _ _ _ _ hNone => by cases hNone) expr s0 sFinal trace hExec
  | depth + 1, args, expr, s0, sFinal, trace, hExec =>
    execParamSkillAux_sound G args
      (fun idx callArgs s' =>
        match lib[idx]? with
        | none => none
        | some body => execParamSkill G lib callArgs depth body s')
      (fun idx callArgs s' sF tr hCall => by
        cases hLib : lib[idx]? with
        | none =>
          rw [hLib] at hCall
          cases hCall
        | some body =>
          rw [hLib] at hCall
          exact execParamSkill_sound G lib depth callArgs body s' sF tr hCall)
      expr s0 sFinal trace hExec

private theorem execParamSkill_validPlan {S : Type} (P : DetProblem S Nat)
    (lib : List ParamSkillExpr) (args : List Nat) (depth : Nat)
    (expr : ParamSkillExpr) (sFinal : S) (trace : List Nat)
    (hExec : execParamSkill P.graph lib args depth expr P.current = some (sFinal, trace))
    (hDes : P.desired sFinal = true) :
    isValidPlan P trace = true := by
  have hActs := execParamSkill_sound P.graph lib depth args expr P.current sFinal trace hExec
  unfold isValidPlan
  rw [hActs]
  exact hDes

/-!
### Concrete 2-Level Nested Hierarchical Dual-Call Composition Witness
-/

/-- Shared setup action `0` for the 2-level dual-stage task. -/
def dualSetupAct : Nat := 0

/-- First stage target action `1` passed at the first call site. -/
def dualArgA : Nat := 1

/-- Second stage target action `2` passed at the second call site (distinct from `dualArgA`). -/
def dualArgB : Nat := 2

/-- Shared teardown action `3` for the 2-level dual-stage task. -/
def dualTeardownAct : Nat := 3

/-- 6-step dual-stage task graph on `Fin 7`:
    `0 -0-> 1 -1-> 2 -3-> 3 -0-> 4 -2-> 5 -3-> 6`. -/
def dualStageGraph : DetGraph (Fin 7) Nat where
  next s a :=
    match s.val with
    | 0 => if a = dualSetupAct then some ⟨1, by decide⟩ else none
    | 1 => if a = dualArgA then some ⟨2, by decide⟩ else none
    | 2 => if a = dualTeardownAct then some ⟨3, by decide⟩ else none
    | 3 => if a = dualSetupAct then some ⟨4, by decide⟩ else none
    | 4 => if a = dualArgB then some ⟨5, by decide⟩ else none
    | 5 => if a = dualTeardownAct then some ⟨6, by decide⟩ else none
    | _ => none
  cost _ _ := 1

/-- 6-step dual-stage task problem starting at `0` with goal `6`. -/
def dualStageWorld : DetProblem (Fin 7) Nat where
  graph := dualStageGraph
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 6)

/-- Inner parameterized skill `0`: `[setup, param 0, teardown]`. -/
def dualStageInnerSkill : ParamSkillExpr :=
  .seq (.atom dualSetupAct) (.seq (.param 0) (.atom dualTeardownAct))

/-- Outer hierarchical skill `1`: invokes skill `0` twice with two distinct call-site arguments
    `[dualArgA]` and `[dualArgB]`. -/
def dualStageOuterSkill : ParamSkillExpr :=
  .seq (.call 0 [dualArgA]) (.call 0 [dualArgB])

/-- 2-level nested skill library `[inner, outer]`. -/
def dualStageLibrary : List ParamSkillExpr :=
  [dualStageInnerSkill, dualStageOuterSkill]

/-- Expected 6-step trace produced by invoking `dualStageOuterSkill`. -/
def dualStageExpectedTrace : List Nat :=
  [dualSetupAct, dualArgA, dualTeardownAct, dualSetupAct, dualArgB, dualTeardownAct]

private theorem dualStage_nested_exec (ambientArgs : List Nat) :
    execParamSkill dualStageGraph dualStageLibrary ambientArgs 2 (.call 1 []) ⟨0, by decide⟩ =
      some (⟨6, by decide⟩, dualStageExpectedTrace) := by
  rfl

private theorem dualStage_cost_six :
    detExecCost dualStageGraph ⟨0, by decide⟩ dualStageExpectedTrace = 6 := by
  rfl

/-!
## 4. Constructive Plotkin Structural Anti-Unification & Automatic Bitstream MDL Compression
-/

/-- Pure action-trace instantiation of a parameterized template (`.atom`, `.seq`, `.param`)
    against concrete argument vector `args`. Out-of-bounds `.param` or `.call` fails closed. -/
def evalParamTemplate (args : List Nat) : ParamSkillExpr → Option (List Nat)
  | .atom a => some [a]
  | .seq p q =>
    match evalParamTemplate args p, evalParamTemplate args q with
    | some lp, some lq => some (lp ++ lq)
    | _, _ => none
  | .param slot =>
    match args[slot]? with
    | none => none
    | some a => some [a]
  | .call _ _ => none

/-- Look up an already-allocated mismatch pair `(a, b)` in the substitution table `env` so
    co-varying mismatch positions reuse the exact same parameter slot. -/
def findPairSlot (pair : Nat × Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | q :: rest =>
    if pair = q then
      some 0
    else
      match findPairSlot pair rest with
      | none => none
      | some i => some (i + 1)

/-- Generalize one aligned action pair `(a, b)` against substitution environment `env`,
    returning either `.atom a` when `a = b`, an existing `.param slot` when `(a, b)` was
    already seen, or a fresh `.param env.length` appending `(a, b)` to `env`. -/
def antiUnifyStep (env : List (Nat × Nat)) (a b : Nat) :
    ParamSkillExpr × List (Nat × Nat) :=
  if a = b then
    (.atom a, env)
  else
    match findPairSlot (a, b) env with
    | some slot => (.param slot, env)
    | none => (.param env.length, env ++ [(a, b)])

/-- Recursive Plotkin structural anti-unifier over two non-empty equal-length action traces,
    threading the monotone substitution table `env`. Returns `none` on empty or unequal-length
    traces. -/
def antiUnifyAux (env : List (Nat × Nat)) :
    List Nat → List Nat → Option (ParamSkillExpr × List (Nat × Nat))
  | [a], [b] =>
    some (antiUnifyStep env a b)
  | a :: a' :: as, b :: b' :: bs =>
    let (hdExpr, env1) := antiUnifyStep env a b
    match antiUnifyAux env1 (a' :: as) (b' :: bs) with
    | none => none
    | some (tlExpr, env2) => some (.seq hdExpr tlExpr, env2)
  | _, _ => none

/-- Constructive Plotkin structural anti-unifier for a pair of action traces `(t1, t2)`:
    returns `some (tmpl, args1, args2)` where `tmpl` generalizes `t1` and `t2` with shared
    `.param` slots for co-varying mismatches and `args1`, `args2` are the exact extracted
    argument vectors. Fails closed to `none` on empty or unequal-length lists. -/
def antiUnifyPair (t1 t2 : List Nat) : Option (ParamSkillExpr × List Nat × List Nat) :=
  match antiUnifyAux [] t1 t2 with
  | none => none
  | some (tmpl, env) => some (tmpl, env.map Prod.fst, env.map Prod.snd)

private theorem list_getElem?_append_left_pfc {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (v : α),
      xs[i]? = some v → (xs ++ ys)[i]? = some v
  | [], _, i, _, h => by cases i <;> cases h
  | x :: xs, ys, 0, v, h => by
    simp only [List.cons_append, List.getElem?_cons_zero] at h ⊢
    exact h
  | _ :: xs, ys, i + 1, v, h => by
    simp only [List.cons_append, List.getElem?_cons_succ] at h ⊢
    exact list_getElem?_append_left_pfc xs ys i v h

private theorem list_getElem?_append_at_length_pfc {α : Type} :
    ∀ (xs ys : List α) (v : α),
      (xs ++ v :: ys)[xs.length]? = some v
  | [], _, _ => rfl
  | _ :: xs, ys, v => by
    simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
    exact list_getElem?_append_at_length_pfc xs ys v

private theorem list_getElem?_map_pfc {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (v : α),
      xs[i]? = some v → (xs.map f)[i]? = some (f v)
  | [], i, _, h => by cases i <;> cases h
  | x :: xs, 0, v, h => by
    simp only [List.map_cons, List.getElem?_cons_zero] at h ⊢
    injection h with hEq
    rw [hEq]
  | _ :: xs, i + 1, v, h => by
    simp only [List.map_cons, List.getElem?_cons_succ] at h ⊢
    exact list_getElem?_map_pfc f xs i v h

private theorem findPairSlot_sound (pair : Nat × Nat) :
    ∀ (env : List (Nat × Nat)) (slot : Nat),
      findPairSlot pair env = some slot →
      env[slot]? = some pair
  | [], _, h => by cases h
  | q :: rest, slot, h => by
    unfold findPairSlot at h
    by_cases hEq : pair = q
    · simp only [hEq, ↓reduceIte] at h
      injection h with hZero
      subst hZero
      simp only [List.getElem?_cons_zero, hEq]
    · simp only [hEq, ↓reduceIte] at h
      cases hRec : findPairSlot pair rest with
      | none =>
        rw [hRec] at h
        cases h
      | some i =>
        rw [hRec] at h
        injection h with hSucc
        subst hSucc
        simp only [List.getElem?_cons_succ]
        exact findPairSlot_sound pair rest i hRec

private theorem antiUnifyStep_sound (env : List (Nat × Nat)) (a b : Nat) :
    (∃ suf, (antiUnifyStep env a b).2 = env ++ suf) ∧
    (∀ suf2,
      evalParamTemplate (((antiUnifyStep env a b).2 ++ suf2).map Prod.fst)
        (antiUnifyStep env a b).1 = some [a] ∧
      evalParamTemplate (((antiUnifyStep env a b).2 ++ suf2).map Prod.snd)
        (antiUnifyStep env a b).1 = some [b]) := by
  unfold antiUnifyStep
  by_cases hEq : a = b
  · simp only [hEq, ↓reduceIte]
    refine ⟨⟨[], by simp⟩, ?_⟩
    intro suf2
    exact ⟨rfl, rfl⟩
  · simp only [hEq, ↓reduceIte]
    cases hFind : findPairSlot (a, b) env with
    | some slot =>
      refine ⟨⟨[], by simp⟩, ?_⟩
      intro suf2
      have hGet : env[slot]? = some (a, b) := findPairSlot_sound (a, b) env slot hFind
      have hExt : (env ++ suf2)[slot]? = some (a, b) :=
        list_getElem?_append_left_pfc env suf2 slot (a, b) hGet
      have hFst : ((env ++ suf2).map Prod.fst)[slot]? = some a :=
        list_getElem?_map_pfc Prod.fst (env ++ suf2) slot (a, b) hExt
      have hSnd : ((env ++ suf2).map Prod.snd)[slot]? = some b :=
        list_getElem?_map_pfc Prod.snd (env ++ suf2) slot (a, b) hExt
      simp only [evalParamTemplate, hFst, hSnd, and_self]
    | none =>
      refine ⟨⟨[(a, b)], rfl⟩, ?_⟩
      intro suf2
      have hAssoc : env ++ [(a, b)] ++ suf2 = env ++ (a, b) :: suf2 := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hAt : (env ++ [(a, b)] ++ suf2)[env.length]? = some (a, b) := by
        rw [hAssoc]
        exact list_getElem?_append_at_length_pfc env suf2 (a, b)
      have hFst : ((env ++ [(a, b)] ++ suf2).map Prod.fst)[env.length]? = some a :=
        list_getElem?_map_pfc Prod.fst (env ++ [(a, b)] ++ suf2) env.length (a, b) hAt
      have hSnd : ((env ++ [(a, b)] ++ suf2).map Prod.snd)[env.length]? = some b :=
        list_getElem?_map_pfc Prod.snd (env ++ [(a, b)] ++ suf2) env.length (a, b) hAt
      simp only [evalParamTemplate, hFst, hSnd, and_self]

private theorem antiUnifyAux_sound :
    ∀ (t1 t2 : List Nat) (env env' : List (Nat × Nat)) (tmpl : ParamSkillExpr),
      antiUnifyAux env t1 t2 = some (tmpl, env') →
      (∃ suf, env' = env ++ suf) ∧
      (∀ suf2,
        evalParamTemplate ((env' ++ suf2).map Prod.fst) tmpl = some t1 ∧
        evalParamTemplate ((env' ++ suf2).map Prod.snd) tmpl = some t2)
  | [], [], _, _, _, h => by cases h
  | [], _ :: _, _, _, _, h => by cases h
  | [_], [], _, _, _, h => by cases h
  | _ :: _ :: _, [], _, _, _, h => by cases h
  | [a], [b], env, env', tmpl, h => by
    simp only [antiUnifyAux] at h
    injection h with hPair
    have hTmpl : (antiUnifyStep env a b).1 = tmpl := congrArg Prod.fst hPair
    have hEnv' : (antiUnifyStep env a b).2 = env' := congrArg Prod.snd hPair
    subst hTmpl
    subst hEnv'
    exact antiUnifyStep_sound env a b
  | [_], _ :: _ :: _, _, _, _, h => by cases h
  | _ :: _ :: _, [_], _, _, _, h => by cases h
  | a :: a' :: as, b :: b' :: bs, env, env', tmpl, h => by
    simp only [antiUnifyAux] at h
    cases hRec : antiUnifyAux (antiUnifyStep env a b).2 (a' :: as) (b' :: bs) with
    | none =>
      rw [hRec] at h
      cases h
    | some res =>
      rcases res with ⟨tlExpr, env2⟩
      rw [hRec] at h
      injection h with hPair
      have hTmpl : ParamSkillExpr.seq (antiUnifyStep env a b).1 tlExpr = tmpl :=
        congrArg Prod.fst hPair
      have hEnv' : env2 = env' := congrArg Prod.snd hPair
      subst hTmpl
      subst hEnv'
      have hStep := antiUnifyStep_sound env a b
      have hTail := antiUnifyAux_sound (a' :: as) (b' :: bs) (antiUnifyStep env a b).2 env2 tlExpr hRec
      rcases hStep.1 with ⟨suf1, hEnv1⟩
      rcases hTail.1 with ⟨suf2, hEnv2⟩
      refine ⟨⟨suf1 ++ suf2, by rw [hEnv2, hEnv1, List.append_assoc]⟩, ?_⟩
      intro suf3
      have hHd := hStep.2 (suf2 ++ suf3)
      have hTl := hTail.2 suf3
      have hRewrite : (antiUnifyStep env a b).2 ++ (suf2 ++ suf3) = env2 ++ suf3 := by
        rw [hEnv2, List.append_assoc]
      rw [hRewrite] at hHd
      simp only [evalParamTemplate, hHd.1, hHd.2, hTl.1, hTl.2, List.cons_append, List.nil_append,
        and_self]

private theorem antiUnifyPair_sound (t1 t2 : List Nat) (tmpl : ParamSkillExpr)
    (args1 args2 : List Nat)
    (hAu : antiUnifyPair t1 t2 = some (tmpl, args1, args2)) :
    evalParamTemplate args1 tmpl = some t1 ∧ evalParamTemplate args2 tmpl = some t2 := by
  unfold antiUnifyPair at hAu
  cases hAux : antiUnifyAux [] t1 t2 with
  | none =>
    rw [hAux] at hAu
    cases hAu
  | some res =>
    rcases res with ⟨e, env⟩
    rw [hAux] at hAu
    injection hAu with hTuple
    have hE : e = tmpl := congrArg Prod.fst hTuple
    have hRest : (env.map Prod.fst, env.map Prod.snd) = (args1, args2) := congrArg Prod.snd hTuple
    have hA1 : env.map Prod.fst = args1 := congrArg Prod.fst hRest
    have hA2 : env.map Prod.snd = args2 := congrArg Prod.snd hRest
    subst hE
    subst hA1
    subst hA2
    have hSnd := (antiUnifyAux_sound t1 t2 [] env e hAux).2 []
    simp only [List.append_nil] at hSnd
    exact hSnd

private theorem antiUnifyAux_none_of_ne_length :
    ∀ (t1 t2 : List Nat) (env : List (Nat × Nat)),
      t1.length ≠ t2.length →
      antiUnifyAux env t1 t2 = none
  | [], [], _, hNe => by simp at hNe
  | [], _ :: _, _, _ => rfl
  | [_], [], _, _ => rfl
  | _ :: _ :: _, [], _, _ => rfl
  | [_], [_], _, hNe => by simp at hNe
  | [_], _ :: _ :: _, _, _ => rfl
  | _ :: _ :: _, [_], _, _ => rfl
  | a :: a' :: as, b :: b' :: bs, env, hNe => by
    simp only [antiUnifyAux]
    have hSubNe : (a' :: as).length ≠ (b' :: bs).length := by
      simp only [List.length_cons] at hNe ⊢
      omega
    rw [antiUnifyAux_none_of_ne_length (a' :: as) (b' :: bs) (antiUnifyStep env a b).2 hSubNe]

private theorem antiUnifyPair_none_of_ne_length (t1 t2 : List Nat) (hNe : t1.length ≠ t2.length) :
    antiUnifyPair t1 t2 = none := by
  unfold antiUnifyPair
  rw [antiUnifyAux_none_of_ne_length t1 t2 [] hNe]

/-- Bridge from pure template evaluation `evalParamTemplate` to live graph execution
    `execParamSkill`: any template expanding to a legal action trace executes identically
    under any library and call depth. -/
private theorem execParamSkillAux_of_evalParamTemplate {S : Type} (G : DetGraph S Nat)
    (args : List Nat) (recCall : Nat → List Nat → S → Option (S × List Nat)) :
    ∀ (tmpl : ParamSkillExpr) (s0 sFinal : S) (trace : List Nat),
      evalParamTemplate args tmpl = some trace →
      execActions G s0 trace = some sFinal →
      execParamSkillAux G args recCall tmpl s0 = some (sFinal, trace)
  | .atom a, s0, sFinal, trace, hEval, hActs => by
    simp only [evalParamTemplate] at hEval
    injection hEval with hTr
    subst hTr
    simp only [execActions] at hActs
    cases hNext : G.next s0 a with
    | none =>
      rw [hNext] at hActs
      cases hActs
    | some s1 =>
      rw [hNext] at hActs
      injection hActs with hS
      subst hS
      simp only [execParamSkillAux, hNext]
  | .seq p q, s0, sFinal, trace, hEval, hActs => by
    simp only [evalParamTemplate] at hEval
    cases hP : evalParamTemplate args p with
    | none =>
      rw [hP] at hEval
      cases hEval
    | some lp =>
      rw [hP] at hEval
      cases hQ : evalParamTemplate args q with
      | none =>
        rw [hQ] at hEval
        cases hEval
      | some lq =>
        rw [hQ] at hEval
        injection hEval with hTr
        subst hTr
        rw [execActions_append_pfc] at hActs
        cases hActsP : execActions G s0 lp with
        | none =>
          rw [hActsP] at hActs
          cases hActs
        | some s1 =>
          rw [hActsP] at hActs
          have hExecP := execParamSkillAux_of_evalParamTemplate G args recCall p s0 s1 lp hP hActsP
          have hExecQ := execParamSkillAux_of_evalParamTemplate G args recCall q s1 sFinal lq hQ hActs
          simp only [execParamSkillAux, hExecP, hExecQ]
  | .param slot, s0, sFinal, trace, hEval, hActs => by
    simp only [evalParamTemplate] at hEval
    cases hArg : args[slot]? with
    | none =>
      rw [hArg] at hEval
      cases hEval
    | some a =>
      rw [hArg] at hEval
      injection hEval with hTr
      subst hTr
      simp only [execActions] at hActs
      cases hNext : G.next s0 a with
      | none =>
        rw [hNext] at hActs
        cases hActs
      | some s1 =>
        rw [hNext] at hActs
        injection hActs with hS
        subst hS
        simp only [execParamSkillAux, hArg, hNext]
  | .call _ _, _, _, _, hEval, _ => by
    cases hEval

/-!
### Automatic Anti-Unification Synthesis & Verified Bitstream MDL Compression on `targetTaskWorld`
-/

/-- Exact `Nat`-action embedding of `targetTaskGraph m target` from
    `Link.BranchingParameterizedSkills`. Out-of-alphabet codes `a ≥ m + 2` fail closed to `none`. -/
def targetTaskGraphNat (m : Nat) (target : Fin m) : DetGraph (Fin 6) Nat where
  next s a :=
    if h : a < m + 2 then
      (targetTaskGraph m target).next s ⟨a, h⟩
    else
      none
  cost _ _ := 1

/-- Exact `Nat`-action embedding of `targetTaskWorld m target`. -/
def targetTaskWorldNat (m : Nat) (target : Fin m) : DetProblem (Fin 6) Nat where
  graph := targetTaskGraphNat m target
  current := (targetTaskWorld m target).current
  desired := (targetTaskWorld m target).desired

/-- `Nat`-coded 5-step trace `(targetPlan m target).map Fin.val` = `[m, m, target.val, m + 1, m + 1]`. -/
def targetPlanNat (m : Nat) (target : Fin m) : List Nat :=
  (targetPlan m target).map Fin.val

/-- Right-nested 5-step template shape automatically discovered by `antiUnifyPair` on any two
    distinct `targetPlanNat` traces. -/
def autoTargetTemplate (m : Nat) : ParamSkillExpr :=
  .seq (.atom m)
    (.seq (.atom m)
      (.seq (.param 0)
        (.seq (.atom (m + 1)) (.atom (m + 1)))))

private theorem antiUnifyPair_targetPlanNat (m : Nat) (t0 t1 : Fin m) (hNe : t0 ≠ t1) :
    antiUnifyPair (targetPlanNat m t0) (targetPlanNat m t1) =
      some (autoTargetTemplate m, [t0.val], [t1.val]) := by
  have hValNe : t0.val ≠ t1.val := fun h => hNe (Fin.ext h)
  unfold antiUnifyPair targetPlanNat targetPlan setupAction teardownAction targetAction
  simp only [List.map_cons, List.map_nil, antiUnifyAux, antiUnifyStep, findPairSlot,
    ↓reduceIte, hValNe, List.nil_append, List.length_nil, autoTargetTemplate]

private theorem evalParamTemplate_autoTargetTemplate (m : Nat) (target : Fin m) :
    evalParamTemplate [target.val] (autoTargetTemplate m) = some (targetPlanNat m target) := by
  rfl

private theorem execActions_targetTaskGraphNat (m : Nat) (target : Fin m) :
    execActions (targetTaskGraphNat m target) ⟨0, by decide⟩ (targetPlanNat m target) =
      some ⟨5, by decide⟩ := by
  have hM : m < m + 2 := by omega
  have hM1 : m + 1 < m + 2 := by omega
  have hT : target.val < m + 2 := by omega
  simp only [targetPlanNat, targetPlan, setupAction, teardownAction, targetAction,
    List.map_cons, List.map_nil, execActions, targetTaskGraphNat, targetTaskGraph,
    hM, hM1, hT, ↓reduceDIte, ↓reduceIte]

private theorem detExecCost_targetTaskGraphNat (m : Nat) (target : Fin m) :
    detExecCost (targetTaskGraphNat m target) ⟨0, by decide⟩ (targetPlanNat m target) = 5 := by
  have hM : m < m + 2 := by omega
  have hM1 : m + 1 < m + 2 := by omega
  have hT : target.val < m + 2 := by omega
  simp only [targetPlanNat, targetPlan, setupAction, teardownAction, targetAction,
    List.map_cons, List.map_nil, detExecCost, targetTaskGraphNat, targetTaskGraph,
    hM, hM1, hT, ↓reduceDIte, ↓reduceIte]

private theorem targetPlanNat_distinct_fails (m : Nat) (t1 t2 : Fin m) (hNe : t1 ≠ t2) :
    execActions (targetTaskGraphNat m t2) ⟨0, by decide⟩ (targetPlanNat m t1) = none := by
  have hM : m < m + 2 := by omega
  have hT1 : t1.val < m + 2 := by omega
  have hT2 : t2.val < m + 2 := by omega
  have hActNe : (⟨t1.val, hT1⟩ : Fin (m + 2)) ≠ ⟨t2.val, hT2⟩ := by
    intro hEq
    apply hNe
    apply Fin.ext
    exact congrArg (Fin.val (n := m + 2)) hEq
  simp only [targetPlanNat, targetPlan, setupAction, teardownAction, targetAction,
    List.map_cons, List.map_nil, execActions, targetTaskGraphNat, targetTaskGraph,
    hM, hT1, ↓reduceDIte, ↓reduceIte, hActNe]

private theorem autoTargetTemplate_solves_all (m : Nat) (target : Fin m)
    (ambientArgs : List Nat) :
    execParamSkill (targetTaskGraphNat m target) [autoTargetTemplate m] ambientArgs 1
      (.call 0 [target.val]) ⟨0, by decide⟩ =
      some (⟨5, by decide⟩, targetPlanNat m target) := by
  simp only [execParamSkill, execParamSkillAux, List.getElem?_cons_zero]
  exact execParamSkillAux_of_evalParamTemplate (targetTaskGraphNat m target) [target.val]
    (fun _ _ _ => none) (autoTargetTemplate m) ⟨0, by decide⟩ ⟨5, by decide⟩
    (targetPlanNat m target) (evalParamTemplate_autoTargetTemplate m target)
    (execActions_targetTaskGraphNat m target)

private theorem lt_two_pow_natBitWidth (n k : Nat) (hn : 2 ≤ n) (hk : k < n) :
    k < 2 ^ natBitWidth n := by
  unfold natBitWidth
  have hNot : ¬ n ≤ 1 := by omega
  simp only [hNot, ↓reduceIte]
  have hNe : n - 1 ≠ 0 := by omega
  have hLt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
    (Nat.log2_lt hNe).1 (Nat.lt_succ_self (Nat.log2 (n - 1)))
  omega

private theorem autoTargetTemplate_wellFormed (m actionBits : Nat)
    (hAct : natBitWidth (m + 2) ≤ actionBits) :
    WellFormedParamExpr actionBits (autoTargetTemplate m) := by
  have hPow : 2 ^ natBitWidth (m + 2) ≤ 2 ^ actionBits := Nat.pow_le_pow_right (by omega) hAct
  have hM : m < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth (m + 2) m (by omega) (by omega)) hPow
  have hM1 : m + 1 < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth (m + 2) (m + 1) (by omega) (by omega)) hPow
  exact ⟨hM, hM, trivial, hM1, hM1⟩

private theorem targetCall_wellFormed (m actionBits : Nat) (target : Fin m)
    (hAct : natBitWidth (m + 2) ≤ actionBits) :
    WellFormedParamExpr actionBits (.call 0 [target.val]) := by
  have hPow : 2 ^ natBitWidth (m + 2) ≤ 2 ^ actionBits := Nat.pow_le_pow_right (by omega) hAct
  have hT : target.val < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth (m + 2) target.val (by omega) (by omega)) hPow
  intro a ha
  simp only [List.mem_singleton] at ha
  rw [ha]
  exact hT

private theorem natBitWidth_m_plus_2_ge_three (m : Nat) (hm : 3 ≤ m) :
    3 ≤ natBitWidth (m + 2) := by
  unfold natBitWidth
  have hNot : ¬ m + 2 ≤ 1 := by omega
  simp only [hNot, ↓reduceIte]
  have hLe : 2 ^ 2 ≤ m + 2 - 1 := by omega
  have hLog : 2 ≤ Nat.log2 (m + 2 - 1) := (Nat.le_log2 (by omega)).2 hLe
  omega

private theorem autoTargetTemplate_encoded_beats_flat (m actionBits : Nat) (target : Fin m)
    (hm : 3 ≤ m) (hAct : natBitWidth (m + 2) ≤ actionBits) :
    (encodeParamLibrary actionBits [autoTargetTemplate m]).length +
        m * (encodeParamSkill actionBits (.call 0 [target.val])).length <
      m * flatBits actionBits 5 := by
  have hGe3 : 3 ≤ natBitWidth (m + 2) := natBitWidth_m_plus_2_ge_three m hm
  have hActGe2 : 2 ≤ actionBits := by omega
  rw [encodeParamLibrary_length, encodeParamSkill_length]
  have hLib : paramLibBits actionBits [autoTargetTemplate m] = 21 + 4 * actionBits := by
    have hG0 : eliasGammaBits 0 = 1 := rfl
    simp only [paramLibBits, autoTargetTemplate, paramSkillBits, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hG0]
    omega
  have hCall : paramSkillBits actionBits (.call 0 [target.val]) = 6 + actionBits := by
    have hG0 : eliasGammaBits 0 = 1 := rfl
    have hG1 : eliasGammaBits 1 = 3 := rfl
    simp only [paramSkillBits, List.length_cons, List.length_nil, hG0, hG1]
    omega
  have hFlat : flatBits actionBits 5 = 10 + 5 * actionBits := by
    unfold flatBits
    omega
  rw [hLib, hCall, hFlat]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hActGe2
  have hLhsMul : (r + 3) * (6 + (b + 2)) = r * b + 8 * r + 3 * b + 24 := by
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
## 5. Fail-Closed Negative Control Lemmas
-/

private theorem list_getElem?_none_of_ge_pfc {α : Type} :
    ∀ (xs : List α) (idx : Nat),
      xs.length ≤ idx → xs[idx]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, idx + 1, h =>
    list_getElem?_none_of_ge_pfc xs idx (by simp at h; omega)

private theorem execParamSkill_param_oob {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (args : List Nat) (depth slot : Nat) (s : S)
    (hGe : args.length ≤ slot) :
    execParamSkill G lib args depth (.param slot) s = none := by
  have hNone : args[slot]? = none := list_getElem?_none_of_ge_pfc args slot hGe
  cases depth with
  | zero =>
    unfold execParamSkill execParamSkillAux
    rw [hNone]
  | succ _ =>
    unfold execParamSkill execParamSkillAux
    rw [hNone]

private theorem execParamSkill_call_oob {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (args callArgs : List Nat) (depth idx : Nat) (s : S)
    (hGe : lib.length ≤ idx) :
    execParamSkill G lib args depth (.call idx callArgs) s = none := by
  have hNone : lib[idx]? = none := list_getElem?_none_of_ge_pfc lib idx hGe
  cases depth with
  | zero => rfl
  | succ _ =>
    unfold execParamSkill execParamSkillAux
    rw [hNone]

private theorem decodeParamSkill_nil (actionBits fuel : Nat) :
    decodeParamSkill actionBits fuel [] = none := by
  cases fuel <;> rfl

private theorem decodeParamSkill_singleton_false (actionBits fuel : Nat) :
    decodeParamSkill actionBits fuel [false] = none := by
  cases fuel <;> rfl

private theorem decodeParamLibrary_nil (actionBits exprFuel libFuel : Nat) :
    decodeParamLibrary actionBits exprFuel libFuel [] = none := by
  cases libFuel <;> rfl

/-!
## 6. Headline Theorem (`Link.prefix_free_codec_call_args_and_anti_unification`)
-/

/-- **Theorem 29 (`prefix_free_codec_call_args_and_anti_unification`)**:
    1. *Executable Bit-Level Prefix-Free Left-Inverse Round-Trips (`List Bool`)*:
       - `encodeNatFixed` / `decodeNatFixed` satisfies exact self-delimiting prefix-free
         left-inverse round-trip and exact length `width` for every `n < 2 ^ width`.
       - `encodeEliasGamma` / `decodeEliasGamma` satisfies exact self-delimiting prefix-free
         left-inverse round-trip and exact length `eliasGammaBits n` for every `n : Nat`.
       - `encodeParamSkill` / `decodeParamSkill` satisfies exact length `paramSkillBits` and
         exact self-delimiting prefix-free left-inverse round-trip for every well-formed
         `ParamSkillExpr` (including true call-site argument lists `.call idx argActions`).
       - `encodeParamLibrary` / `decodeParamLibrary` satisfies exact length `paramLibBits`
         (`lib.length + 1 + sum`) and exact self-delimiting prefix-free left-inverse round-trip
         for every well-formed skill library.
    2. *True Call-Site Argument Passing & Nested Hierarchical Execution Soundness*:
       - Universal soundness: every successful `execParamSkill` produces a legal graph trace
         (`execActions`) and `isValidPlan = true` whenever `P.desired sFinal = true`.
       - Concrete 2-level nested hierarchical witness (`dualStageWorld`, `dualStageLibrary`):
         outer skill `1` invokes inner skill `0` twice with two distinct call-site arguments
         (`dualArgA ≠ dualArgB`), binding fresh argument frames at each call site independent
         of ambient `args`, solving the 6-step dual-stage task with `isValidPlan = true` and
         exact `detExecCost = 6`.
    3. *Lean-Proved Plotkin Structural Anti-Unification & Automatic Bitstream MDL Compression*:
       - Universal soundness: whenever `antiUnifyPair t1 t2 = some (tmpl, args1, args2)`,
         `evalParamTemplate args1 tmpl = some t1` and `evalParamTemplate args2 tmpl = some t2`.
       - Concrete co-varying slot-reuse witness: `antiUnifyPair [0, 1, 2, 1] [0, 3, 4, 3]`
         reuses `.param 0` at both co-varying mismatch positions and allocates `.param 1` for
         the independent middle mismatch.
       - Automatic zero-hint synthesis on `targetTaskWorldNat` (`m ≥ 3`): running
         `antiUnifyPair` on any two distinct targets `t0 ≠ t1` synthesizes
         `tmpl = autoTargetTemplate m`, which generalizes to EVERY `target : Fin m` solving
         `targetTaskWorldNat m target` via `.call 0 [target.val]` at exact `detExecCost = 5`
         and `isValidPlan = true` (while distinct flat plans fail on each other); and for every
         injective `actionBits ≥ natBitWidth (m + 2)`, both `[tmpl]` and `.call 0 [target.val]`
         round-trip decode cleanly AND their actual encoded bitstream length strictly beats the
         `.atom`-tagged flat baseline `m * flatBits actionBits 5`.
    4. *Fail-Closed Negative Controls*:
       - Truncated Elias-gamma bitstreams (`[]`, `[false]`, `[false, true]`), truncated
         `ParamSkillExpr` bitstreams (`[]`, `[false]`), and empty library bitstreams (`[]`)
         all decode to `none`.
       - `antiUnifyPair` fails closed to `none` on empty traces (`[]`, `[]`) and any
         unequal-length traces (`t1.length ≠ t2.length`, witnessed concretely by `[0]` vs `[0, 1]`).
       - Out-of-bounds `.param slot` (`args.length ≤ slot`), out-of-bounds `.call idx callArgs`
         (`lib.length ≤ idx`), and zero call depth (`depth = 0`) on `.call` all return `none`. -/
theorem prefix_free_codec_call_args_and_anti_unification :
    ((∀ (width n : Nat) (rest : List Bool),
        n < 2 ^ width →
        decodeNatFixed width (encodeNatFixed width n ++ rest) = some (n, rest) ∧
        (encodeNatFixed width n).length = width) ∧
     (∀ (n : Nat) (rest : List Bool),
        decodeEliasGamma (encodeEliasGamma n ++ rest) = some (n, rest) ∧
        (encodeEliasGamma n).length = eliasGammaBits n) ∧
     (∀ (actionBits fuel : Nat) (e : ParamSkillExpr) (rest : List Bool),
        WellFormedParamExpr actionBits e →
        paramExprSize e ≤ fuel →
        decodeParamSkill actionBits fuel (encodeParamSkill actionBits e ++ rest) = some (e, rest) ∧
        (encodeParamSkill actionBits e).length = paramSkillBits actionBits e) ∧
     (∀ (actionBits exprFuel libFuel : Nat) (lib : List ParamSkillExpr) (rest : List Bool),
        (∀ e, e ∈ lib → WellFormedParamExpr actionBits e ∧ paramExprSize e ≤ exprFuel) →
        lib.length + 1 ≤ libFuel →
        decodeParamLibrary actionBits exprFuel libFuel
          (encodeParamLibrary actionBits lib ++ rest) = some (lib, rest) ∧
        (encodeParamLibrary actionBits lib).length = paramLibBits actionBits lib)) ∧
    ((∀ {S : Type} (G : DetGraph S Nat) (lib : List ParamSkillExpr) (args : List Nat)
        (depth : Nat) (e : ParamSkillExpr) (s0 sFinal : S) (trace : List Nat),
        execParamSkill G lib args depth e s0 = some (sFinal, trace) →
        execActions G s0 trace = some sFinal) ∧
     (∀ {S : Type} (P : DetProblem S Nat) (lib : List ParamSkillExpr) (args : List Nat)
        (depth : Nat) (e : ParamSkillExpr) (sFinal : S) (trace : List Nat),
        execParamSkill P.graph lib args depth e P.current = some (sFinal, trace) →
        P.desired sFinal = true →
        isValidPlan P trace = true) ∧
     (dualArgA ≠ dualArgB ∧
      dualStageWorld.desired dualStageWorld.current = false ∧
      (∀ ambientArgs : List Nat,
        execParamSkill dualStageGraph dualStageLibrary ambientArgs 2 (.call 1 [])
          ⟨0, by decide⟩ = some (⟨6, by decide⟩, dualStageExpectedTrace)) ∧
      isValidPlan dualStageWorld dualStageExpectedTrace = true ∧
      detExecCost dualStageGraph ⟨0, by decide⟩ dualStageExpectedTrace = 6)) ∧
    ((∀ (t1 t2 : List Nat) (tmpl : ParamSkillExpr) (args1 args2 : List Nat),
        antiUnifyPair t1 t2 = some (tmpl, args1, args2) →
        evalParamTemplate args1 tmpl = some t1 ∧ evalParamTemplate args2 tmpl = some t2) ∧
     (antiUnifyPair [0, 1, 2, 1] [0, 3, 4, 3] =
        some (.seq (.atom 0) (.seq (.param 0) (.seq (.param 1) (.param 0))), [1, 2], [3, 4])) ∧
     (∀ (m : Nat), 3 ≤ m →
        ∀ (t0 t1 : Fin m), t0 ≠ t1 →
          ∃ tmpl,
            antiUnifyPair (targetPlanNat m t0) (targetPlanNat m t1) =
              some (tmpl, [t0.val], [t1.val]) ∧
            (∀ (target : Fin m) (ambientArgs : List Nat),
              (targetTaskWorldNat m target).desired (targetTaskWorldNat m target).current = false ∧
              execParamSkill (targetTaskGraphNat m target) [tmpl] ambientArgs 1
                (.call 0 [target.val]) ⟨0, by decide⟩ =
                some (⟨5, by decide⟩, targetPlanNat m target) ∧
              isValidPlan (targetTaskWorldNat m target) (targetPlanNat m target) = true ∧
              detExecCost (targetTaskGraphNat m target) ⟨0, by decide⟩ (targetPlanNat m target) = 5) ∧
            (∀ (u v : Fin m), u ≠ v →
              execActions (targetTaskGraphNat m v) ⟨0, by decide⟩ (targetPlanNat m u) = none) ∧
            (∀ (actionBits : Nat) (target : Fin m) (rest : List Bool),
              natBitWidth (m + 2) ≤ actionBits →
              decodeParamLibrary actionBits (paramExprSize tmpl) 2
                (encodeParamLibrary actionBits [tmpl] ++ rest) = some ([tmpl], rest) ∧
              decodeParamSkill actionBits 1
                (encodeParamSkill actionBits (.call 0 [target.val]) ++ rest) =
                some (.call 0 [target.val], rest) ∧
              (encodeParamLibrary actionBits [tmpl]).length +
                  m * (encodeParamSkill actionBits (.call 0 [target.val])).length <
                m * flatBits actionBits 5))) ∧
    ((decodeEliasGamma [] = none ∧
      decodeEliasGamma [false] = none ∧
      decodeEliasGamma [false, true] = none) ∧
     (∀ (actionBits fuel : Nat),
        decodeParamSkill actionBits fuel [] = none ∧
        decodeParamSkill actionBits fuel [false] = none) ∧
     (∀ (actionBits exprFuel libFuel : Nat),
        decodeParamLibrary actionBits exprFuel libFuel [] = none) ∧
     (antiUnifyPair [] [] = none ∧
      antiUnifyPair [0] [0, 1] = none ∧
      (∀ (t1 t2 : List Nat), t1.length ≠ t2.length → antiUnifyPair t1 t2 = none)) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (lib : List ParamSkillExpr) (args : List Nat)
        (depth slot : Nat) (s : S),
        args.length ≤ slot →
        execParamSkill G lib args depth (.param slot) s = none) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (lib : List ParamSkillExpr) (args callArgs : List Nat)
        (depth idx : Nat) (s : S),
        lib.length ≤ idx →
        execParamSkill G lib args depth (.call idx callArgs) s = none) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (lib : List ParamSkillExpr) (args callArgs : List Nat)
        (idx : Nat) (s : S),
        execParamSkill G lib args 0 (.call idx callArgs) s = none)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ⟨by decide, rfl, ?_, rfl, ?_⟩⟩, ⟨?_, rfl, ?_⟩,
    ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ⟨rfl, rfl, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro width n rest hLt
    exact ⟨decodeNatFixed_roundtrip width n rest hLt, encodeNatFixed_length width n⟩
  · intro n rest
    exact ⟨decodeEliasGamma_roundtrip n rest, encodeEliasGamma_length n⟩
  · intro actionBits fuel e rest hWf hFuel
    exact ⟨decodeParamSkill_roundtrip actionBits e fuel rest hWf hFuel,
      encodeParamSkill_length actionBits e⟩
  · intro actionBits exprFuel libFuel lib rest hWf hFuel
    exact ⟨decodeParamLibrary_roundtrip actionBits exprFuel lib libFuel rest hWf hFuel,
      encodeParamLibrary_length actionBits lib⟩
  · intro S G lib args depth e s0 sFinal trace hExec
    exact execParamSkill_sound G lib depth args e s0 sFinal trace hExec
  · intro S P lib args depth e sFinal trace hExec hDes
    exact execParamSkill_validPlan P lib args depth e sFinal trace hExec hDes
  · intro ambientArgs
    exact dualStage_nested_exec ambientArgs
  · exact dualStage_cost_six
  · intro t1 t2 tmpl args1 args2 hAu
    exact antiUnifyPair_sound t1 t2 tmpl args1 args2 hAu
  · intro m hm t0 t1 hNe
    refine ⟨autoTargetTemplate m, antiUnifyPair_targetPlanNat m t0 t1 hNe, ?_, ?_, ?_⟩
    · intro target ambientArgs
      have hExec := autoTargetTemplate_solves_all m target ambientArgs
      have hValid : isValidPlan (targetTaskWorldNat m target) (targetPlanNat m target) = true :=
        execParamSkill_validPlan (targetTaskWorldNat m target) [autoTargetTemplate m] ambientArgs 1
          (.call 0 [target.val]) ⟨5, by decide⟩ (targetPlanNat m target) hExec rfl
      exact ⟨rfl, hExec, hValid, detExecCost_targetTaskGraphNat m target⟩
    · intro u v hUv
      exact targetPlanNat_distinct_fails m u v hUv
    · intro actionBits target rest hAct
      have hWfTmpl := autoTargetTemplate_wellFormed m actionBits hAct
      have hWfCall := targetCall_wellFormed m actionBits target hAct
      have hLibDec :
          decodeParamLibrary actionBits (paramExprSize (autoTargetTemplate m)) 2
            (encodeParamLibrary actionBits [autoTargetTemplate m] ++ rest) =
            some ([autoTargetTemplate m], rest) := by
        apply decodeParamLibrary_roundtrip
        · intro e he
          simp only [List.mem_singleton] at he
          rw [he]
          exact ⟨hWfTmpl, Nat.le_refl _⟩
        · simp
      have hCallDec :
          decodeParamSkill actionBits 1
            (encodeParamSkill actionBits (.call 0 [target.val]) ++ rest) =
            some (.call 0 [target.val], rest) :=
        decodeParamSkill_roundtrip actionBits (.call 0 [target.val]) 1 rest hWfCall (Nat.le_refl 1)
      exact ⟨hLibDec, hCallDec, autoTargetTemplate_encoded_beats_flat m actionBits target hm hAct⟩
  · intro actionBits fuel
    exact ⟨decodeParamSkill_nil actionBits fuel, decodeParamSkill_singleton_false actionBits fuel⟩
  · intro actionBits exprFuel libFuel
    exact decodeParamLibrary_nil actionBits exprFuel libFuel
  · intro t1 t2 hNe
    exact antiUnifyPair_none_of_ne_length t1 t2 hNe
  · intro S G lib args depth slot s hGe
    exact execParamSkill_param_oob G lib args depth slot s hGe
  · intro S G lib args callArgs depth idx s hGe
    exact execParamSkill_call_oob G lib args callArgs depth idx s hGe
  · intro S G lib args callArgs idx s
    rfl

end Link
