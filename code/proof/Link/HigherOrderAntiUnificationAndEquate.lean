import Link.PrefixFreeCodecAndAntiUnification

/-!
# Link.HigherOrderAntiUnificationAndEquate: Higher-Order AST Anti-Unification & Valley-Crossing Equate

This module proves Theorem 35 (`Link.higher_order_anti_unification_and_valley_equate_sound`),
closing Open Problem 8 and lifting Plotkin structural anti-unification from straight-line traces
to higher-order branching and fuel-bounded looping skill ASTs:

1. **Higher-Order Branching/Looping AST Anti-Unification (`HoSkillExpr`)**:
   - Six-constructor skill AST (`atom`, `seq`, `param`, `ifObs`, `whileFuel`, `call`) with an
     executable prefix-free bitstream codec (`encodeHoSkill` / `decodeHoSkill` and
     `encodeHoLibrary` / `decodeHoLibrary`) whose constructor tags have exact Kraft sum `1`
     (`2⁻² + 2⁻² + 4 * 2⁻³ = 1`), exact bit-length formulas (`hoSkillBits`, `hoLibBits`), and
     kernel-checked self-delimiting `++ rest` left-inverse round-trips.
   - Total depth- and fuel-bounded live execution (`execHoSkill`) with fresh call-site argument
     binding and universal `execActions` / `isValidPlan` soundness.
   - Recursive structural anti-unification (`antiUnifyHoExpr`) preserving matching `seq`, `ifObs`,
     `whileFuel`, and `call` structure while abstracting differing `.atom` leaves into shared
     co-varying `.param` slots, with universal structural instantiation soundness
     (`instantiateHoExpr`), universal live-execution preservation, and a concrete branching +
     looping family witness (`m ≥ 3`) achieving strict two-part encoded bitstream MDL compression.
2. **Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8)**:
   - Concrete finite weighted action monoid (`ValleyWord`, `valleyGraph`, `valleyWordCost`) with
     semantic-preserving contextual bidirectional rewrite rules (`valleyRewriteStep`), where
     `valleyStartWord` has execution cost `6`, `valleyShortcutWord` has globally optimal execution
     cost `2 < 6`, and EVERY rewrite path from `valleyStartWord` to `valleyShortcutWord` must cross
     a peak word of strictly higher execution cost `≥ 10 > 6`.
   - Constructive proof of Greedy Monotone Descent Impossibility (permanently trapped at cost `6`),
     universal peak-height lower bound (`peakBound < 10` cannot reach `valleyShortcutWord`), and
     certified bounded-peak E-graph saturation discovery (`valleyPeakSearch`) finding
     `valleyShortcutWord` for every `peakBound ≥ 10` and `rounds ≥ 2` while preserving exact
     transition semantics on every state.
3. **Exact Compute-Split Tradeoff Theorem (Open Problem 8)**:
   - Exact integer break-even characterization
     `egraphSplitCost cSat n cShort < directOnlyCost n cRaw ↔ cSat < n * (cRaw - cShort)` for
     every `cShort < cRaw`, with general budget-feasibility separation in both the saturation-wins
     regime and the small-`n` direct-search-wins converse, instantiated on the valley-crossing
     cost parameters (`cRaw = 6`, `cShort = 2`, `cSat = 12`).
4. **Fail-Closed Negative Controls**:
   - Mismatched constructors, mismatched `ifObs` guards, mismatched `whileFuel` guards or fuel,
     mismatched `call` indices or arities, and free `.param` inputs make `antiUnifyHoExpr` return
     `none`.
   - Insufficient peak height (`peakBound < 10`) prevents reaching `valleyShortcutWord`.
   - Out-of-bounds `.param`, out-of-bounds `.call`, zero call depth (`depth = 0`), and truncated
     bitstreams all fail closed to `none`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Defines `HoSkillExpr`, `hoExprSize`, `WellFormedHoExpr`, `hoSkillBits`, `hoLibBits`,
  `encodeHoSkill`, `decodeHoSkill`, `encodeHoLibrary`, `decodeHoLibrary`, `execHoSkill`,
  `instantiateHoExpr`, and `antiUnifyHoExpr`.
- Proves exact prefix-free bitstream lengths and `++ rest` left-inverse round-trips for
  `encodeHoSkill`/`decodeHoSkill` and `encodeHoLibrary`/`decodeHoLibrary`.
- Proves universal execution soundness (`execHoSkill` implies `execActions` and `isValidPlan`),
  universal anti-unification reproduction (`antiUnifyHoExpr e1 e2 = some (tmpl, args1, args2)`
  implies `instantiateHoExpr args1 tmpl = some e1 ∧ instantiateHoExpr args2 tmpl = some e2`),
  and universal behavioral equivalence between instantiated templates and bound parameter frames.
- Proves concrete co-varying branching + looping family synthesis, dual-mode execution, and
  strict encoded two-part family MDL compression for every `m ≥ 3` and every injective
  `actionBits ≥ natBitWidth (m + 3)`. The two-part family MDL sum (`encodeHoLibrary` plus `m`
  self-delimiting invocation bitstreams vs `m` flat concrete `HoSkillExpr` bitstreams) is
  prefix-free conditioned on a fixed, known family size `m` supplied out-of-band (where any
  shared `eliasGammaBits m` list-length header cancels identically on both sides).
- Defines the finite weighted rewrite system `ValleySym`, `ValleyWord`, `valleyGraph`,
  `valleyWordCost`, `valleyRulePairs`, `valleyRewriteStep`, `valleyNeighbors`,
  `valleyReachableWithinPeak`, `valleyMonotoneReachable`, and `valleyPeakSearch`, proving
  monotone trap impossibility, universal `< 10` peak obstruction, global optimality of cost `2`,
  and sound bounded-peak discovery at `peakBound ≥ 10`, `rounds ≥ 2`.
- Proves the exact compute-split break-even iff and both saturation-wins and direct-search-wins
  budget feasibility separations.

Does not prove:
- Automatic anti-unification across differing control-flow topologies (e.g., aligning a loop
  against an unrolled straight-line sequence, or abstracting call-site `argActions` inside `.call`
  nodes into parameter slots).
- Self-delimiting encoding of variable-length multi-task invocation lists without an out-of-band
  family size `m` (matching the fixed-`m` flat concrete family baseline, where any shared
  `eliasGammaBits m` count header cancels identically on both sides).
- General undecidable word-problem completeness for arbitrary infinite string-rewriting systems
  beyond the certified finite-peak E-graph saturation model proved here.
- Unbounded recursion or non-terminating evaluation without explicit call-depth and loop-fuel
  bounds.
- Stochastic, continuous, or floating-point cost models outside Link Theory's strictly discrete,
  deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Higher-Order Branching/Looping Skill AST & Prefix-Free Bitstream Codec
-/

/-- Higher-order branching, fuel-bounded looping, and call-site parameterized skill AST
    over `Nat` action codes and `Bool` observations. -/
inductive HoSkillExpr : Type where
  | atom (a : Nat)
  | seq (p q : HoSkillExpr)
  | param (slot : Nat)
  | ifObs (wantObs : Bool) (thenBr elseBr : HoSkillExpr)
  | whileFuel (guardObs : Bool) (fuel : Nat) (body : HoSkillExpr)
  | call (idx : Nat) (argActions : List Nat)
  deriving DecidableEq

/-- Structural node count of a `HoSkillExpr` (strictly positive for every expression). -/
def hoExprSize : HoSkillExpr → Nat
  | .atom _ => 1
  | .seq p q => 1 + hoExprSize p + hoExprSize q
  | .param _ => 1
  | .ifObs _ t e => 1 + hoExprSize t + hoExprSize e
  | .whileFuel _ _ b => 1 + hoExprSize b
  | .call _ _ => 1

/-- Well-formedness predicate ensuring every concrete action code fits in `actionBits` bits. -/
def WellFormedHoExpr (actionBits : Nat) : HoSkillExpr → Prop
  | .atom a => a < 2 ^ actionBits
  | .seq p q => WellFormedHoExpr actionBits p ∧ WellFormedHoExpr actionBits q
  | .param _ => True
  | .ifObs _ t e => WellFormedHoExpr actionBits t ∧ WellFormedHoExpr actionBits e
  | .whileFuel _ _ b => WellFormedHoExpr actionBits b
  | .call _ argActions => ∀ a, a ∈ argActions → a < 2 ^ actionBits

/-- Exact Kraft-McMillan prefix-free bit length of `HoSkillExpr` (tag Kraft sum
    `2⁻² + 2⁻² + 4 * 2⁻³ = 1` exactly):
    - `.atom a`: tag `00` (2 bits) + `actionBits`
    - `.seq p q`: tag `01` (2 bits) + child bitstreams
    - `.param slot`: tag `100` (3 bits) + `eliasGammaBits slot`
    - `.call idx argActions`: tag `101` (3 bits) + `eliasGammaBits idx` +
      `eliasGammaBits argActions.length` + `argActions.length * actionBits`
    - `.ifObs wantObs t e`: tag `110` (3 bits) + 1-bit `wantObs` + child bitstreams
    - `.whileFuel guardObs fuel b`: tag `111` (3 bits) + 1-bit `guardObs` +
      `eliasGammaBits fuel` + body bitstream. -/
def hoSkillBits (actionBits : Nat) : HoSkillExpr → Nat
  | .atom _ => 2 + actionBits
  | .seq p q => 2 + hoSkillBits actionBits p + hoSkillBits actionBits q
  | .param slot => 3 + eliasGammaBits slot
  | .ifObs _ t e => 4 + hoSkillBits actionBits t + hoSkillBits actionBits e
  | .whileFuel _ fuel b => 4 + eliasGammaBits fuel + hoSkillBits actionBits b
  | .call idx argActions =>
    3 + eliasGammaBits idx + eliasGammaBits argActions.length + argActions.length * actionBits

/-- Exact self-delimiting bit length of a `HoSkillExpr` library: one `true` continuation bit
    per entry plus one `false` terminator bit (`lib.length + 1 + sum`). -/
def hoLibBits (actionBits : Nat) (lib : List HoSkillExpr) : Nat :=
  lib.length + 1 + (lib.map (hoSkillBits actionBits)).sum

/-- Executable self-delimiting prefix-free bitstream encoder for `HoSkillExpr`. -/
def encodeHoSkill (actionBits : Nat) : HoSkillExpr → List Bool
  | .atom a =>
    false :: false :: encodeNatFixed actionBits a
  | .seq p q =>
    false :: true :: (encodeHoSkill actionBits p ++ encodeHoSkill actionBits q)
  | .param slot =>
    true :: false :: false :: encodeEliasGamma slot
  | .call idx argActions =>
    true :: false :: true ::
      (encodeEliasGamma idx ++
        encodeEliasGamma argActions.length ++
        encodeNatFixedList actionBits argActions)
  | .ifObs wantObs t e =>
    true :: true :: false :: wantObs ::
      (encodeHoSkill actionBits t ++ encodeHoSkill actionBits e)
  | .whileFuel guardObs fuel b =>
    true :: true :: true :: guardObs ::
      (encodeEliasGamma fuel ++ encodeHoSkill actionBits b)

/-- Total fuel-bounded executable prefix-free bitstream decoder for `HoSkillExpr`.
    Fails closed to `none` on exhausted fuel or any truncated bitstream. -/
def decodeHoSkill (actionBits : Nat) :
    Nat → List Bool → Option (HoSkillExpr × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: bits =>
    match decodeNatFixed actionBits bits with
    | none => none
    | some (a, rest) => some (.atom a, rest)
  | fuel + 1, false :: true :: bits =>
    match decodeHoSkill actionBits fuel bits with
    | none => none
    | some (p, bits1) =>
      match decodeHoSkill actionBits fuel bits1 with
      | none => none
      | some (q, rest) => some (.seq p q, rest)
  | _ + 1, true :: false :: false :: bits =>
    match decodeEliasGamma bits with
    | none => none
    | some (slot, rest) => some (.param slot, rest)
  | _ + 1, true :: false :: true :: bits =>
    match decodeEliasGamma bits with
    | none => none
    | some (idx, bits1) =>
      match decodeEliasGamma bits1 with
      | none => none
      | some (argCount, bits2) =>
        match decodeNatFixedList actionBits argCount bits2 with
        | none => none
        | some (argActions, rest) => some (.call idx argActions, rest)
  | fuel + 1, true :: true :: false :: wantObs :: bits =>
    match decodeHoSkill actionBits fuel bits with
    | none => none
    | some (t, bits1) =>
      match decodeHoSkill actionBits fuel bits1 with
      | none => none
      | some (e, rest) => some (.ifObs wantObs t e, rest)
  | fuel + 1, true :: true :: true :: guardObs :: bits =>
    match decodeEliasGamma bits with
    | none => none
    | some (loopFuel, bits1) =>
      match decodeHoSkill actionBits fuel bits1 with
      | none => none
      | some (b, rest) => some (.whileFuel guardObs loopFuel b, rest)
  | _ + 1, _ => none

/-- Executable self-delimiting bitstream encoder for a `HoSkillExpr` library. -/
def encodeHoLibrary (actionBits : Nat) : List HoSkillExpr → List Bool
  | [] => [false]
  | e :: restLib =>
    true :: (encodeHoSkill actionBits e ++ encodeHoLibrary actionBits restLib)

/-- Total fuel-bounded executable self-delimiting bitstream decoder for a `HoSkillExpr` library. -/
def decodeHoLibrary (actionBits exprFuel : Nat) :
    Nat → List Bool → Option (List HoSkillExpr × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | libFuel + 1, true :: bits =>
    match decodeHoSkill actionBits exprFuel bits with
    | none => none
    | some (e, bits1) =>
      match decodeHoLibrary actionBits exprFuel libFuel bits1 with
      | none => none
      | some (es, rest) => some (e :: es, rest)

private theorem encodeNatFixed_len_ho (width n : Nat) :
    (encodeNatFixed width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [encodeNatFixed, List.length_cons, ih (n / 2)]

private theorem decodeNatFixed_rt_ho (width n : Nat) (rest : List Bool) (hLt : n < 2 ^ width) :
    decodeNatFixed width (encodeNatFixed width n ++ rest) = some (n, rest) :=
  (prefix_free_codec_call_args_and_anti_unification.1.1 width n rest hLt).1

private theorem encodeEliasGamma_len_ho (n : Nat) :
    (encodeEliasGamma n).length = eliasGammaBits n :=
  (prefix_free_codec_call_args_and_anti_unification.1.2.1 n []).2

private theorem decodeEliasGamma_rt_ho (n : Nat) (rest : List Bool) :
    decodeEliasGamma (encodeEliasGamma n ++ rest) = some (n, rest) :=
  (prefix_free_codec_call_args_and_anti_unification.1.2.1 n rest).1

private theorem encodeNatFixedList_len_ho (width : Nat) :
    ∀ (xs : List Nat), (encodeNatFixedList width xs).length = xs.length * width
  | [] => by simp only [encodeNatFixedList, List.length_nil, Nat.zero_mul]
  | a :: xs => by
    simp only [encodeNatFixedList, List.length_append, encodeNatFixed_len_ho,
      encodeNatFixedList_len_ho width xs, List.length_cons, Nat.succ_mul]
    omega

private theorem decodeNatFixedList_rt_ho (width : Nat) :
    ∀ (xs : List Nat) (rest : List Bool),
      (∀ a, a ∈ xs → a < 2 ^ width) →
      decodeNatFixedList width xs.length (encodeNatFixedList width xs ++ rest) = some (xs, rest)
  | [], _, _ => rfl
  | a :: xs, rest, hWf => by
    have hA : a < 2 ^ width := hWf a List.mem_cons_self
    have hXs : ∀ x, x ∈ xs → x < 2 ^ width := fun x hx => hWf x (List.mem_cons_of_mem a hx)
    simp only [encodeNatFixedList, List.length_cons, decodeNatFixedList, List.append_assoc]
    rw [decodeNatFixed_rt_ho width a (encodeNatFixedList width xs ++ rest) hA]
    dsimp only
    rw [decodeNatFixedList_rt_ho width xs rest hXs]

private theorem encodeHoSkill_length (actionBits : Nat) :
    ∀ (e : HoSkillExpr), (encodeHoSkill actionBits e).length = hoSkillBits actionBits e
  | .atom a => by
    simp only [encodeHoSkill, hoSkillBits, List.length_cons, encodeNatFixed_len_ho]
    omega
  | .seq p q => by
    simp only [encodeHoSkill, hoSkillBits, List.length_cons, List.length_append,
      encodeHoSkill_length actionBits p, encodeHoSkill_length actionBits q]
    omega
  | .param slot => by
    simp only [encodeHoSkill, hoSkillBits, List.length_cons, encodeEliasGamma_len_ho]
    omega
  | .ifObs _ t e => by
    simp only [encodeHoSkill, hoSkillBits, List.length_cons, List.length_append,
      encodeHoSkill_length actionBits t, encodeHoSkill_length actionBits e]
    omega
  | .whileFuel _ loopFuel b => by
    simp only [encodeHoSkill, hoSkillBits, List.length_cons, List.length_append,
      encodeEliasGamma_len_ho, encodeHoSkill_length actionBits b]
    omega
  | .call idx argActions => by
    simp only [encodeHoSkill, hoSkillBits, List.length_cons, List.length_append,
      encodeEliasGamma_len_ho, encodeNatFixedList_len_ho]
    omega

private theorem decodeHoSkill_roundtrip (actionBits : Nat) :
    ∀ (e : HoSkillExpr) (fuel : Nat) (rest : List Bool),
      WellFormedHoExpr actionBits e →
      hoExprSize e ≤ fuel →
      decodeHoSkill actionBits fuel (encodeHoSkill actionBits e ++ rest) = some (e, rest)
  | .atom _, 0, _, _, hFuel => by
    simp only [hoExprSize] at hFuel
    omega
  | .atom a, _ + 1, rest, hWf, _ => by
    simp only [encodeHoSkill, List.cons_append, decodeHoSkill]
    rw [decodeNatFixed_rt_ho actionBits a rest hWf]
  | .seq _ _, 0, _, _, hFuel => by
    simp only [hoExprSize] at hFuel
    omega
  | .seq p q, fuel + 1, rest, hWf, hFuel => by
    have hPSize : hoExprSize p ≤ fuel := by
      simp only [hoExprSize] at hFuel
      omega
    have hQSize : hoExprSize q ≤ fuel := by
      simp only [hoExprSize] at hFuel
      omega
    simp only [encodeHoSkill, List.cons_append, List.append_assoc, decodeHoSkill]
    rw [decodeHoSkill_roundtrip actionBits p fuel (encodeHoSkill actionBits q ++ rest) hWf.1 hPSize]
    dsimp only
    rw [decodeHoSkill_roundtrip actionBits q fuel rest hWf.2 hQSize]
  | .param _, 0, _, _, hFuel => by
    simp only [hoExprSize] at hFuel
    omega
  | .param slot, _ + 1, rest, _, _ => by
    simp only [encodeHoSkill, List.cons_append, decodeHoSkill]
    rw [decodeEliasGamma_rt_ho slot rest]
  | .ifObs _ _ _, 0, _, _, hFuel => by
    simp only [hoExprSize] at hFuel
    omega
  | .ifObs wantObs t e, fuel + 1, rest, hWf, hFuel => by
    have hTSize : hoExprSize t ≤ fuel := by
      simp only [hoExprSize] at hFuel
      omega
    have hESize : hoExprSize e ≤ fuel := by
      simp only [hoExprSize] at hFuel
      omega
    simp only [encodeHoSkill, List.cons_append, List.append_assoc, decodeHoSkill]
    rw [decodeHoSkill_roundtrip actionBits t fuel (encodeHoSkill actionBits e ++ rest) hWf.1 hTSize]
    dsimp only
    rw [decodeHoSkill_roundtrip actionBits e fuel rest hWf.2 hESize]
  | .whileFuel _ _ _, 0, _, _, hFuel => by
    simp only [hoExprSize] at hFuel
    omega
  | .whileFuel guardObs loopFuel b, fuel + 1, rest, hWf, hFuel => by
    have hBSize : hoExprSize b ≤ fuel := by
      simp only [hoExprSize] at hFuel
      omega
    simp only [encodeHoSkill, List.cons_append, List.append_assoc, decodeHoSkill]
    rw [decodeEliasGamma_rt_ho loopFuel (encodeHoSkill actionBits b ++ rest)]
    dsimp only
    rw [decodeHoSkill_roundtrip actionBits b fuel rest hWf hBSize]
  | .call _ _, 0, _, _, hFuel => by
    simp only [hoExprSize] at hFuel
    omega
  | .call idx argActions, _ + 1, rest, hWf, _ => by
    simp only [encodeHoSkill, List.cons_append, List.append_assoc, decodeHoSkill]
    rw [decodeEliasGamma_rt_ho idx
      (encodeEliasGamma argActions.length ++ (encodeNatFixedList actionBits argActions ++ rest))]
    dsimp only
    rw [decodeEliasGamma_rt_ho argActions.length
      (encodeNatFixedList actionBits argActions ++ rest)]
    dsimp only
    rw [decodeNatFixedList_rt_ho actionBits argActions rest hWf]

private theorem encodeHoLibrary_length (actionBits : Nat) :
    ∀ (lib : List HoSkillExpr), (encodeHoLibrary actionBits lib).length = hoLibBits actionBits lib
  | [] => rfl
  | e :: restLib => by
    simp only [encodeHoLibrary, hoLibBits, List.length_cons, List.length_append,
      List.map_cons, List.sum_cons, encodeHoSkill_length]
    have ih := encodeHoLibrary_length actionBits restLib
    unfold hoLibBits at ih
    omega

private theorem decodeHoLibrary_roundtrip (actionBits exprFuel : Nat) :
    ∀ (lib : List HoSkillExpr) (libFuel : Nat) (rest : List Bool),
      (∀ e, e ∈ lib → WellFormedHoExpr actionBits e ∧ hoExprSize e ≤ exprFuel) →
      lib.length + 1 ≤ libFuel →
      decodeHoLibrary actionBits exprFuel libFuel
        (encodeHoLibrary actionBits lib ++ rest) = some (lib, rest)
  | [], 0, _, _, hFuel => by
    simp only [List.length_nil] at hFuel
    omega
  | [], _ + 1, _, _, _ => rfl
  | _ :: _, 0, _, _, hFuel => by
    simp only [List.length_cons] at hFuel
    omega
  | e :: restLib, libFuel + 1, rest, hWf, hFuel => by
    have hE := hWf e List.mem_cons_self
    have hRest : ∀ x, x ∈ restLib → WellFormedHoExpr actionBits x ∧ hoExprSize x ≤ exprFuel :=
      fun x hx => hWf x (List.mem_cons_of_mem e hx)
    have hRestFuel : restLib.length + 1 ≤ libFuel := by
      simp only [List.length_cons] at hFuel
      omega
    simp only [encodeHoLibrary, List.cons_append, List.append_assoc, decodeHoLibrary]
    rw [decodeHoSkill_roundtrip actionBits e exprFuel
      (encodeHoLibrary actionBits restLib ++ rest) hE.1 hE.2]
    dsimp only
    rw [decodeHoLibrary_roundtrip actionBits exprFuel restLib libFuel rest hRest hRestFuel]

/-!
## 2. Live Execution Semantics (`execHoSkill`) & Universal Soundness
-/

/-- Structurally recursive live executor for `HoSkillExpr` parameterized by call handler `recCall`. -/
def execHoSkillAux {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (args : List Nat)
    (recCall : Nat → List Nat → S → Option (S × List Nat)) :
    HoSkillExpr → S → Option (S × List Nat)
  | .atom a, s =>
    match G.next s a with
    | none => none
    | some s' => some (s', [a])
  | .seq p q, s =>
    match execHoSkillAux G obs args recCall p s with
    | none => none
    | some (s1, tr1) =>
      match execHoSkillAux G obs args recCall q s1 with
      | none => none
      | some (s2, tr2) => some (s2, tr1 ++ tr2)
  | .param slot, s =>
    match args[slot]? with
    | none => none
    | some a =>
      match G.next s a with
      | none => none
      | some s' => some (s', [a])
  | .ifObs wantObs thenBr elseBr, s =>
    if obs s = wantObs then
      execHoSkillAux G obs args recCall thenBr s
    else
      execHoSkillAux G obs args recCall elseBr s
  | .whileFuel guardObs fuel body, s =>
    execWhileFuel obs (execHoSkillAux G obs args recCall body) guardObs fuel s
  | .call idx callArgs, s => recCall idx callArgs s

/-- Total depth- and fuel-bounded live executor for `HoSkillExpr` over deterministic graph `G`.
    Every `.call idx callArgs` evaluates `lib[idx]?` with freshly bound `callArgs` (never leaking
    stale ambient `args`) and decremented call depth. Out-of-bounds `.param`, out-of-bounds
    `.call`, illegal transitions, and exhausted call depth (`depth = 0`) all fail closed to `none`. -/
def execHoSkill {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
    (args : List Nat) : Nat → HoSkillExpr → S → Option (S × List Nat)
  | 0, expr, s =>
    execHoSkillAux G obs args (fun _ _ _ => none) expr s
  | depth + 1, expr, s =>
    execHoSkillAux G obs args
      (fun idx callArgs s' =>
        match lib[idx]? with
        | none => none
        | some body => execHoSkill G obs lib callArgs depth body s')
      expr s

private theorem execActions_append_ho {S A : Type} (G : DetGraph S A) :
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
    | some s' => exact execActions_append_ho G rest l2 s'

private theorem execWhileFuel_sound_ho {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (execBody : S → Option (S × List Nat))
    (hBody : ∀ s s' tr, execBody s = some (s', tr) → execActions G s tr = some s')
    (guardObs : Bool) :
    ∀ (fuel : Nat) (s0 sFinal : S) (trace : List Nat),
      execWhileFuel obs execBody guardObs fuel s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | 0, s0, sFinal, trace, h => by
    simp only [execWhileFuel] at h
    injection h with hPair
    have hS : s0 = sFinal := congrArg Prod.fst hPair
    have hTr : [] = trace := congrArg Prod.snd hPair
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
          have hS : s2 = sFinal := congrArg Prod.fst hPair
          have hTr : tr1 ++ tr2 = trace := congrArg Prod.snd hPair
          subst hS
          subst hTr
          rw [execActions_append_ho, hBody s0 s1 tr1 hB]
          exact execWhileFuel_sound_ho G obs execBody hBody guardObs fuel s1 s2 tr2 hW
    · injection h with hPair
      have hS : s0 = sFinal := congrArg Prod.fst hPair
      have hTr : [] = trace := congrArg Prod.snd hPair
      subst hS
      subst hTr
      rfl

private theorem execHoSkillAux_sound {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (args : List Nat) (recCall : Nat → List Nat → S → Option (S × List Nat))
    (hRec : ∀ idx callArgs s0 sFinal trace,
      recCall idx callArgs s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal) :
    ∀ (expr : HoSkillExpr) (s0 sFinal : S) (trace : List Nat),
      execHoSkillAux G obs args recCall expr s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | .atom a, s0, sFinal, trace, hExec => by
    simp only [execHoSkillAux] at hExec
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
    simp only [execHoSkillAux] at hExec
    cases hP : execHoSkillAux G obs args recCall p s0 with
    | none =>
      rw [hP] at hExec
      cases hExec
    | some res1 =>
      rcases res1 with ⟨s1, tr1⟩
      rw [hP] at hExec
      dsimp only at hExec
      cases hQ : execHoSkillAux G obs args recCall q s1 with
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
        rw [execActions_append_ho, execHoSkillAux_sound G obs args recCall hRec p s0 s1 tr1 hP]
        exact execHoSkillAux_sound G obs args recCall hRec q s1 s2 tr2 hQ
  | .param slot, s0, sFinal, trace, hExec => by
    simp only [execHoSkillAux] at hExec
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
  | .ifObs _ thenBr elseBr, s0, sFinal, trace, hExec => by
    unfold execHoSkillAux at hExec
    split at hExec
    · exact execHoSkillAux_sound G obs args recCall hRec thenBr s0 sFinal trace hExec
    · exact execHoSkillAux_sound G obs args recCall hRec elseBr s0 sFinal trace hExec
  | .whileFuel guardObs fuel body, s0, sFinal, trace, hExec => by
    unfold execHoSkillAux at hExec
    exact execWhileFuel_sound_ho G obs (execHoSkillAux G obs args recCall body)
      (fun s s' tr hb => execHoSkillAux_sound G obs args recCall hRec body s s' tr hb)
      guardObs fuel s0 sFinal trace hExec
  | .call idx callArgs, s0, sFinal, trace, hExec =>
    hRec idx callArgs s0 sFinal trace hExec

private theorem execHoSkill_sound {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (lib : List HoSkillExpr) :
    ∀ (depth : Nat) (args : List Nat) (expr : HoSkillExpr) (s0 sFinal : S) (trace : List Nat),
      execHoSkill G obs lib args depth expr s0 = some (sFinal, trace) →
      execActions G s0 trace = some sFinal
  | 0, args, expr, s0, sFinal, trace, hExec =>
    execHoSkillAux_sound G obs args (fun _ _ _ => none)
      (fun _ _ _ _ _ hNone => by cases hNone) expr s0 sFinal trace hExec
  | depth + 1, args, expr, s0, sFinal, trace, hExec =>
    execHoSkillAux_sound G obs args
      (fun idx callArgs s' =>
        match lib[idx]? with
        | none => none
        | some body => execHoSkill G obs lib callArgs depth body s')
      (fun idx callArgs s' sF tr hCall => by
        cases hLib : lib[idx]? with
        | none =>
          rw [hLib] at hCall
          cases hCall
        | some body =>
          rw [hLib] at hCall
          exact execHoSkill_sound G obs lib depth callArgs body s' sF tr hCall)
      expr s0 sFinal trace hExec

private theorem execHoSkill_validPlan {S : Type} (P : DetProblem S Nat) (obs : S → Bool)
    (lib : List HoSkillExpr) (args : List Nat) (depth : Nat) (expr : HoSkillExpr)
    (sFinal : S) (trace : List Nat)
    (hExec : execHoSkill P.graph obs lib args depth expr P.current = some (sFinal, trace))
    (hDes : P.desired sFinal = true) :
    isValidPlan P trace = true := by
  unfold isValidPlan
  rw [execHoSkill_sound P.graph obs lib depth args expr P.current sFinal trace hExec]
  exact hDes

/-!
## 3. Higher-Order Structural AST Anti-Unification & Template Instantiation
-/

/-- Structural instantiation of a `HoSkillExpr` template against concrete argument vector `args`,
    replacing every `.param slot` with `.atom (args[slot])` while preserving all control flow
    (`.seq`, `.ifObs`, `.whileFuel`, `.call`). Out-of-bounds `.param` fails closed to `none`. -/
def instantiateHoExpr (args : List Nat) : HoSkillExpr → Option HoSkillExpr
  | .atom a => some (.atom a)
  | .param slot =>
    match args[slot]? with
    | none => none
    | some a => some (.atom a)
  | .seq p q =>
    match instantiateHoExpr args p, instantiateHoExpr args q with
    | some p', some q' => some (.seq p' q')
    | _, _ => none
  | .ifObs wantObs t e =>
    match instantiateHoExpr args t, instantiateHoExpr args e with
    | some t', some e' => some (.ifObs wantObs t' e')
    | _, _ => none
  | .whileFuel guardObs fuel b =>
    match instantiateHoExpr args b with
    | some b' => some (.whileFuel guardObs fuel b')
    | none => none
  | .call idx callArgs => some (.call idx callArgs)

/-- Generalize one aligned concrete action pair `(a, b)` against substitution environment `env`,
    preserving identical atoms and reusing existing `.param slot` indices for co-varying pairs. -/
def antiUnifyHoStep (env : List (Nat × Nat)) (a b : Nat) :
    HoSkillExpr × List (Nat × Nat) :=
  if a = b then
    (.atom a, env)
  else
    match findPairSlot (a, b) env with
    | some slot => (.param slot, env)
    | none => (.param env.length, env ++ [(a, b)])

/-- Recursive higher-order structural anti-unification over two `HoSkillExpr` trees, threading
    the monotone co-varying substitution environment `env`. Preserves matching `.seq`, `.ifObs`,
    `.whileFuel`, and `.call` control-flow structure; abstracts differing `.atom` leaves into
    shared `.param` slots; fails closed to `none` on mismatched constructors, mismatched guards
    or loop fuel, mismatched `.call` indices/arguments, or free `.param` inputs. -/
def antiUnifyHoAux (env : List (Nat × Nat)) :
    HoSkillExpr → HoSkillExpr → Option (HoSkillExpr × List (Nat × Nat))
  | .atom a, .atom b =>
    some (antiUnifyHoStep env a b)
  | .seq p1 q1, .seq p2 q2 =>
    match antiUnifyHoAux env p1 p2 with
    | none => none
    | some (pTmpl, env1) =>
      match antiUnifyHoAux env1 q1 q2 with
      | none => none
      | some (qTmpl, env2) => some (.seq pTmpl qTmpl, env2)
  | .ifObs w1 t1 e1, .ifObs w2 t2 e2 =>
    if w1 = w2 then
      match antiUnifyHoAux env t1 t2 with
      | none => none
      | some (tTmpl, env1) =>
        match antiUnifyHoAux env1 e1 e2 with
        | none => none
        | some (eTmpl, env2) => some (.ifObs w1 tTmpl eTmpl, env2)
    else
      none
  | .whileFuel g1 f1 b1, .whileFuel g2 f2 b2 =>
    if g1 = g2 ∧ f1 = f2 then
      match antiUnifyHoAux env b1 b2 with
      | none => none
      | some (bTmpl, env1) => some (.whileFuel g1 f1 bTmpl, env1)
    else
      none
  | .call i1 a1, .call i2 a2 =>
    if i1 = i2 ∧ a1 = a2 then
      some (.call i1 a1, env)
    else
      none
  | _, _ => none

/-- Constructive higher-order AST anti-unifier for two `HoSkillExpr` programs `(e1, e2)`:
    returns `some (tmpl, args1, args2)` where `tmpl` generalizes both trees with co-varying
    `.param` slot reuse and `args1`, `args2` are the exact extracted argument vectors. -/
def antiUnifyHoExpr (e1 e2 : HoSkillExpr) : Option (HoSkillExpr × List Nat × List Nat) :=
  match antiUnifyHoAux [] e1 e2 with
  | none => none
  | some (tmpl, env) => some (tmpl, env.map Prod.fst, env.map Prod.snd)

private theorem list_getElem?_append_left_ho {α : Type} :
    ∀ (xs ys : List α) (i : Nat) (v : α),
      xs[i]? = some v → (xs ++ ys)[i]? = some v
  | [], _, i, _, h => by cases i <;> cases h
  | _ :: _, _, 0, _, h => by
    simp only [List.cons_append, List.getElem?_cons_zero] at h ⊢
    exact h
  | _ :: xs, ys, i + 1, v, h => by
    simp only [List.cons_append, List.getElem?_cons_succ] at h ⊢
    exact list_getElem?_append_left_ho xs ys i v h

private theorem list_getElem?_append_at_length_ho {α : Type} :
    ∀ (xs ys : List α) (v : α),
      (xs ++ v :: ys)[xs.length]? = some v
  | [], _, _ => rfl
  | _ :: xs, ys, v => by
    simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
    exact list_getElem?_append_at_length_ho xs ys v

private theorem list_getElem?_map_ho {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (v : α),
      xs[i]? = some v → (xs.map f)[i]? = some (f v)
  | [], i, _, h => by cases i <;> cases h
  | _ :: _, 0, _, h => by
    simp only [List.map_cons, List.getElem?_cons_zero] at h ⊢
    injection h with hEq
    rw [hEq]
  | _ :: xs, i + 1, v, h => by
    simp only [List.map_cons, List.getElem?_cons_succ] at h ⊢
    exact list_getElem?_map_ho f xs i v h

private theorem findPairSlot_sound_ho (pair : Nat × Nat) :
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
        exact findPairSlot_sound_ho pair rest i hRec

private theorem antiUnifyHoStep_sound (env : List (Nat × Nat)) (a b : Nat) :
    (∃ suf, (antiUnifyHoStep env a b).2 = env ++ suf) ∧
    (∀ suf2,
      instantiateHoExpr (((antiUnifyHoStep env a b).2 ++ suf2).map Prod.fst)
        (antiUnifyHoStep env a b).1 = some (.atom a) ∧
      instantiateHoExpr (((antiUnifyHoStep env a b).2 ++ suf2).map Prod.snd)
        (antiUnifyHoStep env a b).1 = some (.atom b)) := by
  unfold antiUnifyHoStep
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
      have hGet : env[slot]? = some (a, b) := findPairSlot_sound_ho (a, b) env slot hFind
      have hExt : (env ++ suf2)[slot]? = some (a, b) :=
        list_getElem?_append_left_ho env suf2 slot (a, b) hGet
      have hFst : ((env ++ suf2).map Prod.fst)[slot]? = some a :=
        list_getElem?_map_ho Prod.fst (env ++ suf2) slot (a, b) hExt
      have hSnd : ((env ++ suf2).map Prod.snd)[slot]? = some b :=
        list_getElem?_map_ho Prod.snd (env ++ suf2) slot (a, b) hExt
      simp only [instantiateHoExpr, hFst, hSnd, and_self]
    | none =>
      refine ⟨⟨[(a, b)], rfl⟩, ?_⟩
      intro suf2
      have hAssoc : env ++ [(a, b)] ++ suf2 = env ++ (a, b) :: suf2 := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hAt : (env ++ [(a, b)] ++ suf2)[env.length]? = some (a, b) := by
        rw [hAssoc]
        exact list_getElem?_append_at_length_ho env suf2 (a, b)
      have hFst : ((env ++ [(a, b)] ++ suf2).map Prod.fst)[env.length]? = some a :=
        list_getElem?_map_ho Prod.fst (env ++ [(a, b)] ++ suf2) env.length (a, b) hAt
      have hSnd : ((env ++ [(a, b)] ++ suf2).map Prod.snd)[env.length]? = some b :=
        list_getElem?_map_ho Prod.snd (env ++ [(a, b)] ++ suf2) env.length (a, b) hAt
      simp only [instantiateHoExpr, hFst, hSnd, and_self]

private theorem antiUnifyHoAux_sound :
    ∀ (e1 e2 : HoSkillExpr) (env env' : List (Nat × Nat)) (tmpl : HoSkillExpr),
      antiUnifyHoAux env e1 e2 = some (tmpl, env') →
      (∃ suf, env' = env ++ suf) ∧
      (∀ suf2,
        instantiateHoExpr ((env' ++ suf2).map Prod.fst) tmpl = some e1 ∧
        instantiateHoExpr ((env' ++ suf2).map Prod.snd) tmpl = some e2)
  | .atom a, .atom b, env, env', tmpl, h => by
    simp only [antiUnifyHoAux] at h
    injection h with hPair
    have hT : (antiUnifyHoStep env a b).1 = tmpl := congrArg Prod.fst hPair
    have hE : (antiUnifyHoStep env a b).2 = env' := congrArg Prod.snd hPair
    subst hT
    subst hE
    exact antiUnifyHoStep_sound env a b
  | .seq p1 q1, .seq p2 q2, env, env', tmpl, h => by
    simp only [antiUnifyHoAux] at h
    cases hP : antiUnifyHoAux env p1 p2 with
    | none =>
      rw [hP] at h
      cases h
    | some r1 =>
      rcases r1 with ⟨pTmpl, env1⟩
      rw [hP] at h
      dsimp only at h
      cases hQ : antiUnifyHoAux env1 q1 q2 with
      | none =>
        rw [hQ] at h
        cases h
      | some r2 =>
        rcases r2 with ⟨qTmpl, env2⟩
        rw [hQ] at h
        dsimp only at h
        injection h with hPair
        have hT : HoSkillExpr.seq pTmpl qTmpl = tmpl := congrArg Prod.fst hPair
        have hE : env2 = env' := congrArg Prod.snd hPair
        subst hT
        subst hE
        have ihP := antiUnifyHoAux_sound p1 p2 env env1 pTmpl hP
        have ihQ := antiUnifyHoAux_sound q1 q2 env1 env2 qTmpl hQ
        rcases ihP.1 with ⟨suf1, hEnv1⟩
        rcases ihQ.1 with ⟨suf2, hEnv2⟩
        refine ⟨⟨suf1 ++ suf2, by rw [hEnv2, hEnv1, List.append_assoc]⟩, ?_⟩
        intro suf3
        have hInstP := ihP.2 (suf2 ++ suf3)
        have hInstQ := ihQ.2 suf3
        have hRw : env1 ++ (suf2 ++ suf3) = env2 ++ suf3 := by
          rw [hEnv2, List.append_assoc]
        rw [hRw] at hInstP
        simp only [instantiateHoExpr, hInstP.1, hInstP.2, hInstQ.1, hInstQ.2, and_self]
  | .ifObs w1 t1 f1, .ifObs w2 t2 f2, env, env', tmpl, h => by
    simp only [antiUnifyHoAux] at h
    by_cases hW : w1 = w2
    · simp only [hW, ↓reduceIte] at h
      subst hW
      cases hT : antiUnifyHoAux env t1 t2 with
      | none =>
        rw [hT] at h
        cases h
      | some r1 =>
        rcases r1 with ⟨tTmpl, env1⟩
        rw [hT] at h
        dsimp only at h
        cases hF : antiUnifyHoAux env1 f1 f2 with
        | none =>
          rw [hF] at h
          cases h
        | some r2 =>
          rcases r2 with ⟨fTmpl, env2⟩
          rw [hF] at h
          dsimp only at h
          injection h with hPair
          have hTm : HoSkillExpr.ifObs w1 tTmpl fTmpl = tmpl := congrArg Prod.fst hPair
          have hE : env2 = env' := congrArg Prod.snd hPair
          subst hTm
          subst hE
          have ihT := antiUnifyHoAux_sound t1 t2 env env1 tTmpl hT
          have ihF := antiUnifyHoAux_sound f1 f2 env1 env2 fTmpl hF
          rcases ihT.1 with ⟨suf1, hEnv1⟩
          rcases ihF.1 with ⟨suf2, hEnv2⟩
          refine ⟨⟨suf1 ++ suf2, by rw [hEnv2, hEnv1, List.append_assoc]⟩, ?_⟩
          intro suf3
          have hInstT := ihT.2 (suf2 ++ suf3)
          have hInstF := ihF.2 suf3
          have hRw : env1 ++ (suf2 ++ suf3) = env2 ++ suf3 := by
            rw [hEnv2, List.append_assoc]
          rw [hRw] at hInstT
          simp only [instantiateHoExpr, hInstT.1, hInstT.2, hInstF.1, hInstF.2, and_self]
    · simp only [hW, ↓reduceIte] at h
      cases h
  | .whileFuel g1 fl1 b1, .whileFuel g2 fl2 b2, env, env', tmpl, h => by
    simp only [antiUnifyHoAux] at h
    by_cases hGF : g1 = g2 ∧ fl1 = fl2
    · simp only [hGF, and_self, ↓reduceIte] at h
      rcases hGF with ⟨rfl, rfl⟩
      cases hB : antiUnifyHoAux env b1 b2 with
      | none =>
        rw [hB] at h
        cases h
      | some r1 =>
        rcases r1 with ⟨bTmpl, env1⟩
        rw [hB] at h
        injection h with hPair
        have hTm : HoSkillExpr.whileFuel g1 fl1 bTmpl = tmpl := congrArg Prod.fst hPair
        have hE : env1 = env' := congrArg Prod.snd hPair
        subst hTm
        subst hE
        have ihB := antiUnifyHoAux_sound b1 b2 env env1 bTmpl hB
        refine ⟨ihB.1, ?_⟩
        intro suf2
        have hInstB := ihB.2 suf2
        simp only [instantiateHoExpr, hInstB.1, hInstB.2, and_self]
    · simp only [hGF, ↓reduceIte] at h
      cases h
  | .call i1 a1, .call i2 a2, env, env', tmpl, h => by
    simp only [antiUnifyHoAux] at h
    by_cases hIA : i1 = i2 ∧ a1 = a2
    · simp only [hIA, and_self, ↓reduceIte] at h
      rcases hIA with ⟨rfl, rfl⟩
      injection h with hPair
      have hTm : HoSkillExpr.call i1 a1 = tmpl := congrArg Prod.fst hPair
      have hE : env = env' := congrArg Prod.snd hPair
      subst hTm
      subst hE
      refine ⟨⟨[], by simp⟩, ?_⟩
      intro suf2
      exact ⟨rfl, rfl⟩
    · simp only [hIA, ↓reduceIte] at h
      cases h
  | .atom _, .seq _ _, _, _, _, h => by cases h
  | .atom _, .param _, _, _, _, h => by cases h
  | .atom _, .ifObs _ _ _, _, _, _, h => by cases h
  | .atom _, .whileFuel _ _ _, _, _, _, h => by cases h
  | .atom _, .call _ _, _, _, _, h => by cases h
  | .seq _ _, .atom _, _, _, _, h => by cases h
  | .seq _ _, .param _, _, _, _, h => by cases h
  | .seq _ _, .ifObs _ _ _, _, _, _, h => by cases h
  | .seq _ _, .whileFuel _ _ _, _, _, _, h => by cases h
  | .seq _ _, .call _ _, _, _, _, h => by cases h
  | .param _, _, _, _, _, h => by cases h
  | .ifObs _ _ _, .atom _, _, _, _, h => by cases h
  | .ifObs _ _ _, .seq _ _, _, _, _, h => by cases h
  | .ifObs _ _ _, .param _, _, _, _, h => by cases h
  | .ifObs _ _ _, .whileFuel _ _ _, _, _, _, h => by cases h
  | .ifObs _ _ _, .call _ _, _, _, _, h => by cases h
  | .whileFuel _ _ _, .atom _, _, _, _, h => by cases h
  | .whileFuel _ _ _, .seq _ _, _, _, _, h => by cases h
  | .whileFuel _ _ _, .param _, _, _, _, h => by cases h
  | .whileFuel _ _ _, .ifObs _ _ _, _, _, _, h => by cases h
  | .whileFuel _ _ _, .call _ _, _, _, _, h => by cases h
  | .call _ _, .atom _, _, _, _, h => by cases h
  | .call _ _, .seq _ _, _, _, _, h => by cases h
  | .call _ _, .param _, _, _, _, h => by cases h
  | .call _ _, .ifObs _ _ _, _, _, _, h => by cases h
  | .call _ _, .whileFuel _ _ _, _, _, _, h => by cases h

private theorem antiUnifyHoExpr_sound (e1 e2 tmpl : HoSkillExpr) (args1 args2 : List Nat)
    (hAu : antiUnifyHoExpr e1 e2 = some (tmpl, args1, args2)) :
    instantiateHoExpr args1 tmpl = some e1 ∧ instantiateHoExpr args2 tmpl = some e2 := by
  unfold antiUnifyHoExpr at hAu
  cases hAux : antiUnifyHoAux [] e1 e2 with
  | none =>
    rw [hAux] at hAu
    cases hAu
  | some res =>
    rcases res with ⟨t, env⟩
    rw [hAux] at hAu
    injection hAu with hTuple
    have hT : t = tmpl := congrArg Prod.fst hTuple
    have hRest : (env.map Prod.fst, env.map Prod.snd) = (args1, args2) := congrArg Prod.snd hTuple
    have hA1 : env.map Prod.fst = args1 := congrArg Prod.fst hRest
    have hA2 : env.map Prod.snd = args2 := congrArg Prod.snd hRest
    subst hT
    subst hA1
    subst hA2
    have hSnd := (antiUnifyHoAux_sound e1 e2 [] env t hAux).2 []
    simp only [List.append_nil] at hSnd
    exact hSnd

private theorem execWhileFuel_congr_ho {S : Type} (obs : S → Bool)
    (f1 f2 : S → Option (S × List Nat)) (hEq : ∀ s, f1 s = f2 s) (guardObs : Bool) :
    ∀ (fuel : Nat) (s : S),
      execWhileFuel obs f1 guardObs fuel s = execWhileFuel obs f2 guardObs fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
    unfold execWhileFuel
    split
    · rw [hEq s]
      cases f2 s with
      | none => rfl
      | some p =>
        rcases p with ⟨s1, tr1⟩
        dsimp only
        rw [execWhileFuel_congr_ho obs f1 f2 hEq guardObs fuel s1]
    · rfl

private theorem execHoSkillAux_instantiate_eq {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (args ambientArgs : List Nat) (recCall : Nat → List Nat → S → Option (S × List Nat)) :
    ∀ (tmpl e : HoSkillExpr) (s : S),
      instantiateHoExpr args tmpl = some e →
      execHoSkillAux G obs args recCall tmpl s = execHoSkillAux G obs ambientArgs recCall e s
  | .atom a, e, s, hInst => by
    simp only [instantiateHoExpr] at hInst
    injection hInst with hE
    subst hE
    rfl
  | .param slot, e, s, hInst => by
    simp only [instantiateHoExpr] at hInst
    cases hArg : args[slot]? with
    | none =>
      rw [hArg] at hInst
      cases hInst
    | some a =>
      rw [hArg] at hInst
      injection hInst with hE
      subst hE
      simp only [execHoSkillAux, hArg]
  | .seq p q, e, s, hInst => by
    simp only [instantiateHoExpr] at hInst
    cases hP : instantiateHoExpr args p with
    | none =>
      rw [hP] at hInst
      cases hInst
    | some p' =>
      rw [hP] at hInst
      cases hQ : instantiateHoExpr args q with
      | none =>
        rw [hQ] at hInst
        cases hInst
      | some q' =>
        rw [hQ] at hInst
        injection hInst with hE
        subst hE
        simp only [execHoSkillAux]
        rw [execHoSkillAux_instantiate_eq G obs args ambientArgs recCall p p' s hP]
        cases execHoSkillAux G obs ambientArgs recCall p' s with
        | none => rfl
        | some res1 =>
          rcases res1 with ⟨s1, tr1⟩
          dsimp only
          rw [execHoSkillAux_instantiate_eq G obs args ambientArgs recCall q q' s1 hQ]
  | .ifObs wantObs t f, e, s, hInst => by
    simp only [instantiateHoExpr] at hInst
    cases hT : instantiateHoExpr args t with
    | none =>
      rw [hT] at hInst
      cases hInst
    | some t' =>
      rw [hT] at hInst
      cases hF : instantiateHoExpr args f with
      | none =>
        rw [hF] at hInst
        cases hInst
      | some f' =>
        rw [hF] at hInst
        injection hInst with hE
        subst hE
        simp only [execHoSkillAux]
        split
        · exact execHoSkillAux_instantiate_eq G obs args ambientArgs recCall t t' s hT
        · exact execHoSkillAux_instantiate_eq G obs args ambientArgs recCall f f' s hF
  | .whileFuel guardObs fuel b, e, s, hInst => by
    simp only [instantiateHoExpr] at hInst
    cases hB : instantiateHoExpr args b with
    | none =>
      rw [hB] at hInst
      cases hInst
    | some b' =>
      rw [hB] at hInst
      injection hInst with hE
      subst hE
      simp only [execHoSkillAux]
      exact execWhileFuel_congr_ho obs
        (execHoSkillAux G obs args recCall b)
        (execHoSkillAux G obs ambientArgs recCall b')
        (fun s' => execHoSkillAux_instantiate_eq G obs args ambientArgs recCall b b' s' hB)
        guardObs fuel s
  | .call idx callArgs, e, s, hInst => by
    simp only [instantiateHoExpr] at hInst
    injection hInst with hE
    subst hE
    rfl

private theorem execHoSkill_instantiate_eq {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (lib : List HoSkillExpr) (args ambientArgs : List Nat) (depth : Nat)
    (tmpl e : HoSkillExpr) (s : S)
    (hInst : instantiateHoExpr args tmpl = some e) :
    execHoSkill G obs lib args depth tmpl s = execHoSkill G obs lib ambientArgs depth e s := by
  cases depth with
  | zero =>
    exact execHoSkillAux_instantiate_eq G obs args ambientArgs (fun _ _ _ => none) tmpl e s hInst
  | succ d =>
    exact execHoSkillAux_instantiate_eq G obs args ambientArgs
      (fun idx callArgs s' =>
        match lib[idx]? with
        | none => none
        | some body => execHoSkill G obs lib callArgs d body s')
      tmpl e s hInst

/-!
### Concrete Co-Varying Branching + Looping Family Witness (`m ≥ 3`) & Encoded MDL Compression
-/

/-- Concrete branching + looping family graph on `Fin 7` with alphabet `0 .. m + 2`:
    - Start mode A (state `0`): `prepare (m)` -> `1` (`obs = true`) -> `loopStep (m+1)` -> `2`
      (`obs = true`) -> `loopStep (m+1)` -> `3` (`obs = false`) -> `target.val` -> `4` ->
      `finish (m+2)` -> `5` (goal).
    - Start mode B (state `6`): `prepare (m)` -> `3` (`obs = false`) -> `target.val` -> `4` ->
      `finish (m+2)` -> `5` (goal). -/
def hoFamilyGraph (m : Nat) (target : Fin m) : DetGraph (Fin 7) Nat where
  next s a :=
    match s.val with
    | 0 => if a = m then some ⟨1, by decide⟩ else none
    | 1 => if a = m + 1 then some ⟨2, by decide⟩ else none
    | 2 => if a = m + 1 then some ⟨3, by decide⟩ else none
    | 3 => if a = target.val then some ⟨4, by decide⟩ else none
    | 4 => if a = m + 2 then some ⟨5, by decide⟩ else none
    | 6 => if a = m then some ⟨3, by decide⟩ else none
    | _ => none
  cost _ _ := 1

/-- Live observation testing whether the loop-cleaning stage is active (`s = 1` or `s = 2`). -/
def hoFamilyObs (s : Fin 7) : Bool :=
  match s.val with
  | 1 => true
  | 2 => true
  | _ => false

/-- Branching + looping family problem starting at `start` (`0` for loop mode, `6` for fast mode)
    with goal state `5`. -/
def hoFamilyWorld (m : Nat) (target : Fin m) (start : Fin 7) : DetProblem (Fin 7) Nat where
  graph := hoFamilyGraph m target
  current := start
  desired s := decide (s.val = 5)

/-- Concrete target-specific branching + looping program where `.atom target.val` appears TWICE
    (once after the `whileFuel` loop inside `thenBr` and once inside `elseBr`). -/
def hoFamilyProgram (m : Nat) (target : Fin m) : HoSkillExpr :=
  .seq (.atom m)
    (.ifObs true
      (.seq (.whileFuel true 2 (.atom (m + 1))) (.seq (.atom target.val) (.atom (m + 2))))
      (.seq (.atom target.val) (.atom (m + 2))))

/-- Parameterized branching + looping template synthesized automatically by `antiUnifyHoExpr`
    with co-varying `.param 0` shared across both `ifObs` branches. -/
def hoFamilyTemplate (m : Nat) : HoSkillExpr :=
  .seq (.atom m)
    (.ifObs true
      (.seq (.whileFuel true 2 (.atom (m + 1))) (.seq (.param 0) (.atom (m + 2))))
      (.seq (.param 0) (.atom (m + 2))))

/-- Expected 5-step trace from loop-mode start state `0`. -/
def hoFamilyTraceLoop (m : Nat) (target : Fin m) : List Nat :=
  [m, m + 1, m + 1, target.val, m + 2]

/-- Expected 3-step trace from fast-mode start state `6`. -/
def hoFamilyTraceFast (m : Nat) (target : Fin m) : List Nat :=
  [m, target.val, m + 2]

private theorem antiUnifyHoExpr_hoFamilyProgram (m : Nat) (t0 t1 : Fin m) (hNe : t0 ≠ t1) :
    antiUnifyHoExpr (hoFamilyProgram m t0) (hoFamilyProgram m t1) =
      some (hoFamilyTemplate m, [t0.val], [t1.val]) := by
  have hValNe : t0.val ≠ t1.val := fun h => hNe (Fin.ext h)
  unfold antiUnifyHoExpr hoFamilyProgram hoFamilyTemplate
  simp only [antiUnifyHoAux, antiUnifyHoStep, findPairSlot, ↓reduceIte, hValNe,
    List.nil_append, List.length_nil, List.map_cons, List.map_nil, and_self]

private theorem instantiateHoExpr_hoFamilyTemplate (m : Nat) (target : Fin m) :
    instantiateHoExpr [target.val] (hoFamilyTemplate m) = some (hoFamilyProgram m target) := by
  rfl

private theorem hoFamilyTemplate_solves_loop (m : Nat) (target : Fin m)
    (ambientArgs : List Nat) :
    execHoSkill (hoFamilyGraph m target) hoFamilyObs [hoFamilyTemplate m] ambientArgs 1
      (.call 0 [target.val]) ⟨0, by decide⟩ =
      some (⟨5, by decide⟩, hoFamilyTraceLoop m target) := by
  simp only [execHoSkill, execHoSkillAux, execWhileFuel, hoFamilyTemplate, hoFamilyGraph,
    hoFamilyObs, hoFamilyTraceLoop, List.getElem?_cons_zero, ↓reduceIte,
    List.cons_append, List.nil_append]

private theorem hoFamilyTemplate_solves_fast (m : Nat) (target : Fin m)
    (ambientArgs : List Nat) :
    execHoSkill (hoFamilyGraph m target) hoFamilyObs [hoFamilyTemplate m] ambientArgs 1
      (.call 0 [target.val]) ⟨6, by decide⟩ =
      some (⟨5, by decide⟩, hoFamilyTraceFast m target) := by
  simp only [execHoSkill, execHoSkillAux, hoFamilyTemplate, hoFamilyGraph,
    hoFamilyObs, hoFamilyTraceFast, List.getElem?_cons_zero, ↓reduceIte,
    List.cons_append, List.nil_append, Bool.false_eq_true]

private theorem hoFamilyProgram_distinct_fails_loop (m : Nat) (t1 t2 : Fin m) (hNe : t1 ≠ t2) :
    execHoSkill (hoFamilyGraph m t2) hoFamilyObs [] [] 0
      (hoFamilyProgram m t1) ⟨0, by decide⟩ = none := by
  have hValNe : t1.val ≠ t2.val := fun h => hNe (Fin.ext h)
  simp only [execHoSkill, execHoSkillAux, execWhileFuel, hoFamilyProgram, hoFamilyGraph,
    hoFamilyObs, ↓reduceIte, hValNe]

private theorem lt_two_pow_natBitWidth_ho (n k : Nat) (hn : 2 ≤ n) (hk : k < n) :
    k < 2 ^ natBitWidth n := by
  unfold natBitWidth
  have hNot : ¬ n ≤ 1 := by omega
  simp only [hNot, ↓reduceIte]
  have hNe : n - 1 ≠ 0 := by omega
  have hLt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
    (Nat.log2_lt hNe).1 (Nat.lt_succ_self (Nat.log2 (n - 1)))
  omega

private theorem hoFamilyTemplate_wellFormed (m actionBits : Nat)
    (hAct : natBitWidth (m + 3) ≤ actionBits) :
    WellFormedHoExpr actionBits (hoFamilyTemplate m) := by
  have hPow : 2 ^ natBitWidth (m + 3) ≤ 2 ^ actionBits := Nat.pow_le_pow_right (by omega) hAct
  have hM : m < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth_ho (m + 3) m (by omega) (by omega)) hPow
  have hM1 : m + 1 < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth_ho (m + 3) (m + 1) (by omega) (by omega)) hPow
  have hM2 : m + 2 < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth_ho (m + 3) (m + 2) (by omega) (by omega)) hPow
  exact ⟨hM, ⟨hM1, trivial, hM2⟩, ⟨trivial, hM2⟩⟩

private theorem hoFamilyCall_wellFormed (m actionBits : Nat) (target : Fin m)
    (hAct : natBitWidth (m + 3) ≤ actionBits) :
    WellFormedHoExpr actionBits (.call 0 [target.val]) := by
  have hPow : 2 ^ natBitWidth (m + 3) ≤ 2 ^ actionBits := Nat.pow_le_pow_right (by omega) hAct
  have hT : target.val < 2 ^ actionBits :=
    Nat.lt_of_lt_of_le (lt_two_pow_natBitWidth_ho (m + 3) target.val (by omega) (by omega)) hPow
  intro a ha
  simp only [List.mem_singleton] at ha
  rw [ha]
  exact hT

private theorem hoFamilyTemplate_encoded_beats_flat (m actionBits : Nat) (target : Fin m)
    (hm : 3 ≤ m) :
    (encodeHoLibrary actionBits [hoFamilyTemplate m]).length +
        m * (encodeHoSkill actionBits (.call 0 [target.val])).length <
      m * (encodeHoSkill actionBits (hoFamilyProgram m target)).length := by
  rw [encodeHoLibrary_length, encodeHoSkill_length, encodeHoSkill_length]
  have hG0 : eliasGammaBits 0 = 1 := rfl
  have hG1 : eliasGammaBits 1 = 3 := rfl
  have hG2 : eliasGammaBits 2 = 3 := rfl
  have hLib : hoLibBits actionBits [hoFamilyTemplate m] = 37 + 4 * actionBits := by
    simp only [hoLibBits, hoFamilyTemplate, hoSkillBits, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hG0, hG2]
    omega
  have hCall : hoSkillBits actionBits (.call 0 [target.val]) = 7 + actionBits := by
    simp only [hoSkillBits, List.length_cons, List.length_nil, hG0, hG1]
    omega
  have hFlat : hoSkillBits actionBits (hoFamilyProgram m target) = 31 + 6 * actionBits := by
    simp only [hoFamilyProgram, hoSkillBits, hG2]
    omega
  rw [hLib, hCall, hFlat]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hLhs : (r + 3) * (7 + actionBits) = 7 * r + r * actionBits + 21 + 3 * actionBits := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hRhs : (r + 3) * (31 + 6 * actionBits) =
      31 * r + 6 * (r * actionBits) + 93 + 18 * actionBits := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hAssoc : r * (6 * actionBits) = 6 * (r * actionBits) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r 6, Nat.mul_assoc]
    omega
  omega

/-!
## 4. Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8)
-/

/-- Five-symbol weighted action alphabet for the valley-crossing rewrite monoid:
    - `.a`, `.b`: slow steps (`+1 mod 6`, cost `3` each),
    - `.p`: high-cost expansion pivot (`+3 mod 6`, cost `5`),
    - `.q`: high-cost expansion unpivot (`+5 mod 6`, cost `5`),
    - `.s`: fused shortcut (`+2 mod 6`, cost `2`, globally optimal). -/
inductive ValleySym : Type where
  | a
  | b
  | p
  | q
  | s
  deriving DecidableEq

/-- A program word in the valley-crossing action monoid. -/
abbrev ValleyWord : Type := List ValleySym

/-- Execution cost of each primitive symbol (`a=3, b=3, p=5, q=5, s=2`). -/
def valleySymCost : ValleySym → Nat
  | .a => 3
  | .b => 3
  | .p => 5
  | .q => 5
  | .s => 2

/-- Additive execution cost of a `ValleyWord`. -/
def valleyWordCost : ValleyWord → Nat
  | [] => 0
  | sym :: rest => valleySymCost sym + valleyWordCost rest

/-- Deterministic 6-state cyclic transition graph giving exact operational semantics to every
    `ValleySym` (`+1`, `+1`, `+3`, `+5`, `+2` mod 6) with weights equal to `valleySymCost`. -/
def valleyGraph : DetGraph (Fin 6) ValleySym where
  next st sym :=
    let delta :=
      match sym with
      | .a => 1
      | .b => 1
      | .p => 3
      | .q => 5
      | .s => 2
    some ⟨(st.val + delta) % 6, Nat.mod_lt _ (by decide)⟩
  cost _ sym := valleySymCost sym

/-- Starting word `[.a, .b]` with execution cost `6` and net displacement `+2 mod 6`. -/
def valleyStartWord : ValleyWord := [.a, .b]

/-- Intermediate peak word `[.p, .q]` with strictly higher execution cost `10 > 6` and exact
    same displacement `+2 mod 6`. -/
def valleyPeakWord : ValleyWord := [.p, .q]

/-- Target shortcut word `[.s]` with strictly lower execution cost `2 < 6` and exact same
    displacement `+2 mod 6`. -/
def valleyShortcutWord : ValleyWord := [.s]

/-- Bidirectional semantic-preserving equational rewrite rules for the valley-crossing monoid:
    1. `[.a, .b] ↔ [.p, .q]` (cost `6 ↔ 10`, valley-crossing lift),
    2. `[.p, .q] ↔ [.s]` (cost `10 ↔ 2`, fused shortcut collapse),
    3. `[.a, .b] ↔ [.b, .a]` (cost `6 ↔ 6`, flat-cost commutativity decoy). -/
def valleyRulePairs : List (ValleyWord × ValleyWord) :=
  [ ([.a, .b], [.p, .q]),
    ([.p, .q], [.a, .b]),
    ([.p, .q], [.s]),
    ([.s], [.p, .q]),
    ([.a, .b], [.b, .a]),
    ([.b, .a], [.a, .b]) ]

/-- Contextual single-step rewrite relation: `u` rewrites to `v` by replacing some contiguous
    subword `lhs` with `rhs` for `(lhs, rhs) ∈ valleyRulePairs`. -/
def valleyRewriteStep (u v : ValleyWord) : Prop :=
  ∃ pre lhs rhs post,
    (lhs, rhs) ∈ valleyRulePairs ∧
    u = pre ++ lhs ++ post ∧
    v = pre ++ rhs ++ post

/-- Multi-step reachability under a strict peak execution-cost ceiling `peakBound`:
    every visited word along the rewrite path has `valleyWordCost ≤ peakBound`. -/
inductive valleyReachableWithinPeak (peakBound : Nat) : ValleyWord → ValleyWord → Prop where
  | refl (w : ValleyWord) (hCost : valleyWordCost w ≤ peakBound) :
      valleyReachableWithinPeak peakBound w w
  | step {u v w : ValleyWord}
      (hStep : valleyRewriteStep u v)
      (hCostU : valleyWordCost u ≤ peakBound)
      (hCostV : valleyWordCost v ≤ peakBound)
      (hRest : valleyReachableWithinPeak peakBound v w) :
      valleyReachableWithinPeak peakBound u w

/-- Multi-step reachability restricted to greedy monotone-cost descent
    (`valleyWordCost next ≤ valleyWordCost cur` at every step). -/
inductive valleyMonotoneReachable : ValleyWord → ValleyWord → Prop where
  | refl (w : ValleyWord) : valleyMonotoneReachable w w
  | step {u v w : ValleyWord}
      (hStep : valleyRewriteStep u v)
      (hLe : valleyWordCost v ≤ valleyWordCost u)
      (hRest : valleyMonotoneReachable v w) :
      valleyMonotoneReachable u w

/-- Unrestricted multi-step rewrite path `path` from `u` to `w` (recording every intermediate
    word visited along the derivation). -/
inductive valleyRewritePath : ValleyWord → ValleyWord → List ValleyWord → Prop where
  | single (w : ValleyWord) : valleyRewritePath w w [w]
  | cons {u v w : ValleyWord} {tail : List ValleyWord}
      (hStep : valleyRewriteStep u v)
      (hTail : valleyRewritePath v w tail) :
      valleyRewritePath u w (u :: tail)

/-- Executable contextual rule application returning all words obtained by replacing one
    occurrence of `lhs` with `rhs` inside `w`. -/
def applyRuleAtPrefix (lhs rhs : ValleyWord) : ValleyWord → List ValleyWord
  | [] =>
    if lhs = [] then [rhs] else []
  | w@(x :: xs) =>
    let here :=
      if lhs = w.take lhs.length then
        [rhs ++ w.drop lhs.length]
      else
        []
    here ++ (applyRuleAtPrefix lhs rhs xs).map (x :: ·)

/-- Executable 1-step contextual neighbor generator for `valleyRulePairs`. -/
def valleyNeighbors (w : ValleyWord) : List ValleyWord :=
  (valleyRulePairs.map (fun r => applyRuleAtPrefix r.1 r.2 w)).flatten

/-- One round of bounded-peak E-graph saturation: expands every word in `frontier` via
    `valleyNeighbors` and retains only neighbors whose execution cost is `≤ peakBound`. -/
def valleyPeakStep (peakBound : Nat) (frontier : List ValleyWord) : List ValleyWord :=
  let expanded := (frontier.map valleyNeighbors).flatten
  frontier ++ expanded.filter (fun v => decide (valleyWordCost v ≤ peakBound))

/-- Bounded-peak E-graph saturation for `rounds` iterations starting from `frontier`. -/
def valleyPeakExpand (peakBound : Nat) : Nat → List ValleyWord → List ValleyWord
  | 0, frontier => frontier
  | rounds + 1, frontier => valleyPeakExpand peakBound rounds (valleyPeakStep peakBound frontier)

/-- Deterministic minimum-cost extraction from a candidate list, seeded with accumulator `best`. -/
def extractMinCostWord (best : ValleyWord) : List ValleyWord → ValleyWord
  | [] => best
  | w :: rest =>
    if valleyWordCost w < valleyWordCost best then
      extractMinCostWord w rest
    else
      extractMinCostWord best rest

/-- Bounded-peak certified E-graph discovery: saturates from `[start]` within peak-cost ceiling
    `peakBound` for `rounds` rounds, then extracts the minimum-cost equivalent word. -/
def valleyPeakSearch (peakBound rounds : Nat) (start : ValleyWord) : ValleyWord :=
  extractMinCostWord start (valleyPeakExpand peakBound rounds [start])

private theorem fin6_cases (P : Fin 6 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) :
    ∀ st : Fin 6, P st
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

private theorem valleyWordCost_eq_detExecCost :
    ∀ (w : ValleyWord) (st : Fin 6),
      detExecCost valleyGraph st w = valleyWordCost w
  | [], _ => rfl
  | sym :: rest, st => by
    unfold detExecCost valleyWordCost
    have hCost : valleyGraph.cost st sym = valleySymCost sym := rfl
    cases hNext : valleyGraph.next st sym with
    | none => cases hNext
    | some st' =>
      dsimp only
      rw [hCost, valleyWordCost_eq_detExecCost rest st']

private theorem valleyRulePairs_preserves_exec (lhs rhs : ValleyWord)
    (hMem : (lhs, rhs) ∈ valleyRulePairs) (st : Fin 6) :
    execActions valleyGraph st lhs = execActions valleyGraph st rhs := by
  simp only [valleyRulePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
  rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact fin6_cases (fun s => execActions valleyGraph s _ = execActions valleyGraph s _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st

private theorem valleyRewriteStep_preserves_exec (u v : ValleyWord)
    (hStep : valleyRewriteStep u v) (st : Fin 6) :
    execActions valleyGraph st u = execActions valleyGraph st v := by
  rcases hStep with ⟨pre, lhs, rhs, post, hRule, rfl, rfl⟩
  rw [execActions_append_ho, execActions_append_ho]
  rw [execActions_append_ho, execActions_append_ho]
  cases hPre : execActions valleyGraph st pre with
  | none => rfl
  | some s1 =>
    simp only
    rw [valleyRulePairs_preserves_exec lhs rhs hRule s1]

private theorem valleyRule_lhs_len_ge_one (lhs rhs : ValleyWord)
    (hMem : (lhs, rhs) ∈ valleyRulePairs) :
    1 ≤ lhs.length := by
  simp only [valleyRulePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
  rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

private theorem split_len2 (s1 s2 : ValleySym) (pre lhs post : ValleyWord)
    (hLhs : 1 ≤ lhs.length) (hEq : [s1, s2] = pre ++ lhs ++ post) :
    (pre = [] ∧ lhs = [s1, s2] ∧ post = []) ∨
    (pre = [] ∧ lhs = [s1] ∧ post = [s2]) ∨
    (pre = [s1] ∧ lhs = [s2] ∧ post = []) := by
  cases pre with
  | nil =>
    simp only [List.nil_append] at hEq
    cases lhs with
    | nil => simp at hLhs
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hEq
        injection hEq with hX hPost
        subst hX
        subst hPost
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hEq
          injection hEq with hX hRest
          injection hRest with hY hPost
          subst hX
          subst hY
          subst hPost
          exact Or.inl ⟨rfl, rfl, rfl⟩
        | cons z zs =>
          have hLen := congrArg List.length hEq
          simp only [List.length_append, List.length_cons, List.length_nil] at hLen
          omega
  | cons hd tl =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hEq
      injection hEq with hHd hRest
      cases lhs with
      | nil => simp at hLhs
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hRest
          injection hRest with hX hPost
          subst hHd
          subst hX
          subst hPost
          exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        | cons y ys =>
          have hLen := congrArg List.length hRest
          simp only [List.length_append, List.length_cons, List.length_nil] at hLen
          omega
    | cons hd2 tl2 =>
      have hLen := congrArg List.length hEq
      simp only [List.length_append, List.length_cons, List.length_nil] at hLen
      omega

/-- Closed two-word trap `{[.a, .b], [.b, .a]}` of constant execution cost `6`. -/
def InValleyTrap (w : ValleyWord) : Prop :=
  w = [.a, .b] ∨ w = [.b, .a]

private theorem valleyTrap_step_cases (u v : ValleyWord)
    (hTrap : InValleyTrap u) (hStep : valleyRewriteStep u v) :
    InValleyTrap v ∨ v = [.p, .q] := by
  rcases hStep with ⟨pre, lhs, rhs, post, hRule, hU, hV⟩
  have hLhsLen : 1 ≤ lhs.length := valleyRule_lhs_len_ge_one lhs rhs hRule
  simp only [valleyRulePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRule
  rcases hTrap with rfl | rfl
  · rcases split_len2 .a .b pre lhs post hLhsLen hU with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases hRule with ⟨_, rfl⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, rfl⟩ | ⟨hBad, _⟩
      · exact Or.inr (by simp [hV])
      · cases hBad
      · cases hBad
      · cases hBad
      · exact Or.inl (Or.inr (by simp [hV]))
      · cases hBad
    · rcases hRule with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ <;>
        cases hBad
    · rcases hRule with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ <;>
        cases hBad
  · rcases split_len2 .b .a pre lhs post hLhsLen hU with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases hRule with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, rfl⟩
      · cases hBad
      · cases hBad
      · cases hBad
      · cases hBad
      · cases hBad
      · exact Or.inl (Or.inl (by simp [hV]))
    · rcases hRule with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ <;>
        cases hBad
    · rcases hRule with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ <;>
        cases hBad

private theorem valleyTrap_cost_six (w : ValleyWord) (hTrap : InValleyTrap w) :
    valleyWordCost w = 6 := by
  rcases hTrap with rfl | rfl <;> rfl

private theorem valleyTrap_ne_shortcut (w : ValleyWord) (hTrap : InValleyTrap w) :
    w ≠ valleyShortcutWord := by
  rcases hTrap with rfl | rfl <;> decide

private theorem valleyMonotoneReachable_trapped (u w : ValleyWord)
    (hReach : valleyMonotoneReachable u w) (hTrap : InValleyTrap u) :
    InValleyTrap w := by
  induction hReach with
  | refl _ => exact hTrap
  | step hStep hLe _ ih =>
    have hCases := valleyTrap_step_cases _ _ hTrap hStep
    rcases hCases with hTrapV | rfl
    · exact ih hTrapV
    · have hCostU : valleyWordCost _ = 6 := valleyTrap_cost_six _ hTrap
      rw [hCostU] at hLe
      have hPeakCost : valleyWordCost [.p, .q] = 10 := rfl
      rw [hPeakCost] at hLe
      exact False.elim (by omega)

private theorem valleyReachableWithinPeak_trapped (peakBound : Nat) (hLt : peakBound < 10)
    (u w : ValleyWord) (hReach : valleyReachableWithinPeak peakBound u w)
    (hTrap : InValleyTrap u) :
    InValleyTrap w := by
  induction hReach with
  | refl _ _ => exact hTrap
  | step hStep _ hCostV _ ih =>
    have hCases := valleyTrap_step_cases _ _ hTrap hStep
    rcases hCases with hTrapV | rfl
    · exact ih hTrapV
    · have hPeakCost : valleyWordCost [.p, .q] = 10 := rfl
      rw [hPeakCost] at hCostV
      exact False.elim (by omega)

private theorem valleyRewritePath_must_cross_peak (u w : ValleyWord) (path : List ValleyWord)
    (hPath : valleyRewritePath u w path) (hTrapU : InValleyTrap u) (hNotTrapW : ¬ InValleyTrap w) :
    ∃ wPeak, wPeak ∈ path ∧ 10 ≤ valleyWordCost wPeak := by
  induction hPath with
  | single _ => exact False.elim (hNotTrapW hTrapU)
  | cons hStep hTail ih =>
    have hCases := valleyTrap_step_cases _ _ hTrapU hStep
    rcases hCases with hTrapV | rfl
    · rcases ih hTrapV hNotTrapW with ⟨wPeak, hMem, hCost⟩
      exact ⟨wPeak, List.mem_cons_of_mem _ hMem, hCost⟩
    · cases hTail with
      | single =>
        exact ⟨[.p, .q], List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
      | cons _ _ =>
        exact ⟨[.p, .q], List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩

private theorem applyRuleAtPrefix_sound (lhs rhs : ValleyWord) :
    ∀ (w v : ValleyWord),
      v ∈ applyRuleAtPrefix lhs rhs w →
      ∃ pre post, w = pre ++ lhs ++ post ∧ v = pre ++ rhs ++ post
  | [], v, hMem => by
    unfold applyRuleAtPrefix at hMem
    by_cases hLhs : lhs = []
    · simp only [hLhs, ↓reduceIte, List.mem_singleton] at hMem
      subst hLhs
      subst hMem
      exact ⟨[], [], rfl, by simp⟩
    · simp only [hLhs, ↓reduceIte, List.not_mem_nil] at hMem
  | x :: xs, v, hMem => by
    unfold applyRuleAtPrefix at hMem
    simp only [List.mem_append] at hMem
    rcases hMem with hHere | hTail
    · split at hHere
      · rename_i hTake
        simp only [List.mem_singleton] at hHere
        refine ⟨[], (x :: xs).drop lhs.length, ?_, ?_⟩
        · simp only [List.nil_append]
          have hDrop := List.take_append_drop lhs.length (x :: xs)
          rw [← hTake] at hDrop
          exact hDrop.symm
        · simp only [List.nil_append, hHere]
      · cases hHere
    · simp only [List.mem_map] at hTail
      rcases hTail with ⟨v', hMem', rfl⟩
      rcases applyRuleAtPrefix_sound lhs rhs xs v' hMem' with ⟨pre, post, hXs, hV'⟩
      refine ⟨x :: pre, post, ?_, ?_⟩
      · simp only [List.cons_append, hXs]
      · simp only [List.cons_append, hV']

private theorem valleyNeighbors_sound (u v : ValleyWord) (hMem : v ∈ valleyNeighbors u) :
    valleyRewriteStep u v := by
  unfold valleyNeighbors at hMem
  rw [List.mem_flatten] at hMem
  rcases hMem with ⟨bucket, hBucket, hInBucket⟩
  rw [List.mem_map] at hBucket
  rcases hBucket with ⟨rule, hRule, rfl⟩
  rcases applyRuleAtPrefix_sound rule.1 rule.2 u v hInBucket with ⟨pre, post, hU, hV⟩
  exact ⟨pre, rule.1, rule.2, post, hRule, hU, hV⟩

private theorem valleyReachableWithinPeak_trans (peakBound : Nat) {u v w : ValleyWord}
    (h1 : valleyReachableWithinPeak peakBound u v)
    (h2 : valleyReachableWithinPeak peakBound v w) :
    valleyReachableWithinPeak peakBound u w := by
  induction h1 with
  | refl _ _ => exact h2
  | step hStep hCostU hCostV _ ih =>
    exact valleyReachableWithinPeak.step hStep hCostU hCostV (ih h2)

private theorem valleyPeakStep_preserves_invariants (peakBound : Nat) (start : ValleyWord)
    (frontier : List ValleyWord)
    (hInv : ∀ w, w ∈ frontier →
      valleyReachableWithinPeak peakBound start w ∧
      valleyWordCost w ≤ peakBound ∧
      (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st start)) :
    ∀ w, w ∈ valleyPeakStep peakBound frontier →
      valleyReachableWithinPeak peakBound start w ∧
      valleyWordCost w ≤ peakBound ∧
      (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st start) := by
  intro w hMem
  unfold valleyPeakStep at hMem
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hMem
  rcases hMem with hOld | ⟨hExp, hCostW⟩
  · exact hInv w hOld
  · rw [List.mem_flatten] at hExp
    rcases hExp with ⟨nbrs, hNbrs, hWin⟩
    rw [List.mem_map] at hNbrs
    rcases hNbrs with ⟨u, hU, rfl⟩
    have hStep : valleyRewriteStep u w := valleyNeighbors_sound u w hWin
    have hInvU := hInv u hU
    refine ⟨?_, hCostW, ?_⟩
    · exact valleyReachableWithinPeak_trans peakBound hInvU.1
        (valleyReachableWithinPeak.step hStep hInvU.2.1 hCostW
          (valleyReachableWithinPeak.refl w hCostW))
    · intro st
      rw [← valleyRewriteStep_preserves_exec u w hStep st]
      exact hInvU.2.2 st

private theorem valleyPeakExpand_preserves_invariants (peakBound : Nat) (start : ValleyWord) :
    ∀ (rounds : Nat) (frontier : List ValleyWord),
      (∀ w, w ∈ frontier →
        valleyReachableWithinPeak peakBound start w ∧
        valleyWordCost w ≤ peakBound ∧
        (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st start)) →
      ∀ w, w ∈ valleyPeakExpand peakBound rounds frontier →
        valleyReachableWithinPeak peakBound start w ∧
        valleyWordCost w ≤ peakBound ∧
        (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st start)
  | 0, _, hInv => hInv
  | rounds + 1, frontier, hInv =>
    valleyPeakExpand_preserves_invariants peakBound start rounds
      (valleyPeakStep peakBound frontier)
      (valleyPeakStep_preserves_invariants peakBound start frontier hInv)

private theorem extractMinCostWord_props :
    ∀ (xs : List ValleyWord) (best : ValleyWord),
      (extractMinCostWord best xs = best ∨ extractMinCostWord best xs ∈ xs) ∧
      valleyWordCost (extractMinCostWord best xs) ≤ valleyWordCost best ∧
      (∀ w, w ∈ xs → valleyWordCost (extractMinCostWord best xs) ≤ valleyWordCost w)
  | [], best =>
    ⟨Or.inl rfl, Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, best => by
    unfold extractMinCostWord
    by_cases hLt : valleyWordCost x < valleyWordCost best
    · simp only [hLt, ↓reduceIte]
      have ih := extractMinCostWord_props xs x
      refine ⟨?_, by omega, ?_⟩
      · rcases ih.1 with hEq | hIn
        · exact Or.inr (by rw [hEq]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem x hIn)
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hIn
        · exact ih.2.1
        · exact ih.2.2 w hIn
    · simp only [hLt, ↓reduceIte]
      have ih := extractMinCostWord_props xs best
      refine ⟨?_, ih.2.1, ?_⟩
      · rcases ih.1 with hEq | hIn
        · exact Or.inl hEq
        · exact Or.inr (List.mem_cons_of_mem x hIn)
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hIn
        · omega
        · exact ih.2.2 w hIn

private theorem valleyPeakSearch_sound (peakBound rounds : Nat) (start : ValleyWord)
    (hStartCost : valleyWordCost start ≤ peakBound) :
    valleyReachableWithinPeak peakBound start (valleyPeakSearch peakBound rounds start) ∧
    valleyWordCost (valleyPeakSearch peakBound rounds start) ≤ valleyWordCost start ∧
    (∀ st : Fin 6,
      execActions valleyGraph st (valleyPeakSearch peakBound rounds start) =
        execActions valleyGraph st start) := by
  have hBase :
      ∀ w, w ∈ [start] →
        valleyReachableWithinPeak peakBound start w ∧
        valleyWordCost w ≤ peakBound ∧
        (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st start) := by
    intro w hw
    simp only [List.mem_singleton] at hw
    rw [hw]
    exact ⟨valleyReachableWithinPeak.refl start hStartCost, hStartCost, fun _ => rfl⟩
  have hExp := valleyPeakExpand_preserves_invariants peakBound start rounds [start] hBase
  have hExt := extractMinCostWord_props (valleyPeakExpand peakBound rounds [start]) start
  unfold valleyPeakSearch
  rcases hExt.1 with hEq | hMem
  · rw [hEq]
    exact ⟨valleyReachableWithinPeak.refl start hStartCost, Nat.le_refl _, fun _ => rfl⟩
  · have hIn := hExp _ hMem
    exact ⟨hIn.1, hExt.2.1, hIn.2.2⟩

private theorem valleyEquiv_cost_ge_two (w : ValleyWord)
    (hSem : ∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st valleyStartWord) :
    2 ≤ valleyWordCost w := by
  cases w with
  | nil =>
    have h0 := hSem ⟨0, by decide⟩
    cases h0
  | cons sym rest =>
    cases sym <;> simp only [valleyWordCost, valleySymCost] <;> omega

private theorem valleyEquiv_unique_cost_two (w : ValleyWord)
    (hSem : ∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st valleyStartWord)
    (hCost : valleyWordCost w ≤ 2) :
    w = valleyShortcutWord := by
  cases w with
  | nil =>
    have h0 := hSem ⟨0, by decide⟩
    cases h0
  | cons sym rest =>
    cases sym with
    | a => simp only [valleyWordCost, valleySymCost] at hCost; omega
    | b => simp only [valleyWordCost, valleySymCost] at hCost; omega
    | p => simp only [valleyWordCost, valleySymCost] at hCost; omega
    | q => simp only [valleyWordCost, valleySymCost] at hCost; omega
    | s =>
      cases rest with
      | nil => rfl
      | cons sym2 rest2 =>
        cases sym2 <;> simp only [valleyWordCost, valleySymCost] at hCost <;> omega

private theorem mem_valleyPeakExpand_mono (peakBound : Nat) (w : ValleyWord) :
    ∀ (rounds : Nat) (frontier : List ValleyWord),
      w ∈ frontier → w ∈ valleyPeakExpand peakBound rounds frontier
  | 0, _, hMem => hMem
  | rounds + 1, frontier, hMem =>
    mem_valleyPeakExpand_mono peakBound w rounds (valleyPeakStep peakBound frontier)
      (List.mem_append_left _ hMem)

private theorem mem_valleyPeakStep_of_neighbor (peakBound : Nat) (frontier : List ValleyWord)
    (u v : ValleyWord) (hU : u ∈ frontier) (hV : v ∈ valleyNeighbors u)
    (hCost : valleyWordCost v ≤ peakBound) :
    v ∈ valleyPeakStep peakBound frontier := by
  unfold valleyPeakStep
  apply List.mem_append_right
  rw [List.mem_filter]
  refine ⟨?_, decide_eq_true hCost⟩
  rw [List.mem_flatten]
  exact ⟨valleyNeighbors u, List.mem_map_of_mem hU, hV⟩

private theorem valleyPeakSearch_discovers_shortcut (peakBound rounds : Nat)
    (hPeak : 10 ≤ peakBound) (hRounds : 2 ≤ rounds) :
    valleyPeakSearch peakBound rounds valleyStartWord = valleyShortcutWord := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hRounds
  have hStartCost : valleyWordCost valleyStartWord ≤ peakBound := by
    have h6 : valleyWordCost valleyStartWord = 6 := rfl
    omega
  have hPeakIn1 : valleyPeakWord ∈ valleyPeakStep peakBound [valleyStartWord] :=
    mem_valleyPeakStep_of_neighbor peakBound [valleyStartWord] valleyStartWord valleyPeakWord
      List.mem_cons_self (by decide) (by change 10 ≤ peakBound; omega)
  have hShortIn2 :
      valleyShortcutWord ∈ valleyPeakStep peakBound (valleyPeakStep peakBound [valleyStartWord]) :=
    mem_valleyPeakStep_of_neighbor peakBound (valleyPeakStep peakBound [valleyStartWord])
      valleyPeakWord valleyShortcutWord hPeakIn1 (by decide) (by change 2 ≤ peakBound; omega)
  have hShortInAll :
      valleyShortcutWord ∈ valleyPeakExpand peakBound (k + 2) [valleyStartWord] := by
    change valleyShortcutWord ∈
      valleyPeakExpand peakBound k
        (valleyPeakStep peakBound (valleyPeakStep peakBound [valleyStartWord]))
    exact mem_valleyPeakExpand_mono peakBound valleyShortcutWord k _ hShortIn2
  have hExt := extractMinCostWord_props
    (valleyPeakExpand peakBound (k + 2) [valleyStartWord]) valleyStartWord
  have hCostLe2 : valleyWordCost (valleyPeakSearch peakBound (k + 2) valleyStartWord) ≤ 2 := by
    exact hExt.2.2 valleyShortcutWord hShortInAll
  have hSound := valleyPeakSearch_sound peakBound (k + 2) valleyStartWord hStartCost
  exact valleyEquiv_unique_cost_two _ hSound.2.2 hCostLe2

private theorem valleyPeakSearch_fails_below_peak (peakBound rounds : Nat) (hLt : peakBound < 10) :
    valleyPeakSearch peakBound rounds valleyStartWord ≠ valleyShortcutWord ∧
    valleyWordCost (valleyPeakSearch peakBound rounds valleyStartWord) = 6 := by
  have hTrapStep :
      ∀ (frontier : List ValleyWord),
        (∀ w, w ∈ frontier → InValleyTrap w) →
        ∀ w, w ∈ valleyPeakStep peakBound frontier → InValleyTrap w := by
    intro frontier hTr w hMem
    unfold valleyPeakStep at hMem
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hMem
    rcases hMem with hOld | ⟨hExp, hCostW⟩
    · exact hTr w hOld
    · rw [List.mem_flatten] at hExp
      rcases hExp with ⟨nbrs, hNbrs, hWin⟩
      rw [List.mem_map] at hNbrs
      rcases hNbrs with ⟨u, hU, rfl⟩
      have hStep := valleyNeighbors_sound u w hWin
      rcases valleyTrap_step_cases u w (hTr u hU) hStep with hTrapW | rfl
      · exact hTrapW
      · have h10 : valleyWordCost [.p, .q] = 10 := rfl
        rw [h10] at hCostW
        exact False.elim (by omega)
  have hTrapExpand :
      ∀ (r : Nat) (frontier : List ValleyWord),
        (∀ w, w ∈ frontier → InValleyTrap w) →
        ∀ w, w ∈ valleyPeakExpand peakBound r frontier → InValleyTrap w := by
    intro r
    induction r with
    | zero => intro frontier hTr; exact hTr
    | succ r ih =>
      intro frontier hTr
      exact ih (valleyPeakStep peakBound frontier) (hTrapStep frontier hTr)
  have hAllTrap :
      ∀ w, w ∈ valleyPeakExpand peakBound rounds [valleyStartWord] → InValleyTrap w :=
    hTrapExpand rounds [valleyStartWord] (fun w hw => by
      simp only [List.mem_singleton] at hw
      exact Or.inl hw)
  have hExt := extractMinCostWord_props
    (valleyPeakExpand peakBound rounds [valleyStartWord]) valleyStartWord
  have hResTrap : InValleyTrap (valleyPeakSearch peakBound rounds valleyStartWord) := by
    unfold valleyPeakSearch
    rcases hExt.1 with hEq | hMem
    · rw [hEq]
      exact Or.inl rfl
    · exact hAllTrap _ hMem
  exact ⟨valleyTrap_ne_shortcut _ hResTrap, valleyTrap_cost_six _ hResTrap⟩

/-!
## 5. Exact Compute-Split Tradeoff Theorem (Open Problem 8)
-/

/-- Total compute cost when spending `cSat` upfront on E-graph saturation to run `n` repeated
    tasks at reduced per-task cost `cShort`. -/
def egraphSplitCost (cSat n cShort : Nat) : Nat :=
  cSat + n * cShort

/-- Total compute cost when running `n` repeated tasks directly at raw per-task cost `cRaw`. -/
def directOnlyCost (n cRaw : Nat) : Nat :=
  n * cRaw

private theorem compute_split_breakeven_iff (cSat n cRaw cShort : Nat) (hLt : cShort < cRaw) :
    egraphSplitCost cSat n cShort < directOnlyCost n cRaw ↔
      cSat < n * (cRaw - cShort) := by
  unfold egraphSplitCost directOnlyCost
  have hDist : n * (cRaw - cShort) + n * cShort = n * cRaw := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hLt)]
  constructor
  · intro h
    omega
  · intro h
    omega

private theorem compute_split_saturation_wins (cSat n cRaw cShort : Nat)
    (hLt : cShort < cRaw) (hGain : cSat < n * (cRaw - cShort)) :
    ∃ bEgraph bDirect,
      let totalBudget := bEgraph + bDirect
      cSat ≤ bEgraph ∧
      n * cShort ≤ bDirect ∧
      totalBudget < directOnlyCost n cRaw := by
  refine ⟨cSat, n * cShort, Nat.le_refl _, Nat.le_refl _, ?_⟩
  exact (compute_split_breakeven_iff cSat n cRaw cShort hLt).2 hGain

private theorem compute_split_direct_wins_converse (cSat n cRaw cShort : Nat)
    (hLt : cShort < cRaw) (hSmall : n * (cRaw - cShort) < cSat) :
    let totalBudget := directOnlyCost n cRaw
    directOnlyCost n cRaw ≤ totalBudget ∧
    (∀ bEgraph bDirect, bEgraph + bDirect = totalBudget →
      ¬ (cSat ≤ bEgraph ∧ n * cShort ≤ bDirect)) := by
  have hDist : n * (cRaw - cShort) + n * cShort = n * cRaw := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hLt)]
  refine ⟨Nat.le_refl _, ?_⟩
  intro bEgraph bDirect hSum hBoth
  unfold directOnlyCost at hSum
  omega

/-!
## 6. Fail-Closed Negative Control Lemmas
-/

private theorem list_getElem?_none_of_ge_ho {α : Type} :
    ∀ (xs : List α) (idx : Nat), xs.length ≤ idx → xs[idx]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, idx + 1, h => list_getElem?_none_of_ge_ho xs idx (by simp at h; omega)

private theorem execHoSkill_param_oob {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (lib : List HoSkillExpr) (args : List Nat) (depth slot : Nat) (s : S)
    (hGe : args.length ≤ slot) :
    execHoSkill G obs lib args depth (.param slot) s = none := by
  have hNone : args[slot]? = none := list_getElem?_none_of_ge_ho args slot hGe
  cases depth with
  | zero =>
    unfold execHoSkill execHoSkillAux
    rw [hNone]
  | succ _ =>
    unfold execHoSkill execHoSkillAux
    rw [hNone]

private theorem execHoSkill_call_oob {S : Type} (G : DetGraph S Nat) (obs : S → Bool)
    (lib : List HoSkillExpr) (args callArgs : List Nat) (depth idx : Nat) (s : S)
    (hGe : lib.length ≤ idx) :
    execHoSkill G obs lib args depth (.call idx callArgs) s = none := by
  have hNone : lib[idx]? = none := list_getElem?_none_of_ge_ho lib idx hGe
  cases depth with
  | zero => rfl
  | succ _ =>
    unfold execHoSkill execHoSkillAux
    rw [hNone]

private theorem antiUnifyHoExpr_ifObs_guard_mismatch (w1 w2 : Bool)
    (t1 e1 t2 e2 : HoSkillExpr) (hNe : w1 ≠ w2) :
    antiUnifyHoExpr (.ifObs w1 t1 e1) (.ifObs w2 t2 e2) = none := by
  unfold antiUnifyHoExpr antiUnifyHoAux
  simp only [hNe, ↓reduceIte]

private theorem antiUnifyHoExpr_whileFuel_mismatch (g1 g2 : Bool) (f1 f2 : Nat)
    (b1 b2 : HoSkillExpr) (hNe : g1 ≠ g2 ∨ f1 ≠ f2) :
    antiUnifyHoExpr (.whileFuel g1 f1 b1) (.whileFuel g2 f2 b2) = none := by
  have hNot : ¬ (g1 = g2 ∧ f1 = f2) := by
    intro hAnd
    rcases hNe with hG | hF
    · exact hG hAnd.1
    · exact hF hAnd.2
  unfold antiUnifyHoExpr antiUnifyHoAux
  simp only [hNot, ↓reduceIte]

private theorem antiUnifyHoExpr_call_mismatch (i1 i2 : Nat) (a1 a2 : List Nat)
    (hNe : i1 ≠ i2 ∨ a1.length ≠ a2.length) :
    antiUnifyHoExpr (.call i1 a1) (.call i2 a2) = none := by
  have hNot : ¬ (i1 = i2 ∧ a1 = a2) := by
    intro hAnd
    rcases hNe with hI | hLen
    · exact hI hAnd.1
    · exact hLen (congrArg List.length hAnd.2)
  unfold antiUnifyHoExpr antiUnifyHoAux
  simp only [hNot, ↓reduceIte]

private theorem decodeHoSkill_nil (actionBits fuel : Nat) :
    decodeHoSkill actionBits fuel [] = none := by
  cases fuel <;> rfl

private theorem decodeHoSkill_singleton_false (actionBits fuel : Nat) :
    decodeHoSkill actionBits fuel [false] = none := by
  cases fuel <;> rfl

private theorem decodeHoLibrary_nil (actionBits exprFuel libFuel : Nat) :
    decodeHoLibrary actionBits exprFuel libFuel [] = none := by
  cases libFuel <;> rfl

/-!
## 7. Headline Theorem (`Link.higher_order_anti_unification_and_valley_equate_sound`)
-/

/-- **Theorem 35 (`higher_order_anti_unification_and_valley_equate_sound`)**:
    1. *Higher-Order Branching/Looping AST Codec, Execution & Anti-Unification*:
       - `encodeHoSkill` / `decodeHoSkill` and `encodeHoLibrary` / `decodeHoLibrary` satisfy exact
         prefix-free bit lengths (`hoSkillBits`, `hoLibBits`) and exact self-delimiting `++ rest`
         left-inverse round-trips for every well-formed `HoSkillExpr` and library.
       - Every successful `execHoSkill` produces a legal graph trace (`execActions`) and
         `isValidPlan = true` whenever `P.desired sFinal = true`.
       - Universal structural anti-unification soundness: whenever
         `antiUnifyHoExpr e1 e2 = some (tmpl, args1, args2)`, both
         `instantiateHoExpr args1 tmpl = some e1` and `instantiateHoExpr args2 tmpl = some e2`,
         and executing `tmpl` under `args1` or `args2` is behaviorally identical on every graph,
         observation map, library, call depth, and state to executing `e1` or `e2`.
       - Concrete co-varying branching + looping family witness (`m ≥ 3`): running
         `antiUnifyHoExpr` on any two distinct `hoFamilyProgram m t0`, `hoFamilyProgram m t1`
         synthesizes ONE shared template `hoFamilyTemplate m` reusing `.param 0` across both
         branches of `ifObs` (including after `whileFuel`), solving BOTH loop-mode (`state 0`)
         and fast-mode (`state 6`) worlds for every `target : Fin m` while distinct concrete
         programs fail closed on each other, and strictly beating `m` flat concrete programs in
         actual round-trip-verified prefix-free bitstream length for every injective
         `actionBits ≥ natBitWidth (m + 3)`.
    2. *Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8)*:
       - `valleyStartWord` has execution cost `6`, `valleyPeakWord` has strictly higher cost `10`,
         and `valleyShortcutWord` has strictly lower globally optimal cost `2` (`≤ valleyWordCost w`
         for every semantically equivalent word `w`) with exact identical `execActions valleyGraph`
         semantics on every state `st : Fin 6`.
       - *Greedy Monotone Descent Impossibility*: every word reachable from `valleyStartWord` via
         monotone-cost rewrites (`valleyMonotoneReachable`) stays trapped at cost `6` and can
         never equal `valleyShortcutWord`.
       - *Mandatory Peak-Crossing Theorem*: every unrestricted rewrite path from `valleyStartWord`
         to `valleyShortcutWord` must visit an intermediate word of execution cost `≥ 10 > 6`.
       - *Certified Bounded-Peak E-Graph Discovery*: `valleyPeakSearch` is universally sound
         (semantically equivalent, reachable within `peakBound`, cost non-increasing) and for
         every `peakBound ≥ 10` and `rounds ≥ 2`, `valleyPeakSearch peakBound rounds valleyStartWord`
         discovers `valleyShortcutWord` (cost `2 < 6`).
    3. *Exact Compute-Split Tradeoff Theorem (Open Problem 8)*:
       - Exact break-even iff for every `cShort < cRaw`:
         `egraphSplitCost cSat n cShort < directOnlyCost n cRaw ↔ cSat < n * (cRaw - cShort)`.
       - General budget-feasibility separation in both regimes (saturation-wins when
         `cSat < n * (cRaw - cShort)`, direct-search-wins converse when `n * (cRaw - cShort) < cSat`),
         plus concrete valley-cost witnesses (`cRaw = 6, cShort = 2, cSat = 12`: saturation wins at
         `n = 4` with `20 < 24`, direct search wins at `n = 2` with `12 < 16`).
    4. *Fail-Closed Negative Controls*:
       - Mismatched constructors, `ifObs` guards, `whileFuel` guards/fuel, `call` indices/arities,
         and free `.param` inputs return `none` from `antiUnifyHoExpr`.
       - Insufficient peak height (`peakBound < 10`) blocks reachability to `valleyShortcutWord`
         and traps `valleyPeakSearch` at cost `6` for every `rounds : Nat`.
       - Out-of-bounds `.param`, out-of-bounds `.call`, zero call depth (`depth = 0`), and
         truncated bitstreams all fail closed to `none`. -/
theorem higher_order_anti_unification_and_valley_equate_sound :
    ((∀ (actionBits fuel : Nat) (e : HoSkillExpr) (rest : List Bool),
        WellFormedHoExpr actionBits e →
        hoExprSize e ≤ fuel →
        decodeHoSkill actionBits fuel (encodeHoSkill actionBits e ++ rest) = some (e, rest) ∧
        (encodeHoSkill actionBits e).length = hoSkillBits actionBits e) ∧
     (∀ (actionBits exprFuel libFuel : Nat) (lib : List HoSkillExpr) (rest : List Bool),
        (∀ e, e ∈ lib → WellFormedHoExpr actionBits e ∧ hoExprSize e ≤ exprFuel) →
        lib.length + 1 ≤ libFuel →
        decodeHoLibrary actionBits exprFuel libFuel
          (encodeHoLibrary actionBits lib ++ rest) = some (lib, rest) ∧
        (encodeHoLibrary actionBits lib).length = hoLibBits actionBits lib) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args : List Nat) (depth : Nat) (e : HoSkillExpr) (s0 sFinal : S) (trace : List Nat),
        execHoSkill G obs lib args depth e s0 = some (sFinal, trace) →
        execActions G s0 trace = some sFinal) ∧
     (∀ {S : Type} (P : DetProblem S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args : List Nat) (depth : Nat) (e : HoSkillExpr) (sFinal : S) (trace : List Nat),
        execHoSkill P.graph obs lib args depth e P.current = some (sFinal, trace) →
        P.desired sFinal = true →
        isValidPlan P trace = true) ∧
     (∀ (e1 e2 tmpl : HoSkillExpr) (args1 args2 : List Nat),
        antiUnifyHoExpr e1 e2 = some (tmpl, args1, args2) →
        instantiateHoExpr args1 tmpl = some e1 ∧
        instantiateHoExpr args2 tmpl = some e2 ∧
        (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
          (ambientArgs : List Nat) (depth : Nat) (s : S),
          execHoSkill G obs lib args1 depth tmpl s = execHoSkill G obs lib ambientArgs depth e1 s ∧
          execHoSkill G obs lib args2 depth tmpl s = execHoSkill G obs lib ambientArgs depth e2 s)) ∧
     (∀ (m : Nat), 3 ≤ m →
        ∀ (t0 t1 : Fin m), t0 ≠ t1 →
          ∃ tmpl,
            antiUnifyHoExpr (hoFamilyProgram m t0) (hoFamilyProgram m t1) =
              some (tmpl, [t0.val], [t1.val]) ∧
            (∀ (target : Fin m) (ambientArgs : List Nat),
              instantiateHoExpr [target.val] tmpl = some (hoFamilyProgram m target) ∧
              execHoSkill (hoFamilyGraph m target) hoFamilyObs [tmpl] ambientArgs 1
                (.call 0 [target.val]) ⟨0, by decide⟩ =
                some (⟨5, by decide⟩, hoFamilyTraceLoop m target) ∧
              isValidPlan (hoFamilyWorld m target ⟨0, by decide⟩)
                (hoFamilyTraceLoop m target) = true ∧
              execHoSkill (hoFamilyGraph m target) hoFamilyObs [tmpl] ambientArgs 1
                (.call 0 [target.val]) ⟨6, by decide⟩ =
                some (⟨5, by decide⟩, hoFamilyTraceFast m target) ∧
              isValidPlan (hoFamilyWorld m target ⟨6, by decide⟩)
                (hoFamilyTraceFast m target) = true) ∧
            (∀ (u v : Fin m), u ≠ v →
              execHoSkill (hoFamilyGraph m v) hoFamilyObs [] [] 0
                (hoFamilyProgram m u) ⟨0, by decide⟩ = none) ∧
            (∀ (actionBits : Nat) (target : Fin m) (rest : List Bool),
              natBitWidth (m + 3) ≤ actionBits →
              decodeHoLibrary actionBits (hoExprSize tmpl) 2
                (encodeHoLibrary actionBits [tmpl] ++ rest) = some ([tmpl], rest) ∧
              decodeHoSkill actionBits 1
                (encodeHoSkill actionBits (.call 0 [target.val]) ++ rest) =
                some (.call 0 [target.val], rest) ∧
              (encodeHoLibrary actionBits [tmpl]).length +
                  m * (encodeHoSkill actionBits (.call 0 [target.val])).length <
                m * (encodeHoSkill actionBits (hoFamilyProgram m target)).length))) ∧
    ((valleyWordCost valleyStartWord = 6 ∧
      valleyWordCost valleyPeakWord = 10 ∧
      valleyWordCost valleyShortcutWord = 2 ∧
      (∀ (w : ValleyWord) (st : Fin 6), detExecCost valleyGraph st w = valleyWordCost w) ∧
      (∀ (st : Fin 6),
        execActions valleyGraph st valleyShortcutWord = execActions valleyGraph st valleyStartWord ∧
        execActions valleyGraph st valleyPeakWord = execActions valleyGraph st valleyStartWord) ∧
      (∀ (w : ValleyWord),
        (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st valleyStartWord) →
        2 ≤ valleyWordCost w)) ∧
     (∀ (w : ValleyWord),
        valleyMonotoneReachable valleyStartWord w →
        w ≠ valleyShortcutWord ∧ 6 ≤ valleyWordCost w) ∧
     (∀ (path : List ValleyWord),
        valleyRewritePath valleyStartWord valleyShortcutWord path →
        ∃ wPeak, wPeak ∈ path ∧ 10 ≤ valleyWordCost wPeak) ∧
     (∀ (peakBound rounds : Nat) (start : ValleyWord),
        valleyWordCost start ≤ peakBound →
        valleyReachableWithinPeak peakBound start (valleyPeakSearch peakBound rounds start) ∧
        valleyWordCost (valleyPeakSearch peakBound rounds start) ≤ valleyWordCost start ∧
        (∀ st : Fin 6,
          execActions valleyGraph st (valleyPeakSearch peakBound rounds start) =
            execActions valleyGraph st start)) ∧
     (∀ (peakBound rounds : Nat),
        10 ≤ peakBound → 2 ≤ rounds →
        valleyPeakSearch peakBound rounds valleyStartWord = valleyShortcutWord ∧
        valleyWordCost (valleyPeakSearch peakBound rounds valleyStartWord) <
          valleyWordCost valleyStartWord)) ∧
    ((∀ (cSat n cRaw cShort : Nat),
        cShort < cRaw →
        (egraphSplitCost cSat n cShort < directOnlyCost n cRaw ↔
          cSat < n * (cRaw - cShort))) ∧
     (∀ (cSat n cRaw cShort : Nat),
        cShort < cRaw → cSat < n * (cRaw - cShort) →
        ∃ bEgraph bDirect,
          cSat ≤ bEgraph ∧ n * cShort ≤ bDirect ∧
          bEgraph + bDirect < directOnlyCost n cRaw) ∧
     (∀ (cSat n cRaw cShort : Nat),
        cShort < cRaw → n * (cRaw - cShort) < cSat →
        ∀ bEgraph bDirect,
          bEgraph + bDirect = directOnlyCost n cRaw →
          ¬ (cSat ≤ bEgraph ∧ n * cShort ≤ bDirect)) ∧
     (egraphSplitCost 12 4 2 < directOnlyCost 4 6 ∧
      directOnlyCost 2 6 < egraphSplitCost 12 2 2)) ∧
    ((∀ (a : Nat) (p q : HoSkillExpr), antiUnifyHoExpr (.atom a) (.seq p q) = none) ∧
     (∀ (w1 w2 : Bool) (t1 e1 t2 e2 : HoSkillExpr),
        w1 ≠ w2 → antiUnifyHoExpr (.ifObs w1 t1 e1) (.ifObs w2 t2 e2) = none) ∧
     (∀ (g1 g2 : Bool) (f1 f2 : Nat) (b1 b2 : HoSkillExpr),
        (g1 ≠ g2 ∨ f1 ≠ f2) →
        antiUnifyHoExpr (.whileFuel g1 f1 b1) (.whileFuel g2 f2 b2) = none) ∧
     (∀ (i1 i2 : Nat) (a1 a2 : List Nat),
        (i1 ≠ i2 ∨ a1.length ≠ a2.length) →
        antiUnifyHoExpr (.call i1 a1) (.call i2 a2) = none) ∧
     (∀ (slot : Nat) (e : HoSkillExpr), antiUnifyHoExpr (.param slot) e = none) ∧
     (∀ (peakBound rounds : Nat),
        peakBound < 10 →
        ¬ valleyReachableWithinPeak peakBound valleyStartWord valleyShortcutWord ∧
        valleyPeakSearch peakBound rounds valleyStartWord ≠ valleyShortcutWord ∧
        valleyWordCost (valleyPeakSearch peakBound rounds valleyStartWord) = 6) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args : List Nat) (depth slot : Nat) (s : S),
        args.length ≤ slot → execHoSkill G obs lib args depth (.param slot) s = none) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args callArgs : List Nat) (depth idx : Nat) (s : S),
        lib.length ≤ idx → execHoSkill G obs lib args depth (.call idx callArgs) s = none) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args callArgs : List Nat) (idx : Nat) (s : S),
        execHoSkill G obs lib args 0 (.call idx callArgs) s = none) ∧
     (∀ (actionBits fuel exprFuel libFuel : Nat),
        decodeHoSkill actionBits fuel [] = none ∧
        decodeHoSkill actionBits fuel [false] = none ∧
        decodeHoLibrary actionBits exprFuel libFuel [] = none)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ⟨by decide, by decide⟩⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro actionBits fuel e rest hWf hFuel
    exact ⟨decodeHoSkill_roundtrip actionBits e fuel rest hWf hFuel,
      encodeHoSkill_length actionBits e⟩
  · intro actionBits exprFuel libFuel lib rest hWf hFuel
    exact ⟨decodeHoLibrary_roundtrip actionBits exprFuel lib libFuel rest hWf hFuel,
      encodeHoLibrary_length actionBits lib⟩
  · intro S G obs lib args depth e s0 sFinal trace hExec
    exact execHoSkill_sound G obs lib depth args e s0 sFinal trace hExec
  · intro S P obs lib args depth e sFinal trace hExec hDes
    exact execHoSkill_validPlan P obs lib args depth e sFinal trace hExec hDes
  · intro e1 e2 tmpl args1 args2 hAu
    have hInst := antiUnifyHoExpr_sound e1 e2 tmpl args1 args2 hAu
    refine ⟨hInst.1, hInst.2, ?_⟩
    intro S G obs lib ambientArgs depth s
    exact ⟨execHoSkill_instantiate_eq G obs lib args1 ambientArgs depth tmpl e1 s hInst.1,
      execHoSkill_instantiate_eq G obs lib args2 ambientArgs depth tmpl e2 s hInst.2⟩
  · intro m hm t0 t1 hNe
    refine ⟨hoFamilyTemplate m, antiUnifyHoExpr_hoFamilyProgram m t0 t1 hNe, ?_, ?_, ?_⟩
    · intro target ambientArgs
      have hLoop := hoFamilyTemplate_solves_loop m target ambientArgs
      have hFast := hoFamilyTemplate_solves_fast m target ambientArgs
      have hValidLoop :
          isValidPlan (hoFamilyWorld m target ⟨0, by decide⟩) (hoFamilyTraceLoop m target) = true :=
        execHoSkill_validPlan (hoFamilyWorld m target ⟨0, by decide⟩) hoFamilyObs
          [hoFamilyTemplate m] ambientArgs 1 (.call 0 [target.val]) ⟨5, by decide⟩
          (hoFamilyTraceLoop m target) hLoop rfl
      have hValidFast :
          isValidPlan (hoFamilyWorld m target ⟨6, by decide⟩) (hoFamilyTraceFast m target) = true :=
        execHoSkill_validPlan (hoFamilyWorld m target ⟨6, by decide⟩) hoFamilyObs
          [hoFamilyTemplate m] ambientArgs 1 (.call 0 [target.val]) ⟨5, by decide⟩
          (hoFamilyTraceFast m target) hFast rfl
      exact ⟨instantiateHoExpr_hoFamilyTemplate m target, hLoop, hValidLoop, hFast, hValidFast⟩
    · intro u v hUv
      exact hoFamilyProgram_distinct_fails_loop m u v hUv
    · intro actionBits target rest hAct
      have hWfTmpl := hoFamilyTemplate_wellFormed m actionBits hAct
      have hWfCall := hoFamilyCall_wellFormed m actionBits target hAct
      have hLibDec :
          decodeHoLibrary actionBits (hoExprSize (hoFamilyTemplate m)) 2
            (encodeHoLibrary actionBits [hoFamilyTemplate m] ++ rest) =
            some ([hoFamilyTemplate m], rest) := by
        apply decodeHoLibrary_roundtrip
        · intro e he
          simp only [List.mem_singleton] at he
          rw [he]
          exact ⟨hWfTmpl, Nat.le_refl _⟩
        · simp
      have hCallDec :
          decodeHoSkill actionBits 1
            (encodeHoSkill actionBits (.call 0 [target.val]) ++ rest) =
            some (.call 0 [target.val], rest) :=
        decodeHoSkill_roundtrip actionBits (.call 0 [target.val]) 1 rest hWfCall (Nat.le_refl 1)
      exact ⟨hLibDec, hCallDec, hoFamilyTemplate_encoded_beats_flat m actionBits target hm⟩
  · intro w st
    exact valleyWordCost_eq_detExecCost w st
  · intro st
    refine fin6_cases
      (fun s => execActions valleyGraph s valleyShortcutWord = execActions valleyGraph s valleyStartWord ∧
        execActions valleyGraph s valleyPeakWord = execActions valleyGraph s valleyStartWord)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ st
  · intro w hSem
    exact valleyEquiv_cost_ge_two w hSem
  · intro w hMono
    have hTrap := valleyMonotoneReachable_trapped valleyStartWord w hMono (Or.inl rfl)
    have hCost := valleyTrap_cost_six w hTrap
    exact ⟨valleyTrap_ne_shortcut w hTrap, by omega⟩
  · intro path hPath
    exact valleyRewritePath_must_cross_peak valleyStartWord valleyShortcutWord path hPath
      (Or.inl rfl) (fun hTr => valleyTrap_ne_shortcut _ hTr rfl)
  · intro peakBound rounds start hCost
    exact valleyPeakSearch_sound peakBound rounds start hCost
  · intro peakBound rounds hPeak hRounds
    have hFound := valleyPeakSearch_discovers_shortcut peakBound rounds hPeak hRounds
    rw [hFound]
    exact ⟨rfl, by decide⟩
  · intro cSat n cRaw cShort hLt
    exact compute_split_breakeven_iff cSat n cRaw cShort hLt
  · intro cSat n cRaw cShort hLt hGain
    exact compute_split_saturation_wins cSat n cRaw cShort hLt hGain
  · intro cSat n cRaw cShort hLt hSmall bEgraph bDirect hSum
    exact (compute_split_direct_wins_converse cSat n cRaw cShort hLt hSmall).2
      bEgraph bDirect hSum
  · intro a p q
    rfl
  · intro w1 w2 t1 e1 t2 e2 hNe
    exact antiUnifyHoExpr_ifObs_guard_mismatch w1 w2 t1 e1 t2 e2 hNe
  · intro g1 g2 f1 f2 b1 b2 hNe
    exact antiUnifyHoExpr_whileFuel_mismatch g1 g2 f1 f2 b1 b2 hNe
  · intro i1 i2 a1 a2 hNe
    exact antiUnifyHoExpr_call_mismatch i1 i2 a1 a2 hNe
  · intro slot e
    rfl
  · intro peakBound rounds hLt
    have hNoReach : ¬ valleyReachableWithinPeak peakBound valleyStartWord valleyShortcutWord := by
      intro hR
      have hTrap := valleyReachableWithinPeak_trapped peakBound hLt valleyStartWord
        valleyShortcutWord hR (Or.inl rfl)
      exact valleyTrap_ne_shortcut _ hTrap rfl
    have hFail := valleyPeakSearch_fails_below_peak peakBound rounds hLt
    exact ⟨hNoReach, hFail.1, hFail.2⟩
  · intro S G obs lib args depth slot s hGe
    exact execHoSkill_param_oob G obs lib args depth slot s hGe
  · intro S G obs lib args callArgs depth idx s hGe
    exact execHoSkill_call_oob G obs lib args callArgs depth idx s hGe
  · intro S G obs lib args callArgs idx s
    rfl
  · intro actionBits fuel exprFuel libFuel
    exact ⟨decodeHoSkill_nil actionBits fuel,
      decodeHoSkill_singleton_false actionBits fuel,
      decodeHoLibrary_nil actionBits exprFuel libFuel⟩

end Link
