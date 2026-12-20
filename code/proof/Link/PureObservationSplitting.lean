import Link.AdaptiveRealizability

/-!
# Link.PureObservationSplitting: Pure-Observation Alias Disambiguation Without a State Oracle

This module builds on `Link.AdaptiveRealizability` to eliminate any dependence on a
hidden concrete-state encoder (`encodeState`) when disambiguating coarse-observation
aliases. Instead of inspecting hidden states directly, an agent executes finite action
probes and records strictly observable output traces (`probeResponse`, `probeSignature`).

1. **Theorem 18 (`active_probe_disambiguates_aliased_states_without_state_oracle`)**:
   Formalizes a deterministic coarse-observation transition system `ObsSystem S A O`
   (`step : S → A → S`, `obs : S → O`), multi-step path execution `runProbePath`,
   pure-observation trace recording `probeResponse` (returning `List O`, never `S`),
   and finite-library signature `probeSignature`. Proves constructively:
   - *Zero-Oracle Separation*: Any coarse-aliased pair `s1, s2` (`obs s1 = obs s2`)
     whose pure-observation responses diverge on a finite action probe `probe` are
     aliased under `[]` and separated under `probe :: probes` without reading `S`.
   - *Strict Partition Refinement*: Over any finite state space `Fin n`, prepending a
     distinguishing probe for two previously signature-identical states strictly
     increases the exact number of observable equivalence classes (`probeClassCount`).
   - *Finite Split Bound*: Over `Fin n`, `probeClassCount` never exceeds `n`, and any
     strictly refining chain of probe libraries performs at most `n - 1` strict
     refinements before terminating.
   - *Concrete Aliased-Mine Witness*: On an explicit 3-state aliased mine system
     (`mineBarren`, `mineRich`, `oreCollected`) where `obs mineBarren = obs mineRich = .atMine`,
     the length-1 action probe `[.extractOre]` separates the aliased states using pure
     observations alone.
2. **Theorem 19 (`bisimilar_states_inseparable_by_any_probe`)**:
   Proves the exact impossibility converse: if `R : S → S → Prop` is an observational
   bisimulation on `ObsSystem S A O`, then for every `R`-related pair `(s1, s2)`, every
   finite action probe `probe : List A` yields identical pure-observation responses and
   every finite probe library yields identical probe signatures. Supplies an explicit
   inhabited witness (`TwinState.left ≠ TwinState.right`) proving non-vacuity.

All proofs are 100% constructive and kernel-checked with zero unproven gaps and zero
classical choice.

Scope:
- Establishes pure-observation active-probe separation, strict class-count monotonicity
  upon probe refinement, the exact `≤ n` class cap and `≤ n - 1` strict-refinement bound
  over finite state spaces `Fin n`, a concrete 3-state aliased mine witness, and the
  bisimulation inseparability converse (for both terminal `runProbePath` relation
  preservation and full `probeResponse` / `probeSignature` equality) with a concrete
  distinct-twin witness.
- Blocked-action systems (where `step` may return no successor for an unavailable action)
  embed directly into total `ObsSystem` by adjoining a single absorbing blocked state
  carrying a disjoint observation tag.

Does not prove:
- Reset-free or homing-sequence synthesis in non-resettable worlds where executing a
  probe permanently mutates the live world state (active probes here evaluate pure
  observation traces from candidate states).
- Polynomial-time optimal probe-tree synthesis across arbitrary graphs (finding minimum
  adaptive distinguishing trees in general finite-state machines is a separate complexity
  question).
- Stochastic or noisy-channel observation separation (the system is strictly discrete
  and deterministic).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Deterministic Coarse-Observation System & Pure-Observation Probes
-/

/-- Deterministic transition system exposing only a coarse observation map `obs : S → O`. -/
structure ObsSystem (S A O : Type) where
  step : S → A → S
  obs : S → O

/-- Execute a finite action probe from state `s`, returning the resulting state. -/
def runProbePath {S A O : Type} (sys : ObsSystem S A O) : S → List A → S
  | s, [] => s
  | s, act :: rest => runProbePath sys (sys.step s act) rest

/-- Pure-observation response trace `[obs s, obs (step s a1), ...]` along action probe `probe`.
    Records strictly observable outputs in `List O` and never returns any state in `S`. -/
def probeResponse {S A O : Type} (sys : ObsSystem S A O) : S → List A → List O
  | s, [] => [sys.obs s]
  | s, act :: rest => sys.obs s :: probeResponse sys (sys.step s act) rest

/-- Pure-observation signature of state `s` under finite probe library `probes`:
    pairs the immediate coarse observation with every probe's pure-observation trace. -/
def probeSignature {S A O : Type} (sys : ObsSystem S A O) (probes : List (List A)) (s : S) :
    O × List (List O) :=
  (sys.obs s, probes.map (probeResponse sys s))

/-!
## 2. Constructive Deduplication & Finite Partition Class Counting
-/

/-- Constructive membership check under `DecidableEq`. -/
def memDec {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | hd :: tl =>
    match decEq hd x with
    | isTrue _ => true
    | isFalse _ => memDec x tl

/-- Constructive deduplication preserving the last occurrence of each distinct element. -/
def dedupDec {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | hd :: tl =>
    let rest := dedupDec tl
    if memDec hd rest then rest else hd :: rest

/-- Exact number of distinct probe-induced observable classes over `Fin n`. -/
def probeClassCount {n : Nat} {A O : Type} [DecidableEq O]
    (sys : ObsSystem (Fin n) A O) (probes : List (List A)) : Nat :=
  (dedupDec ((List.finRange n).map (probeSignature sys probes))).length

/-- A chain of probe libraries is strictly refining when each step strictly increases
    the exact count of observable equivalence classes over `Fin n`. -/
def StrictlyRefiningProbeChain {n : Nat} {A O : Type} [DecidableEq O]
    (sys : ObsSystem (Fin n) A O) : List (List (List A)) → Prop
  | [] => True
  | [_] => True
  | p1 :: p2 :: rest =>
    probeClassCount sys p1 < probeClassCount sys p2 ∧
    StrictlyRefiningProbeChain sys (p2 :: rest)

private theorem memDec_eq_true_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List α), memDec x L = true ↔ x ∈ L
  | [] => by
    simp [memDec]
  | hd :: tl => by
    unfold memDec
    match decEq hd x with
    | isTrue hEq =>
      subst hEq
      simp
    | isFalse hNe =>
      simp only [List.mem_cons]
      have ih := memDec_eq_true_iff x tl
      constructor
      · intro h
        exact Or.inr (ih.1 h)
      · intro h
        rcases h with rfl | hIn
        · exact absurd rfl hNe
        · exact ih.2 hIn

private theorem mem_dedupDec_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List α), x ∈ dedupDec L ↔ x ∈ L
  | [] => by simp [dedupDec]
  | hd :: tl => by
    unfold dedupDec
    dsimp only
    have ih := mem_dedupDec_iff x tl
    cases hMem : memDec hd (dedupDec tl) with
    | true =>
      simp only [↓reduceIte, List.mem_cons]
      have hHdIn : hd ∈ dedupDec tl := (memDec_eq_true_iff hd (dedupDec tl)).1 hMem
      constructor
      · intro hx
        exact Or.inr (ih.1 hx)
      · intro hx
        rcases hx with rfl | hInTl
        · exact hHdIn
        · exact ih.2 hInTl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · intro hx
        rcases hx with rfl | hIn
        · exact Or.inl rfl
        · exact Or.inr (ih.1 hIn)
      · intro hx
        rcases hx with rfl | hIn
        · exact Or.inl rfl
        · exact Or.inr (ih.2 hIn)

private theorem dedupDec_nodup {α : Type} [DecidableEq α] :
    ∀ (L : List α), (dedupDec L).Nodup
  | [] => List.nodup_nil
  | hd :: tl => by
    unfold dedupDec
    dsimp only
    have ih := dedupDec_nodup tl
    cases hMem : memDec hd (dedupDec tl) with
    | true =>
      simp only [↓reduceIte]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hIn
      have hTrue : memDec hd (dedupDec tl) = true := (memDec_eq_true_iff hd (dedupDec tl)).2 hIn
      rw [hMem] at hTrue
      cases hTrue

private theorem dedupDec_length_le {α : Type} [DecidableEq α] :
    ∀ (L : List α), (dedupDec L).length ≤ L.length
  | [] => Nat.le_refl 0
  | hd :: tl => by
    unfold dedupDec
    dsimp only
    have ih := dedupDec_length_le tl
    cases hMem : memDec hd (dedupDec tl) with
    | true =>
      simp only [↓reduceIte, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem dedupDec_pos_of_mem {α : Type} [DecidableEq α] {x : α} {L : List α}
    (hx : x ∈ L) : 1 ≤ (dedupDec L).length := by
  have hIn : x ∈ dedupDec L := (mem_dedupDec_iff x L).2 hx
  cases hD : dedupDec L with
  | nil =>
    rw [hD] at hIn
    cases hIn
  | cons _ _ =>
    simp

private theorem length_eraseFirst_of_mem_local {α : Type} [DecidableEq α] (x : α) :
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
      · have ih := length_eraseFirst_of_mem_local x tl hInTl
        omega

private theorem mem_eraseFirst_of_ne_local {α : Type} [DecidableEq α] {x y : α} (hNe : y ≠ x) :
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
      · exact Or.inr (mem_eraseFirst_of_ne_local hNe tl hInTl)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | hd :: tl, B, hNdA, hSubA => by
    rw [List.nodup_cons] at hNdA
    have hHdInB : hd ∈ B := hSubA hd (by simp)
    let B' := eraseFirst hd B
    have hLenB' : B'.length + 1 = B.length := length_eraseFirst_of_mem_local hd B hHdInB
    have hSubTl : ∀ x ∈ tl, x ∈ B' := by
      intro x hx
      have hNe : x ≠ hd := fun hEq => hNdA.1 (hEq ▸ hx)
      exact mem_eraseFirst_of_ne_local hNe B (hSubA x (by simp [hx]))
    have ihLen := nodup_length_le_of_subset tl B' hNdA.2 hSubTl
    simp only [List.length_cons]
    omega

private theorem probeClassCount_le {n : Nat} {A O : Type} [DecidableEq O]
    (sys : ObsSystem (Fin n) A O) (probes : List (List A)) :
    probeClassCount sys probes ≤ n := by
  unfold probeClassCount
  have hLe := dedupDec_length_le ((List.finRange n).map (probeSignature sys probes))
  simp only [List.length_map, List.length_finRange] at hLe
  exact hLe

private theorem probeClassCount_strict_increase {n : Nat} {A O : Type} [DecidableEq O]
    (sys : ObsSystem (Fin n) A O) (probes : List (List A)) (probe : List A)
    (s1 s2 : Fin n)
    (hSame : probeSignature sys probes s1 = probeSignature sys probes s2)
    (hDiff : probeResponse sys s1 probe ≠ probeResponse sys s2 probe) :
    probeClassCount sys probes < probeClassCount sys (probe :: probes) := by
  let f := probeSignature sys probes
  let g := probeSignature sys (probe :: probes)
  let F := dedupDec ((List.finRange n).map f)
  let G := dedupDec ((List.finRange n).map g)
  let dropHead : O × List (List O) → O × List (List O)
    | (o, _ :: rs) => (o, rs)
    | (o, []) => (o, [])
  have hProj : ∀ s : Fin n, dropHead (g s) = f s := by
    intro s
    simp [f, g, dropHead, probeSignature]
  have hG1 : g s1 ∈ G := (mem_dedupDec_iff (g s1) _).2 (List.mem_map.2 ⟨s1, List.mem_finRange s1, rfl⟩)
  have hG2 : g s2 ∈ G := (mem_dedupDec_iff (g s2) _).2 (List.mem_map.2 ⟨s2, List.mem_finRange s2, rfl⟩)
  have hGNe : g s1 ≠ g s2 := by
    intro hEq
    have hSnd := congrArg Prod.snd hEq
    simp only [g, probeSignature, List.map_cons] at hSnd
    exact hDiff (List.cons.inj hSnd).1
  let G' := eraseFirst (g s2) G
  have hLenG' : G'.length + 1 = G.length := length_eraseFirst_of_mem_local (g s2) G hG2
  have hG1InG' : g s1 ∈ G' := mem_eraseFirst_of_ne_local hGNe G hG1
  have hSub : ∀ x ∈ F, x ∈ G'.map dropHead := by
    intro x hx
    have hInMap : x ∈ (List.finRange n).map f := (mem_dedupDec_iff x _).1 hx
    rcases List.mem_map.1 hInMap with ⟨s, _, rfl⟩
    match decEq (g s) (g s2) with
    | isTrue hEq2 =>
      refine List.mem_map.2 ⟨g s1, hG1InG', ?_⟩
      have hSameF : f s1 = f s2 := hSame
      rw [hProj s1, hSameF, ← hProj s2, ← hEq2, hProj s]
    | isFalse hNe2 =>
      have hGsInG : g s ∈ G := (mem_dedupDec_iff (g s) _).2 (List.mem_map.2 ⟨s, List.mem_finRange s, rfl⟩)
      have hGsInG' : g s ∈ G' := mem_eraseFirst_of_ne_local hNe2 G hGsInG
      exact List.mem_map.2 ⟨g s, hGsInG', hProj s⟩
  have hLe := nodup_length_le_of_subset F (G'.map dropHead) (dedupDec_nodup _) hSub
  rw [List.length_map] at hLe
  show F.length < G.length
  omega

private theorem strictlyRefiningChain_progress {n : Nat} {A O : Type} [DecidableEq O]
    (sys : ObsSystem (Fin n) A O) :
    ∀ (p0 : List (List A)) (rest : List (List (List A))),
      StrictlyRefiningProbeChain sys (p0 :: rest) →
      probeClassCount sys p0 + rest.length ≤ n
  | p0, [], _ => by
    simp only [List.length_nil, Nat.add_zero]
    exact probeClassCount_le sys p0
  | p0, p1 :: tail, hChain => by
    rcases hChain with ⟨hLt, hRest⟩
    have ih := strictlyRefiningChain_progress sys p1 tail hRest
    simp only [List.length_cons]
    omega

private theorem strictlyRefiningChain_length_le {n : Nat} {A O : Type} [DecidableEq O]
    (sys : ObsSystem (Fin n) A O) (p0 : List (List A)) (rest : List (List (List A)))
    (hChain : StrictlyRefiningProbeChain sys (p0 :: rest)) :
    rest.length ≤ n - 1 := by
  cases n with
  | zero =>
    cases rest with
    | nil => exact Nat.le_refl 0
    | cons p1 _ =>
      rcases hChain with ⟨hLt, _⟩
      have hZero : probeClassCount sys p1 = 0 := Nat.eq_zero_of_le_zero (probeClassCount_le sys p1)
      omega
  | succ m =>
    have hProg := strictlyRefiningChain_progress sys p0 rest hChain
    have hPos : 1 ≤ probeClassCount sys p0 := by
      unfold probeClassCount
      have hMem0 : probeSignature sys p0 ⟨0, Nat.zero_lt_succ m⟩ ∈
          (List.finRange (m + 1)).map (probeSignature sys p0) :=
        List.mem_map.2 ⟨⟨0, Nat.zero_lt_succ m⟩, List.mem_finRange _, rfl⟩
      exact dedupDec_pos_of_mem hMem0
    omega

/-!
## 3. Concrete 3-State Aliased Mine Witness
-/

/-- Concrete 3-state aliased mine state space (`mineBarren` and `mineRich` share `.atMine`). -/
inductive MineState where
  | mineBarren : MineState
  | mineRich : MineState
  | oreCollected : MineState
  deriving DecidableEq

/-- Actions available in the concrete aliased mine witness. -/
inductive MineAction where
  | extractOre : MineAction
  | wait : MineAction
  deriving DecidableEq

/-- Coarse observations in the concrete aliased mine witness (no hidden mine-richness bit). -/
inductive MineObservation where
  | atMine : MineObservation
  | holdingOre : MineObservation
  deriving DecidableEq

/-- Concrete 3-state deterministic coarse-observation mine system. -/
def aliasedMineSystem : ObsSystem MineState MineAction MineObservation where
  step := fun s act =>
    match s, act with
    | .mineBarren, .extractOre => .mineBarren
    | .mineRich, .extractOre => .oreCollected
    | .oreCollected, .extractOre => .oreCollected
    | st, .wait => st
  obs := fun s =>
    match s with
    | .mineBarren => .atMine
    | .mineRich => .atMine
    | .oreCollected => .holdingOre

/-- **Theorem 18 (`active_probe_disambiguates_aliased_states_without_state_oracle`)**:
    1. *Zero-Oracle Separation*: Any two coarse-aliased states (`obs s1 = obs s2`) whose
       pure-observation responses diverge on a finite action probe `probe` are aliased
       under the empty probe library `[]` and strictly separated under `probe :: probes`,
       using only observable outputs and never inspecting state identity `S`.
    2. *Strict Partition Refinement*: Over any finite state space `Fin n`, prepending a
       distinguishing probe for two previously signature-identical states strictly
       increases `probeClassCount`.
    3. *Finite Split Bound*: Over `Fin n`, every probe library induces at most `n`
       observable equivalence classes, and every strictly refining chain `p0 :: rest`
       terminates after at most `n - 1` strict refinements.
    4. *Concrete Aliased-Mine Witness*: On the 3-state `aliasedMineSystem`, `mineBarren`
       and `mineRich` are distinct, share coarse observation `.atMine` (aliased under `[]`),
       and are separated by the length-1 action probe `[.extractOre]` via pure observations. -/
theorem active_probe_disambiguates_aliased_states_without_state_oracle :
    (∀ {S A O : Type} (sys : ObsSystem S A O) (probes : List (List A)) (probe : List A) (s1 s2 : S),
      sys.obs s1 = sys.obs s2 →
      probeResponse sys s1 probe ≠ probeResponse sys s2 probe →
      probeSignature sys [] s1 = probeSignature sys [] s2 ∧
      probeSignature sys (probe :: probes) s1 ≠ probeSignature sys (probe :: probes) s2) ∧
    (∀ {n : Nat} {A O : Type} [DecidableEq O] (sys : ObsSystem (Fin n) A O)
       (probes : List (List A)) (probe : List A) (s1 s2 : Fin n),
      probeSignature sys probes s1 = probeSignature sys probes s2 →
      probeResponse sys s1 probe ≠ probeResponse sys s2 probe →
      probeClassCount sys probes < probeClassCount sys (probe :: probes)) ∧
    ((∀ {n : Nat} {A O : Type} [DecidableEq O] (sys : ObsSystem (Fin n) A O)
        (probes : List (List A)),
        probeClassCount sys probes ≤ n) ∧
     (∀ {n : Nat} {A O : Type} [DecidableEq O] (sys : ObsSystem (Fin n) A O)
        (p0 : List (List A)) (rest : List (List (List A))),
        StrictlyRefiningProbeChain sys (p0 :: rest) →
        rest.length ≤ n - 1)) ∧
    (MineState.mineBarren ≠ MineState.mineRich ∧
     aliasedMineSystem.obs .mineBarren = .atMine ∧
     aliasedMineSystem.obs .mineRich = .atMine ∧
     probeSignature aliasedMineSystem [] .mineBarren =
       probeSignature aliasedMineSystem [] .mineRich ∧
     probeResponse aliasedMineSystem .mineBarren [.extractOre] ≠
       probeResponse aliasedMineSystem .mineRich [.extractOre] ∧
     probeSignature aliasedMineSystem [[.extractOre]] .mineBarren ≠
       probeSignature aliasedMineSystem [[.extractOre]] .mineRich) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro S A O sys probes probe s1 s2 hObs hDiff
    refine ⟨?_, ?_⟩
    · simp only [probeSignature, List.map_nil, hObs]
    · intro hSigEq
      have hSnd := congrArg Prod.snd hSigEq
      simp only [probeSignature, List.map_cons] at hSnd
      exact hDiff (List.cons.inj hSnd).1
  · intro n A O _ sys probes probe s1 s2 hSame hDiff
    exact probeClassCount_strict_increase sys probes probe s1 s2 hSame hDiff
  · intro n A O _ sys probes
    exact probeClassCount_le sys probes
  · intro n A O _ sys p0 rest hChain
    exact strictlyRefiningChain_length_le sys p0 rest hChain
  · refine ⟨by decide, rfl, rfl, rfl, by decide, by decide⟩

/-!
## 4. Theorem 19: Observational Bisimulation Inseparability Converse & Non-Vacuous Witness
-/

/-- Observational bisimulation relation over `ObsSystem S A O`:
    related states emit identical immediate observations and stay related after every action. -/
def IsObsBisimulation {S A O : Type} (sys : ObsSystem S A O) (R : S → S → Prop) : Prop :=
  ∀ x y : S, R x y → sys.obs x = sys.obs y ∧ ∀ act : A, R (sys.step x act) (sys.step y act)

/-- Concrete distinct-state twin witness demonstrating non-vacuity of bisimulation inseparability. -/
inductive TwinState where
  | left : TwinState
  | right : TwinState
  deriving DecidableEq

/-- Actions for the bisimilar twin witness. -/
inductive TwinAction where
  | toggle : TwinAction
  | stay : TwinAction
  deriving DecidableEq

/-- Single observable output shared by both twin states under every action sequence. -/
inductive TwinObservation where
  | identical : TwinObservation
  deriving DecidableEq

/-- Concrete 2-state deterministic system where `left ≠ right` are observationally bisimilar. -/
def bisimilarTwinSystem : ObsSystem TwinState TwinAction TwinObservation where
  step := fun s act =>
    match act with
    | .toggle =>
      match s with
      | .left => .right
      | .right => .left
    | .stay => s
  obs := fun _ => .identical

/-- Universal relation pairing `TwinState.left` and `TwinState.right`. -/
def twinRelation : TwinState → TwinState → Prop := fun _ _ => True

private theorem bisimulation_preserves_runProbePath {S A O : Type}
    (sys : ObsSystem S A O) (R : S → S → Prop) (hBisim : IsObsBisimulation sys R) :
    ∀ (probe : List A) (s1 s2 : S), R s1 s2 →
      R (runProbePath sys s1 probe) (runProbePath sys s2 probe)
  | [], _, _, hR => hR
  | act :: rest, s1, s2, hR =>
    bisimulation_preserves_runProbePath sys R hBisim rest (sys.step s1 act) (sys.step s2 act)
      ((hBisim s1 s2 hR).2 act)

private theorem bisimulation_preserves_probeResponse {S A O : Type}
    (sys : ObsSystem S A O) (R : S → S → Prop) (hBisim : IsObsBisimulation sys R) :
    ∀ (probe : List A) (s1 s2 : S), R s1 s2 →
      probeResponse sys s1 probe = probeResponse sys s2 probe
  | [], s1, s2, hR => by
    simp only [probeResponse, (hBisim s1 s2 hR).1]
  | act :: rest, s1, s2, hR => by
    have hPair := hBisim s1 s2 hR
    simp only [probeResponse, hPair.1]
    rw [bisimulation_preserves_probeResponse sys R hBisim rest (sys.step s1 act) (sys.step s2 act) (hPair.2 act)]

private theorem bisimulation_preserves_probeSignature {S A O : Type}
    (sys : ObsSystem S A O) (R : S → S → Prop) (hBisim : IsObsBisimulation sys R)
    (s1 s2 : S) (hR : R s1 s2) :
    ∀ (probes : List (List A)),
      probeSignature sys probes s1 = probeSignature sys probes s2 := by
  intro probes
  unfold probeSignature
  rw [(hBisim s1 s2 hR).1]
  congr 1
  induction probes with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons]
    rw [bisimulation_preserves_probeResponse sys R hBisim p s1 s2 hR, ih]

/-- **Theorem 19 (`bisimilar_states_inseparable_by_any_probe`)**:
    1. *Universal Bisimulation Inseparability*: Whenever `R` is an observational
       bisimulation on `ObsSystem S A O`, every pair `(s1, s2)` with `R s1 s2` stays
       `R`-related after executing any finite `runProbePath`, produces identical
       pure-observation responses under EVERY finite action probe `probe : List A`,
       and yields identical probe signatures under EVERY finite probe library `probes`.
    2. *Non-Vacuous Concrete Twin Witness*: `TwinState.left` and `TwinState.right` are
       distinct states (`left ≠ right`) related by an explicit observational bisimulation
       `twinRelation` on `bisimilarTwinSystem`, proving no finite probe or probe library
       can separate them. -/
theorem bisimilar_states_inseparable_by_any_probe :
    (∀ {S A O : Type} (sys : ObsSystem S A O) (R : S → S → Prop),
      IsObsBisimulation sys R →
      ∀ (s1 s2 : S), R s1 s2 →
        (∀ probe : List A,
          R (runProbePath sys s1 probe) (runProbePath sys s2 probe) ∧
          probeResponse sys s1 probe = probeResponse sys s2 probe) ∧
        (∀ probes : List (List A), probeSignature sys probes s1 = probeSignature sys probes s2)) ∧
    (TwinState.left ≠ TwinState.right ∧
     IsObsBisimulation bisimilarTwinSystem twinRelation ∧
     twinRelation .left .right ∧
     (∀ probe : List TwinAction,
       probeResponse bisimilarTwinSystem .left probe =
       probeResponse bisimilarTwinSystem .right probe) ∧
     (∀ probes : List (List TwinAction),
       probeSignature bisimilarTwinSystem probes .left =
       probeSignature bisimilarTwinSystem probes .right)) := by
  have hUniv :
      ∀ {S A O : Type} (sys : ObsSystem S A O) (R : S → S → Prop),
        IsObsBisimulation sys R →
        ∀ (s1 s2 : S), R s1 s2 →
          (∀ probe : List A,
            R (runProbePath sys s1 probe) (runProbePath sys s2 probe) ∧
            probeResponse sys s1 probe = probeResponse sys s2 probe) ∧
          (∀ probes : List (List A), probeSignature sys probes s1 = probeSignature sys probes s2) := by
    intro S A O sys R hBisim s1 s2 hR
    exact ⟨fun probe =>
            ⟨bisimulation_preserves_runProbePath sys R hBisim probe s1 s2 hR,
             bisimulation_preserves_probeResponse sys R hBisim probe s1 s2 hR⟩,
           fun probes => bisimulation_preserves_probeSignature sys R hBisim s1 s2 hR probes⟩
  have hTwinBisim : IsObsBisimulation bisimilarTwinSystem twinRelation := by
    intro x y _
    exact ⟨rfl, fun _ => trivial⟩
  have hTwinInsep := hUniv bisimilarTwinSystem twinRelation hTwinBisim .left .right trivial
  exact ⟨hUniv, by decide, hTwinBisim, trivial, fun probe => (hTwinInsep.1 probe).2, hTwinInsep.2⟩

end Link
