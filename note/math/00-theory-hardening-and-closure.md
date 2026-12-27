# Theory Hardening and Formal Closure

This document specifies Theorems 29 through 34 across six constructive Lean `4.35.0` modules and their pure-discrete TypeScript mirrors (`bigint`, zero floats, zero PRNGs, zero wall-clock calls). Together they close six foundational and operational gaps in `@cluesurf/link`:

- Executable prefix-free bitstream coding, call-site argument passing, and kernel-verified Plotkin structural anti-unification (extracting the least general shared template from solved traces).
- Approximate cross-world transfer with bounded local repair and symmetric cost slack.
- Label-free (zero-`familyId`, no caller-supplied task-family tags) balanced skill indexing, multi-slot parameter binding, and minimal sub-skill blame localization.
- Exact rational ($\mathbb{Q}_{\ge 0}$) majority error bounds, costly and imperfect proxy verifiers, and online safe reversible-basin exploration.
- End-to-end five-layer closed-loop composition and a constructive doubling-horizon coupled curriculum ladder.
- A non-circular necessary-and-sufficient characterization of operational intelligence with strict four-pillar minimality, constructive novelty beyond arbitrary finite chaining $L_0^{\ast}$ of prior techniques, and eight-cell orthogonal independence.

## 1. Theorem 29 (`Link.prefix_free_codec_call_args_and_anti_unification`)

Theorem 27 counted bits for branching and parameterized skills symbolically and forwarded the ambient argument frame unchanged across internal `.call` instructions. Theorem 29 upgrades the formal skill calculus to an executable bit-level prefix-free codec with real call-site argument passing and kernel-verified Plotkin structural anti-unification (extracting the least general shared template from solved traces).

Proved constructively in [`code/proof/Link/PrefixFreeCodecAndAntiUnification.lean`](../../code/proof/Link/PrefixFreeCodecAndAntiUnification.lean) and mirrored in [`code/base/parametric-codec-synthesis.ts`](../../code/base/parametric-codec-synthesis.ts):

- **Executable prefix-free bitstream left-inverses:** `encodeNatFixed`/`decodeNatFixed`, `encodeEliasGamma`/`decodeEliasGamma`, `encodeParamSkill`/`decodeParamSkill`, and `encodeParamLibrary`/`decodeParamLibrary` satisfy exact self-delimiting left-inverse round-trips against any arbitrary trailing bitstream `++ rest` with exact encoded lengths matching `eliasGammaBits`, `paramSkillBits`, and `paramLibBits`.
- **Call-site argument passing and 2-level hierarchy:** `.call idx argActions` binds a fresh local argument frame for the callee independent of the caller's ambient arguments. On `dualStageWorld`, a 2-level nested skill invokes a shared sub-skill twice with distinct arguments (`dualArgA ≠ dualArgB`) across arbitrary caller ambient frames (`cost = 6`).
- **Lean-verified structural anti-unification and actual bitstream MDL:** `antiUnifyPair t1 t2 = some (tmpl, args1, args2)` proves exact template reproduction (`evalParamTemplate args1 tmpl = some t1` and `evalParamTemplate args2 tmpl = some t2`), reuses shared slots on co-varying positions (`antiUnifyPair [0, 1, 2, 1] [0, 3, 4, 3]`), synthesizes a single template across `targetTaskWorldNat m` for every $m \ge 3$ and every injective action width $b_{\mathrm{act}} \ge \mathrm{natBitWidth}(m + 2)$, and proves strict actual encoded bitstream compression:

$$(\mathrm{encodeParamLibrary}\ b_{\mathrm{act}}\ [\mathrm{tmpl}]).\mathrm{length} + m \cdot (\mathrm{encodeParamSkill}\ b_{\mathrm{act}}\ (\mathrm{call}\ 0\ [\mathrm{target}])).\mathrm{length} < m \cdot \mathrm{flatBits}(b_{\mathrm{act}}, 5).$$

- **Fail-closed controls:** Truncated bitstreams, empty or unequal-length traces, out-of-bounds parameter slots, out-of-bounds library indices, and zero call depth all return `none`.

## 2. Theorem 30 (`Link.approximate_morphism_transfer_bounded_repair`)

Exact graph isomorphisms (`Link.ParametricConceptWorld`, `Link.AutonomousIsomorphismDiscovery`) fail as soon as a target domain inserts one detour step or shifts step costs. Theorem 30 generalizes transfer to partial world morphisms with bounded local repair and symmetric cost slack.

Proved constructively in [`code/proof/Link/ApproximateMorphismTransfer.lean`](../../code/proof/Link/ApproximateMorphismTransfer.lean) and mirrored in [`code/base/approximate-morphism-transfer.ts`](../../code/base/approximate-morphism-transfer.ts):

- **Unconditional bounded-repair soundness and completeness:** `tryRepairStep` enforces target landing alignment, patch length bound (`patch.length <= maxRepairLen`), and patch cost bound (`detExecCost <= maxRepairCost`) at runtime, while `transferStep` enforces symmetric per-step `costSlack` on intact transitions. Whenever `transferWithRepair spec W1.current acts = some (plan2, k)` from a valid source plan, the transferred plan is valid on `W2` with $k \le \lvert \mathrm{acts} \rvert$ repairs and bounded length and cost:

$$\lvert \mathrm{plan}_2 \rvert \le (\lvert \mathrm{acts} \rvert - k) + k \cdot \mathrm{maxRepairLen}, \qquad C(\mathrm{plan}_2) \le C(\mathrm{acts}) + \lvert \mathrm{acts} \rvert \cdot \mathrm{costSlack} + k \cdot \mathrm{maxRepairCost}.$$

  When $k = 0$ and $\mathrm{costSlack} = 0$, transfer recovers exact zero-defect isomorphism parity ($\lvert \mathrm{plan}_2 \rvert = \lvert \mathrm{acts} \rvert$ and $C(\mathrm{plan}_2) = C(\mathrm{acts})$). Under `BoundedRepairTrace`, `transferWithRepair` is also complete.
- **Non-isomorphic drifted-detour and cost-drift separations:** For every chain depth $n \ge 2$, `driftedDetourChain n` and `costDriftedChain n` admit no exact isomorphism from `sourceChain n` (`¬ Nonempty (ConceptWorldIso ...)`), yet `transferWithRepair` solves both (`k = 1`, cost $n + 1$ on the detour chain, and `k = 0`, cost $2 n$ on the cost-drifted chain while tight `costSlack = 0` fails closed to `none`).
- **Unbridgeable cut impossibility:** For every $n \ge 2$, `unbridgeableCutWorld n` is unsolvable and every `PartialMorphismSpec` returns `none`.

## 3. Theorem 31 (`Link.autonomous_skill_indexing_multislot_and_blame_sound`)

Real skill libraries scale past linear scans, require zero caller-supplied `familyId` labels, bind multiple parameters per template, and need surgical fault localization when one stage of a composite workflow shifts.

Proved constructively in [`code/proof/Link/AutonomousSkillIndexingAndBlame.lean`](../../code/proof/Link/AutonomousSkillIndexingAndBlame.lean) and mirrored in [`code/base/autonomous-skill-indexing.ts`](../../code/base/autonomous-skill-indexing.ts):

- **Zero-`familyId` structural signature and $O(\log K)$ BST indexing:** `structuralSignature` is invariant across structurally equivalent initial observations and legal-action masks, separates concrete distinct worlds (`sigAlphaKey ≠ sigBetaKey`), and inserts/resolves cleanly in a BST-ordered `SkillIndexTree`. The height-$h$ perfect balanced tree `balancedIndex` ($h \ge 3$) stores $K = 2^h - 1$ skills with exact lookup in at most $h + 1 < K$ comparisons (backed by a full AVL `BalancedSkillIndex` in TypeScript).
- **Honest three-way amortized batch cost separation:** Charging every lookup and screening step honestly on every task (`honestIndexedBatchCost`), indexed dispatch beats raw proposer queries under tight local-step conditions, whereas linear scanning (`linearScanBatchCost`) degrades worse than raw proposer queries once library size crosses the bloat threshold (`indexNodeCount = 31` witness at $h = 5$).
- **Zero-hint multi-slot parameter binding and two-part MDL:** `bindTwoSlotArgs` discovers both parameter slots across `twoSlotGridWorld m1 m2` for all $m_1, m_2 \ge 2$ with zero hints, executes cleanly inside `execBranchSkill`, and compresses strictly below $m_1 m_2$ flat plans under fixed-$m_1 m_2$ two-part Kraft-McMillan MDL (TypeScript generalizes to arbitrary $r$-slot iterative DFS binding with `isActionSafe`, admissibility, expansion caps, and `while_fuel` progress guards).
- **Minimal sub-skill blame localization:** On a two-stage pipeline `(subA, subB)` where Stage 1 passes its milestone (`midOk sMid = true`) and Stage 2 breaks under a world shift (`deployV1World` to `deployV2World`), `localizeCompositeBlame` returns `.blameSecond`, preserves verified `subA` intact, and strictly reduces recovery cost compared to whole-chain eviction. When Stage 1 itself fails, localization halts at Stage 1 (`.blameFirst`) without executing `subB` from a corrupted state, provisionally retaining unreached `subB` pending re-verification.

## 4. Theorem 32 (`Link.exact_rational_stochastic_verifier_and_safe_basin`)

Real systems face noisy channels, expensive exact verifiers, over-approximating cheap proxies, and unknown worlds containing irreversible hazards. Theorem 32 addresses all four strictly inside exact integer and rational arithmetic ($\mathbb{Q}_{\ge 0}$, zero floats, zero PRNGs).

Proved constructively in [`code/proof/Link/ExactRationalStochasticAndCostlyVerifier.lean`](../../code/proof/Link/ExactRationalStochasticAndCostlyVerifier.lean) and mirrored in [`code/base/exact-rational-stochastic.ts`](../../code/base/exact-rational-stochastic.ts):

- **Exact rational majority amplification trichotomy and expectation laws:** Over exact non-negative rationals `ExactRat` with integer cross-multiplication (reduced via GCD in TypeScript's `ExactRational`), 3-way i.i.d. majority error $3 p^2 - 2 p^3$ strictly reduces error whenever $0 < p < 1/2$ (`1/10 -> 28/1000 = 7/250`), holds fixed at $p = 1/2$, and strictly amplifies error whenever $1/2 < p < 1$ (`3/5 -> 81/125`). Every finite rational distribution `FiniteDist n` satisfies $E[1] = 1$, $E[c] = c$, and pointwise expectation monotonicity (TypeScript adds $O(k)$ exact odd-$k$ majority up to `MAX_MAJORITY_VOTE_COUNT`).
- **Costly verifier pre-filter exact break-even:** Screening $M$ candidates at cost $c_{\mathrm{filter}}$ so only $K \le M$ reach an expensive verifier of cost $c_{\mathrm{verify}}$ strictly saves total budget if and only if:

$$M \cdot c_{\mathrm{filter}} < (M - K) \cdot c_{\mathrm{verify}},$$

  witnessed at $(M, K, c_{\mathrm{filter}}, c_{\mathrm{verify}}) = (100, 5, 1, 100)$ ($600 < 10000$) alongside the strict waste converse at $K = M$ whenever $c_{\mathrm{filter}} > 0$.
- **Imperfect proxy verifier monotone refinement:** Starting from any over-approximating proxy (`G_true s = true -> G_proxy s = true`), excluding each verified false positive preserves zero recall loss, reduces `falsePositiveCount` by exactly `1`, and reaches exact pointwise agreement `G_proxy = G_true` at `falsePositiveCount = 0`.
- **Safe reversible-basin online exploration:** Any trajectory remaining inside a certified `SafeReversibleBasin` keeps every prefix viable and retains a verified viable return path to `home`. On the 4-state unknown cliff-and-vault world, safe probing inside the basin disambiguates the hidden lock and commits with $100\%$ viability for both hidden locks, whereas unguarded probing enters the absorbing `cliffTrap` permanently and no finite open-loop plan safely solves both locks.

## 5. Theorem 33 (`Link.unified_closed_loop_intelligence_sound_and_scaling`)

Individual theorems can succeed in isolation while failing to compose. Theorem 33 chains all five layers together and proves a constructive non-stagnating curriculum ladder escaping the blind flat description-length wall.

Proved constructively in [`code/proof/Link/UnifiedClosedLoopIntelligence.lean`](../../code/proof/Link/UnifiedClosedLoopIntelligence.lean), mirrored in [`code/base/unified-closed-loop.ts`](../../code/base/unified-closed-loop.ts), and demonstrated live in [`task/demo-hardened-theory.ts`](../../task/demo-hardened-theory.ts) (`pnpm demo:hardened`):

- **End-to-end five-layer closed-loop composition:** Connects universal bridges across all five architecture layers (`L1` perception, `L2` abstraction, `L3` exploration, `L4` skill synthesis and transfer, `L5` safety and governance) and proves a chained executable witness `runClosedLoopStage` across both hidden lock regimes (`lock = false` and `lock = true`):
  1. `L1` (Perception): bounded-glitch decoding on a separated codebook + exact rational majority error reduction.
  2. `L2` (Abstraction): raw-stream channel-mask discovery (`16 -> 4` state collapse) with constructive `SpaceCompression` abstract-to-concrete lift.
  3. `L3` (Exploration): safe reversible-basin probing and viable vault goal solution.
  4. `L4` (Skill Synthesis and Transfer): anti-unification + prefix-free bitstream round-trip + distractor-populated balanced BST lookup keyed by `structuralSignature` + approximate-morphism local repair across a non-isomorphic hazard-extended detour world (`hazardDetourChain5`).
  5. `L5` (Safety and Governance): non-trivial viability firewall (`hazardDetourViable hazardDetourState5 = false`, rejecting a shorter goal-reaching hazardous decoy `[7, 7]` strictly on intermediate viability) + verification-driven 1-bit sealed Blum-Hardt holdout ladder + live-shift minimal blame localization preserving the healthy prefix and recovering cleanly.
- **Constructive non-stagnating coupled curriculum ladder:** On the doubling-horizon hierarchy `coupledStageWorld d (k + 1)` (horizon $2^k \cdot d$), calling the previously promoted stage $k - 1$ skill twice via `coupledStageExpr k = .seq (.call (k - 1) []) (.call (k - 1) [])` doubles the executed plan horizon at each stage while adding only two short skill references, solving every stage $k + 1$ ($k \ge 1, d \ge 2, b_{\mathrm{act}} \ge 2$) inside logarithmic conditional budget:

$$\mathrm{stageDlBudget}(k) = 8 + 2 \cdot \mathrm{eliasGammaBits}(k - 1) < \mathrm{flatBits}(b_{\mathrm{act}}, 2^k \cdot d),$$

  with cumulative library bits `paramLibBits` strictly below flat bits for every $k \ge 4$, verified bitstream round-tripping whenever $d \le 2^{b_{\mathrm{act}}}$, and a universal blind flat wall (`firstAdmittedProposal ... = none` for every viability predicate $V$ and every flat candidate list `cands`).

## 6. Theorem 34 (`Link.operational_intelligence_necessary_sufficient_and_orthogonal`)

Any formalization of an everyday word must separate two distinct questions: (1) whether the mathematical object itself is defined non-circularly with exact, non-redundant necessary-and-sufficient conditions, and (2) how closely that mathematical object corresponds to preexisting informal intuitions. Like Shannon's formalization of information in bits (independent of semantic meaning) or Turing's formalization of computation (whose match to informal effective procedures remains the Church-Turing thesis rather than a theorem), Link Theory defines a precise graded capability object $I_B(\mathrm{Ag}, F) \in \mathbb{Q} \cap [0, 1]$ without circularly invoking intelligence, understanding, or subjective experience. Theorem 34 proves the internal formal properties of this definition cleanly while keeping the correspondence boundary explicit.

Proved constructively in [`code/proof/Link/OperationalSufficiencyAndNovelty.lean`](../../code/proof/Link/OperationalSufficiencyAndNovelty.lean) and mirrored in [`code/base/operational-sufficiency.ts`](../../code/base/operational-sufficiency.ts):

- **Exact non-circular necessary-and-sufficient (`↔`) characterization:** `SatisfiesOperationalIntelligence spec sys` is defined purely from primitive discrete graph, bounded/metered-VM solver, gap, and integer budget evaluators (zero reference to "intelligence", "mind", "consciousness", or "free will") to capture attaining full capability inside Link's graded spectrum $I_B$ on an operational benchmark `OperationalSpec`, and is proved universally equivalent to four joint pillars:
  1. `C1_SealedExternalGap`: solves the primary sealed benchmark family (`seenTasks`) with non-trivial external gaps under a sealed verifier.
  2. `C2_DescriptionCompression`: fits within the tight program-size cap $B_{\mathrm{dl}}$.
  3. `C3_TractableSearch`: fits within the tight step and working-memory caps $B_{\mathrm{steps}}, B_{\mathrm{mem}}$.
  4. `C4_AdaptiveGeneralization`: generalizes under one shared joint budget to the disjoint held-out unseen family (`unseenTasks`) and recovers after live transition-rule shifts (`shiftedTasks`).
- **Strict four-pillar minimality (exact $4 \times 4$ drop-one diagonal):** Proves constructively that every single pillar is independently necessary and all four jointly exclude every classic counterfeit:
  - Drop `C1` (`(F, T, T, T)`): `unseenOnlyAgent` fails the primary sealed benchmark family (`seenTasks`) while passing `C2`, `C3`, and `C4` on the disjoint unseen and shifted families of `modularOperationalSpec` (paired with `coherenceFollowerAgent` + `unprotectedGoodhartStep` witnessing maximal internal coherence `1` and tampered nominal score `1/1` vs `0/1` real external solutions).
  - Drop `C2` (`(T, F, T, T)`): `memorizedLookupAgent` passes `C1`, `C3`, and `C4` yet blows past $B_{\mathrm{dl}}$.
  - Drop `C3` (`(T, T, F, T)`): `blindTreeAgent` passes `C1`, `C2`, and `C4` (including a genuine polarity-flip tree shift `flippedBinaryTreeProblem`) yet fails $B_{\mathrm{steps}}$ for every fuel setting (`2^k - 1 > k + 1`).
  - Drop `C4` (`(T, T, T, F)`): `frozenRegimeAgent` passes `C1`, `C2`, and `C3` on the initial regime yet scores `0` after a rule shift (`staticFrozenAgent` scores `0` on unseen tasks).
- **Constructive novelty beyond chaining prior known techniques ($L_0^{\ast}$):** Formalizes `ChainedFromLibrary` as the full submonoid $L_0^{\ast}$ of arbitrary finite concatenations of all prior techniques in $L_0$. For every $m \ge 2$ and odd shift `oddShift : Fin (2 * m)`, `priorEvenLibrary` solves every non-trivial task in `priorEvenFamily`, yet every prior technique shifts state by an even offset modulo $2 m$, so any finite sum of them stays even forever and **no finite chaining of any length in $L_0^{\ast}$** can ever solve `novelParityProblem`. The adaptive Link learner discovers `delta = oddShift` from a single unlabeled transition, proves `¬ ChainedFromLibrary L0 [delta]`, extends the library to $L_1$, and solves all $2 m - 1$ unseen novel tasks inside tight $B_{\mathrm{dl}}$.
- **Exact eight-cell model-internal independence:** Constructs executable `TriadChannelSystem` witnesses inhabiting all 8 Boolean cells of `(SolvesNovelProblem, HasNontrivialValence, UsesExternalChoice)`, where `HasNontrivialValence` models a formal internal valence register (not a metaphysical claim about physical consciousness) and `UsesExternalChoice` requires `selectedPlan` to genuinely branch on distinct oracle outputs. In particular, `(true, false, false)` (purely deterministic novel problem solver with zero valence register) and `(false, true, true)` (system with a formal valence register and active external choice stream solving `0` problems) both exist simultaneously, establishing model-internal logical independence across the three channels.

## 7. Scope and Boundaries

- **Scope:** Every theorem above is machine-checked in Lean `4.35.0` using only `[propext, Quot.sound]` (`sorry = 0`, `Classical.choice = 0`, `native_decide = 0`, zero custom axioms), kernel-pinned in `code/proof/Statements.lean`, and mirrored in pure-discrete TypeScript with zero floats, zero PRNGs, and dual-pass bit-identical verification suites.
- **Does not prove:**
  - **General solution to Open Problem 3 or arbitrary unguided curriculum search:** Theorem 33 constructively exhibits `coupledStageExpr k` on the doubling-horizon hierarchy (where bounded enumeration up to `stageDlBudget k = O(log k)` is polynomial in `k`). Necessary and sufficient non-stagnation conditions for arbitrary uncoupled infinite hierarchies remain open.
  - **Continuous Gromov-Hausdorff distortion bounds (Open Problem 9):** Theorem 30 provides constructive partial-morphism bounded local repair and symmetric cost slack for finite discrete worlds, not tight general Gromov-Hausdorff transfer inequalities.
  - **General $k$-way binomial majority in Lean or arbitrary non-i.i.d. noise:** Lean Theorem 32 proves the exact rational 3-way majority trichotomy and `FiniteDist` expectation laws (TypeScript extends to $O(k)$ odd-$k$ majority). Correlated adversarial noise beyond bounded deterministic glitch counts remains outside the i.i.d. model.
  - **Online black-box basin discovery from scratch without a hypothesis set:** Theorem 32's `SafeReversibleBasin` certifies moves across a supplied finite hypothesis set before single-shot irreversible live commits.
  - **Formalization-versus-correspondence equivalence or metaphysical claims about consciousness (the Shannon / Church-Turing boundary):** Theorem 34 proves non-circular necessary-and-sufficient (`↔`) conditions and drop-one minimality *for Link Theory's formal operational criterion*, plus model-internal independence against a formal valence register and external choice stream. Correspondence between any mathematical formalization and every informal association of the English word "intelligence" is a modeling thesis rather than a theorem. Theorem 34 makes no metaphysical claim about physical consciousness or libertarian free will, does not claim that novelty outside a fixed even-shift repertoire $L_0^{\ast}$ captures all of open-ended human mathematical discovery, and does not bypass Lawvere diagonalization (`Link.MinimalKernel.meta_category_lawvere_self_application`), Rice/Gödel incompleteness, Levin search complexity, or Turing computability (including halting and Martin-Löf randomness).

## 8. Verification and Live Demo

```bash
lake --dir code/proof build
pnpm verify -- --suite=parametric-codec-synthesis
pnpm verify -- --suite=approximate-morphism-transfer
pnpm verify -- --suite=autonomous-skill-indexing
pnpm verify -- --suite=exact-rational-stochastic
pnpm verify -- --suite=unified-closed-loop
pnpm verify -- --suite=operational-sufficiency
pnpm demo:hardened
pnpm check:math
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```
