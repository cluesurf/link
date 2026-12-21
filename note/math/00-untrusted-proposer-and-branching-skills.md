# Branching Parameterized Skills and Untrusted-Proposer Firewall

This document specifies Theorems 27 and 28 together with the five capabilities required to mount any external model proposer (such as a large language model wrapper) on top of `@cluesurf/link` without surrendering deterministic soundness, safety, or budget honesty: branching and parameterized skills, an untrusted-proposer firewall, joint oracle and token budgeting, a deterministic environment adapter with alias predicate refinement, and a pure-integer FIPS-180-4 SHA-256 persistent skill store.

## 1. Expressive Parameterized and Branching Skills

Theorem 26 (`Link.RecursiveSelfSpecialization`) closed autonomous compositional synthesis for straight-line, sequential, and counted-repetition skills (`SpecialistExpr`). Real-world workflows additionally require branching on live observations (`if_obs`), fuel-bounded conditional loops (`while_fuel`), and parameterized templates (`param(slot)`) so one verified procedure solves an entire family of distinct targets rather than one fixed target.

### Prefix-Free Kraft-McMillan Encoding

Every `BranchSkillExpr O A` is built from six constructors with exact bit lengths shared identically across Lean `4.35.0` and TypeScript (`bigint`), parameterized by fixed per-action bit width $b_{\mathrm{act}}$ and per-observation bit width $b_{\mathrm{obs}}$ (requiring $b_{\mathrm{act}} \ge \lceil \log_2 \lvert A \rvert \rceil$ and, for observation-using expressions, $b_{\mathrm{obs}} \ge \lceil \log_2 \lvert O \rvert \rceil$ for injective fixed-width coding):

1. **Constructor tags (exact Kraft sum $2^{-2} + 2^{-2} + 4 \cdot 2^{-3} = 1$):**
   - `atom a`: $2 + b_{\mathrm{act}}$ (tag `00`)
   - `seq p q`: $2 + \mathrm{DL}(p) + \mathrm{DL}(q)$ (tag `01`)
   - `param slot`: $3 + \mathrm{eliasGammaBits}(\mathrm{slot})$ (tag `100`)
   - `call idx`: $3 + \mathrm{eliasGammaBits}(\mathrm{idx})$ (tag `101`)
   - `ifObs wantObs thenBr elseBr`: $3 + b_{\mathrm{obs}} + \mathrm{DL}(\mathrm{thenBr}) + \mathrm{DL}(\mathrm{elseBr})$ (tag `110`)
   - `whileFuel guardObs fuel body`: $3 + b_{\mathrm{obs}} + \mathrm{eliasGammaBits}(\mathrm{fuel}) + \mathrm{DL}(\mathrm{body})$ (tag `111`)
2. **Self-delimiting library storage $\mathrm{DL}(L)$ (`branchLibBits`):** One continuation bit per stored expression plus one stop bit, giving $\mathrm{DL}(L) = \lvert L \rvert + 1 + \sum_{e \in L} \mathrm{DL}(e)$ so $\mathrm{DL}([]) = 1$ and every library satisfies Kraft-McMillan ($\sum 2^{-\mathrm{DL}(L)} \le 1$).
3. **Invocation call-site bits (`branchInvocationBits`):** Positioned strictly after the library stop bit, each invocation `(idx, argCount)` pays $3 + \mathrm{eliasGammaBits}(\mathrm{idx}) + \mathrm{eliasGammaBits}(\mathrm{argCount}) + \mathrm{argCount} \cdot b_{\mathrm{act}}$ bits.
4. **Fixed-$m$ two-part family Minimum Description Length (MDL) (`branchFamilyTotalMdlBits`):** For a known family size $m = \lvert \mathrm{invocations} \rvert$ supplied out-of-band (matching the fixed-$m$ `.atom`-tagged flat baseline $m \cdot \mathrm{flatBits}(b_{\mathrm{act}}, k)$ where any shared $\mathrm{eliasGammaBits}(m)$ header cancels identically on both sides):

$$\mathrm{branchFamilyTotalMdlBits}(b_{\mathrm{act}}, b_{\mathrm{obs}}, L, \mathrm{inv}) = \mathrm{branchLibBits}(b_{\mathrm{act}}, b_{\mathrm{obs}}, L) + \sum_{(\mathrm{idx}, r) \in \mathrm{inv}} \mathrm{branchInvocationBits}(b_{\mathrm{act}}, \mathrm{idx}, r).$$

## 2. Theorem 27 (`Link.branching_parameterized_skills_sound_and_compress`)

Proved constructively in [`code/proof/Link/BranchingParameterizedSkills.lean`](../../code/proof/Link/BranchingParameterizedSkills.lean) with zero `sorry`, zero `Classical.choice`, zero `native_decide`, and zero custom axioms, kernel-pinned in `code/proof/Statements.lean` and audited in `code/proof/Axioms.lean`:

- **Total fuel- and depth-bounded execution soundness:** For any deterministic action graph `G`, observation map `obs`, skill library `lib`, argument frame `args`, recursion depth `depth`, and `BranchSkillExpr`, if `execBranchSkill` returns `some (sFinal, trace)`, then `execActions G s0 trace = some sFinal`, and whenever `P.desired sFinal = true`, `isValidPlan P trace = true`. Single-atom `whileFuel` loops obey `trace.length <= fuel`.
- **Observation-gated early exit (`countdownLoop`):** For every $n \le \mathrm{fuel}$ (including strict $n < \mathrm{fuel}$ where excess fuel would crash on the dead transition at state $0$), `countdownLoop fuel` halts cleanly via `countdownObs 0 = false` at state $0$ with exact cost $n$ and valid trace length $n$.
- **Strict branching separation (`branchingGateWorld`):** On a three-state gate world whose two start states have `desired = false` and emit opposing observations (`true` vs. `false`), a single `ifObs` skill solves both starts (`[.goLeft]` and `[.goRight]`), while no straight-line action list of any length solves both starts simultaneously.
- **Parameterized template family compression (`targetTaskWorld`):** For every family size $m \ge 3$ (so every injective action width satisfies $b_{\mathrm{act}} \ge \mathrm{natBitWidth}(m + 2) \ge 3 \ge 2$), one single-parameter library template `[targetTemplate m]` solves every distinct target in `Fin m` with exact cost $5$ instead of memorizing a separate hardcoded sequence per target (while cross-target plans fail), and strictly beats $m \cdot \mathrm{flatBits}(b_{\mathrm{act}}, 5)$ under full two-part family MDL for every $b_{\mathrm{act}} \ge 2$ and every $b_{\mathrm{obs}} \in \mathbb{N}$:

$$\mathrm{branchLibBits}(b_{\mathrm{act}}, b_{\mathrm{obs}}, [\mathrm{targetTemplate}\ m]) + m \cdot \mathrm{branchInvocationBits}(b_{\mathrm{act}}, 0, 1) < m \cdot \mathrm{flatBits}(b_{\mathrm{act}}, 5).$$

- **Fail-closed negative controls:** Out-of-bounds parameter slots (`args.length <= slot`), out-of-bounds library calls (`lib.length <= idx`), and exhausted call depth (`depth = 0`) all evaluate to `none`, and zero-fuel `countdownLoop 0` halts cleanly on `countdownWorld (n + 1)` without reaching the goal.

## 3. Theorem 28 (`Link.untrusted_proposer_firewall_sound_monotone_and_oracle_free`)

External language models can propose useful multi-step plans quickly, yet they hallucinate invalid moves, propose routes that cross dangerous intermediate states even when start and goal states look safe, and burn repeated API calls and tokens on recurring workflows. Treating any external model strictly as an **untrusted proposer** behind a deterministic verifier firewall solves all three failure modes: every candidate must pass all-prefix safety and goal verification before execution or storage, verified skills run locally at zero oracle cost on future tasks, tampered snapshots fail closed on reload, and stale skills are evicted automatically when environment rules shift.

Proved constructively in [`code/proof/Link/UntrustedProposerFirewall.lean`](../../code/proof/Link/UntrustedProposerFirewall.lean) with zero `sorry`, zero `Classical.choice`, zero `native_decide`, and zero custom axioms, kernel-pinned in `code/proof/Statements.lean` and audited in `code/proof/Axioms.lean`:

- **Firewall soundness with all-prefix viability:** For arbitrary unverified candidate lists from any untrusted proposer, `firstAdmittedProposal P V actionBits maxBits cands = some plan` implies `isSafeValidPlan P V plan = true`, `isValidPlan P plan = true`, `flatBits actionBits plan.length <= maxBits`, all-prefix intermediate viability ($\forall k \le \lvert \mathrm{plan} \rvert$, the state reached after `plan.take k` exists and satisfies `V sk = true`), and coupled final goal reachability (`P.desired s' = true` and `V s' = true`). A concrete 3-state `bridgeHazardProblem` negative control (`V 0 = true`, `V 2 = true`, intermediate `V 1 = false`) passes endpoint validity (`isValidPlan = true`) yet is rejected by `isSafeValidPlan = false` and `firstAdmittedProposal = none` for every budget.
- **Monotone capability and hallucination immunity:** Across arbitrary round-indexed proposers and rounds $t_1 \le t_2$, `libraryCapability` is monotonically non-decreasing. Under any 100%-hallucinating proposer whose candidates all fail `isSafeValidPlan`, the skill library remains exactly `initLib` for every round $t$. Under a noisy proposer with leading hallucinations (`noisyBatchProposer`), Round 0 lifts capability strictly from $0$ to $1$.
- **Joint oracle/token budget collapse:** Under any joint cost weights `(oracleCallWeight, tokenWeight, localStepWeight)` with positive oracle or token weight and batch size $N \ge 2$, solving Task 1 via the proposer and Tasks $2 \dots N$ via the cached verified skill strictly reduces total cost compared to querying the proposer on every task:

$$\mathrm{cachedFirewallTotalCost}(w, N, T, L) < \mathrm{rawProposerTotalCost}(w, N, T, L).$$

  On a concrete $N$-task batch (`N >= 2`) with a leading hallucinated plan (`isSafeValidPlan regime0Problem regimeViable regime1Plan = false`), `dispatchBatchWithProposer` rejects the hallucination, promotes `regime0CachedPlan`, solves all $N$ tasks with `oracleCallsUsed = 1 < N`, and ends with `finalLib = [regime0CachedPlan]`.
- **Tamper-evident persistence and live shift eviction:** `loadSkillEnvelope (saveSkillEnvelope skills) = some skills`, every saved skill envelope whose digest mismatches `skillRecordDigest env.skills` returns `none`, and `dispatchWithEviction` executes a cached plan locally with `0` oracle calls on `regime0Problem` while refusing execution and evicting the stale cache (`executed = false`, `evicted = true`, `cacheAfter = []`) under a live regime shift (`regime1Problem`).

## 4. TypeScript Runtime and Live Demo

- **Branching and Parameterized Skills ([`code/base/branching-parameterized-skills.ts`](../../code/base/branching-parameterized-skills.ts)):** Mirrors `BranchSkillExpr` with iterative Kraft-McMillan two-part MDL (`computeBranchSkillBits`, `computeParameterizedFamilyMdlReport`) and an explicit-stack interpreter (`executeBranchSkill`). Execution enforces pre-admissibility `isActionSafe` checks, a non-progressing `while_fuel` loop guard, a deterministic `maxControlSteps` control-flow cap, and collision-free `canonicalValueKey` hashing (fail-closed on cycles and non-plain objects). Synthesis adds automatic structural anti-unification (`antiUnifyTracesToParameterizedSkill`, extracting reusable parameterized templates from solved traces) and observation-conditioned branch synthesis (`synthesizeBranchingGateSkill`).
- **Untrusted-Proposer Firewall and Persistent SHA-256 Store ([`code/base/untrusted-proposer-firewall.ts`](../../code/base/untrusted-proposer-firewall.ts)):** Provides vendor-agnostic `UntrustedModelProposer` and `AsyncUntrustedModelProposer` contracts paired with `ProposerFirewallAgent` and `VerifiedTaskEnvironment`. Includes exact `JointOracleBudget` billing across oracle calls, tokens, and local steps, alias-contradiction predicate refinement (`ObservationPredicateSpec`, splitting look-alike observations when outcomes diverge), Blum-Hardt monotone holdout gating (`verifyMonotoneSuiteLift`, blocking regressions and unsafe actions on held-out tasks), cascade-safe `call(skillIndex)` eviction remapping (re-indexing surviving skill calls whenever an earlier skill is evicted), and a pure-integer FIPS-180-4 UTF-8 `sha256HexUtf8` content-addressed `ContentAddressedSkillStore` with fail-closed tamper and schema rejection.
- **Three-Session End-to-End Demo ([`task/demo-proposer-firewall.ts`](../../task/demo-proposer-firewall.ts), `pnpm demo:proposer-firewall`):**
  - **Session 1:** Resolves an aliased error observation via verified predicate splitting, rejects hallucinations and destructive actions (`0` unsafe executions), and automatically anti-unifies solved traces into a reusable parameterized template.
  - **Session 2:** Rejects a single-character tampered snapshot, reloads the verified SHA-256 store into a fresh offline agent, and solves four unseen targets with `0` oracle calls and `0` tokens.
  - **Session 3:** Detects a live API shift (`verify_health` to `verify_health_v2`), evicts the stale template safely without running destructive actions, and recovers cleanly.

## 5. Scope and Boundaries

- **Scope:** Proves constructive finite-horizon and parameterized theorems in Lean `4.35.0` for fuel- and depth-bounded branching/parameterized skill execution, Kraft-McMillan two-part family MDL compression, untrusted-proposer all-prefix safety screening, monotone capability growth, joint oracle/token cost collapse, tamper-evident envelope round-tripping, and live shift eviction. Mirrors every invariant in pure-discrete TypeScript with zero floats, zero PRNGs, and zero external dependencies.
- **Does not prove:**
  - **Automatic synthesis inside Lean `BranchingParameterizedSkills`:** Structural anti-unification and observation-conditioned `if_obs` synthesis are implemented and verified in TypeScript, while Lean Theorem 27 proves execution soundness, separation, compression, and fail-closed controls.
  - **Variable-length self-delimiting invocation lists without out-of-band $m$:** `branchFamilyTotalMdlBits` is prefix-free conditioned on a fixed family size $m = \lvert \mathrm{invocations} \rvert$ matching the fixed-$m$ flat baseline, and internal `.call idx` forwards the ambient `args` frame unchanged (binding occurs at top-level invocation).
  - **Cryptographic collision resistance inside Lean:** Lean `skillRecordDigest` is a pure-`Nat` polynomial checksum (non-injective on unbounded `Nat` payloads). Cryptographic integrity is implemented in TypeScript via pure-integer FIPS-180-4 SHA-256 (`sha256HexUtf8`).
  - **Constant-overhead multi-skill library scan in `cachedFirewallTotalCost`:** Lean `cachedFirewallTotalCost` models single-skill constant-overhead reuse (`|lib| = 1`) without charging extra local steps for Task-1 rejected-candidate screening or multi-skill linear scanning (`|lib| > 1`). The TypeScript runtime bills all local verification and parameter-discovery steps explicitly.
  - **Live LLM API accuracy or out-of-process OS sandboxing:** An external LLM proposer wrapper plugs into `UntrustedModelProposer` / `AsyncUntrustedModelProposer` and remains strictly untrusted. The firewall guarantees zero unsafe executions and zero capability regressions inside the modeled `VerifiedTaskEnvironment`, while real-world host commands still require OS/container isolation and faithful `isActionSafe` / `isViable` guards.

## 6. Verification and Live Demo

```bash
lake --dir code/proof build
pnpm verify -- --suite=branching-parameterized-skills
pnpm verify -- --suite=untrusted-proposer-firewall
pnpm demo:proposer-firewall
pnpm check:math
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```
