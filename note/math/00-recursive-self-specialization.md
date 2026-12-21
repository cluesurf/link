# Autonomous Recursive Self-Specialization and Six-Scale Explorer

This document specifies Theorem 26 (`Link.RecursiveSelfSpecialization`), the pure-discrete TypeScript and Rust/WebGPU compositional scaling laboratory, and Mode 4 (`Six Scales`) of the interactive browser explorer.

## 1. Beyond Fixed Candidate Pools

Theorem 25 (`Link.UniversalProblemSolver`) established that a single domain-agnostic solver can choose a compact specialized program from a supplied pool. Theorem 26 removes the supplied-pool assumption: the solver discovers base plans with the universal solver (`universalBfsSearch` / `solveUniversalProblem`), promotes verified skills into an append-only library, synthesizes new compositional programs over primitive actions and library calls, and gates promotion with exact Kraft-McMillan prefix-free two-part Minimum Description Length (MDL) accounting.

## 2. Prefix-Free Kraft-McMillan Encoding

To prevent a solver from cheating compression by smuggling hidden bit boundaries or leaving saved skills unbilled, both the skill library and every calling program must be self-delimiting (uniquely decodable without out-of-band separators, obeying Kraft-McMillan $\sum 2^{-\mathrm{DL}} \le 1$) and billed together. Every compositional specialist expression `SpecialistExpr A` is built from four constructors (`atom`, `seq`, `repeatN`, `call`) with exact bit lengths shared identically across Lean `4.35.0`, TypeScript (`bigint`), and Rust (`u128`), parameterized by fixed per-action width $b_{\mathrm{act}}$ (bits per primitive action):

1. **Elias-gamma integer length:** $\mathrm{eliasGammaBits}(n) = 2 \cdot \lfloor \log_2(n + 1) \rfloor + 1$ (self-delimiting integer code with exact Kraft sum $1$).
2. **Call-site expression bits $\mathrm{DL}(e \mid L)$ (`specialistBits`):**
   - `atom a`: $2 + b_{\mathrm{act}}$
   - `seq p q`: $2 + \mathrm{DL}(p) + \mathrm{DL}(q)$
   - `repeatN k p`: $2 + \mathrm{eliasGammaBits}(k) + \mathrm{DL}(p)$
   - `call idx`: $2 + \mathrm{eliasGammaBits}(\mathrm{idx})$
3. **Library storage bits $\mathrm{DL}(L)$ (`libraryBits`):** Each stored skill of length $m$ pays $\mathrm{eliasGammaBits}(m) + m \cdot (2 + b_{\mathrm{act}})$ (using the `.atom`-tagged flat action sequence convention $\mathrm{flatBits}(b_{\mathrm{act}}, m) = m \cdot (2 + b_{\mathrm{act}})$). The full library adds one continuation bit per entry plus one stop bit, giving $\mathrm{DL}(L) = \lvert L \rvert + 1 + \sum_{s \in L} \mathrm{libraryEntryBits}(s)$ so $\mathrm{DL}([]) = 1$ and every `(lib, expr)` pair satisfies Kraft-McMillan ($\sum 2^{-\mathrm{totalMdlBits}} \le 1$).
4. **Two-part unconditional MDL:** $\mathrm{totalMdlBits}(L, e) = \mathrm{DL}(L) + \mathrm{DL}(e \mid L)$.

## 3. Theorem 26 (`Link.recursive_self_specialization_curriculum_scaling`)

Proved constructively in [`code/proof/Link/RecursiveSelfSpecialization.lean`](../../code/proof/Link/RecursiveSelfSpecialization.lean) with zero `sorry`, zero `Classical.choice`, zero `native_decide`, and zero custom axioms, kernel-pinned in `code/proof/Statements.lean` and audited in `code/proof/Axioms.lean`:

- **Soundness and monotone skill library:** Every expression returned by `synthesizeComposedSpecialist` obeys `specialistBits <= maxBits` and evaluates to a verified plan (`isValidPlan = true`). Appending any promoted skill via `promoteSkill lib newPlan` preserves `evalSpecialist` for every previously valid expression.
- **Unbounded curriculum escalation and multi-stage `.seq` composition:** On `curriculumChainWorld d k` (block length $d \ge 2$ repeated $k \ge 1$ times for horizon $k \cdot d$, with genuine `HasGap`), Stage 1 is genuinely discovered by `universalBfsSearch (List.finRange d) stage1 (d + 1) = some (blockPlan d)`. After promoting `blockPlan d` into `lib1`, for every $d \ge 2$ and $k \ge 2$, `synthesizeComposedSpecialist` discovers `.repeatN k (.call 0)` solving `curriculumChainWorld d k` at exact cost $k \cdot d$, strictly beating `.atom`-tagged flat bits at the call site for every $b_{\mathrm{act}} \ge 1$ and strictly beating flat bits under full two-part unconditional MDL for every $k \ge 3$ and $b_{\mathrm{act}} \ge 2$ (including the tight corner $d = 2, k = 3, b_{\mathrm{act}} = 2$ where $23 < 24$). Promoting Stage 2 into `lib2` further verifies multi-stage `.seq (.call 1) (.call 0)` as a candidate solving `curriculumChainWorld d 3` at exact cost $3 \cdot d$.
- **Actual candidate-pool scaling (vs. open-loop sequences):** For every $d \ge 2$ and $k \ge 2$, the actual generated candidate pool has size $\lvert \mathrm{generateSpecialistCandidates}(\mathrm{Fin}\ d, \mathrm{lib}_1, k) \rvert = d + k + 2$, strictly beating open-loop flat move-sequence enumeration $d^{k \cdot d}$ (see Section 5 for the closed-loop pruned BFS contrast):

$$d^d + \lvert \mathrm{generateSpecialistCandidates}(\mathrm{Fin}\ d, \mathrm{lib}_1, k) \rvert < d^{k \cdot d}.$$

- **Fail-closed negative controls:** Out-of-bounds calls (`idx >= lib.length`) evaluate to `none`. For every $d \ge 1$ and every $b_{\mathrm{act}} \in \mathbb{N}$, wrapping a single block in `.repeatN 1 (.call 0)` strictly exceeds flat bits under two-part MDL (`passesTwoPartMdlCompression = false`). On any dead-end problem (`desired := fun _ => false`), `synthesizeComposedSpecialist` returns `none` for every library and budget.

## 4. Runtime Scaling Lab and Six-Scale Explorer

- **TypeScript Scaling Lab ([`code/base/recursive-self-specialization.ts`](../../code/base/recursive-self-specialization.ts)):** Mirrors `SpecialistAst`, Elias-gamma `eliasGammaBits`, Kraft-McMillan `computeLibraryBits`, bottom-up `synthesizeComposedSpecialist` (clamping feasible repeat counts from `maxDescriptionBits` before allocating AST nodes), two-skill autonomous composition (`seq(repeat(a, call(0)), repeat(b, call(1)))`), and `AutonomousCurriculumSpecializer` with bounded LRU caching and live world-shift eviction. At block length $d = 3$, Stage 1 ($k = 1$) honestly reports `twoPartCompressedStrictly = false`, while $k = 4, 8, 16, 32$ achieve `+19 bits`, `+65 bits`, `+159 bits`, and `+349 bits` of net two-part unconditional savings in `pnpm demo:scaling-lab`.
- **Rust and WebGPU WGSL ([`code/rust/src/specializer.rs`](../../code/rust/src/specializer.rs), [`code/rust/src/shaders.rs`](../../code/rust/src/shaders.rs)):** Zero-dependency pure-integer Rust engine mirroring exact Elias-gamma two-part MDL and deterministic min-heap Dijkstra (`ProceduralBlockWorld::solve_object_level`). Pairs with the 6th pure-integer 2D-dispatched WebGPU compute shader `SPECIALIST_EVAL_MDL_WGSL`, which evaluates packed candidate action programs with full overflow-safe `u32` and `arrayLength` bounds checks and exact linear MDL-weighted cost `dl_bits * mdl_weight + total_exec_cost`, scored live inside `synthesize_composed_specialist_bounded` via bit-exact `emulate_specialist_eval_mdl_wgsl`.
- **Interactive Six-Scale Browser Explorer ([`view/problem-space-explorer.html`](../../view/problem-space-explorer.html)):** Mode 4 (`Six Scales`, shortcut `4`) lets visitors step interactively (`Prev`, `Next`, `Play/Pause`, `ArrowLeft`/`ArrowRight`, `Space`) through Object, Sensor, Belief, 12-Channel Abstraction, Zero-Hint Orbital Relay Analogy, and Meta Self-Specialization views. Includes live failure-mode toggles (1/2/3-bit sensor glitch breakdown, Irreversible Vial vs. Destructive Box trap, and Live World Shift eviction) plus Retina PNG and SVG export.

## 5. Scope and Boundaries

- **Scope:** Proves constructive finite-horizon and parameterized theorems in Lean `4.35.0` for bottom-up compositional AST synthesis, append-only library monotonicity, Kraft-McMillan prefix-free Elias-gamma call-site and two-part MDL compression, multi-stage `.seq` composition, bridged open-loop candidate-pool scaling, and fail-closed anti-bloat and unsolvable controls. Mirrors the exact encoding in pure-discrete TypeScript and zero-dependency Rust/WGSL.
- **Does not prove:**
  - **Closed-loop exponential separation on `curriculumChainGraph`:** The $d^{k \cdot d}$ bound compares compositional candidate enumeration against open-loop flat action-sequence enumeration (closed-loop pruned BFS on `curriculumChainGraph` expands $k \cdot d + 1$ nodes because invalid actions return `none`).
  - **Zero-cost live global optimality certification:** Running a synthesized specialist at `0` object-level graph expansions still executes $O(\mathrm{candidates} \cdot \mathrm{horizon})$ transition rollouts inside `verifyPlanOnProblem` to certify legality, viability, and goal reachability, and does not certify global optimality on arbitrary unseen graphs without an explicit reference optimal cost.
  - **Unbounded Turing-complete program synthesis:** `SpecialistExpr` covers finite straight-line, sequential, counted-repetition, and library-call plans (not conditional branching loops, arbitrary recursion, or bypassing Levin/Rice/Gödel incompleteness walls).
  - **Linear vs. exponential WGSL scoring:** `SPECIALIST_EVAL_MDL_WGSL` computes an exact integer linear MDL-weighted cost `dl_bits * mdl_weight + total_exec_cost` inside `u32` bounds rather than exponential Levin work $t \cdot 2^{\mathrm{DL}}$.

## 6. Verification and Live Demo

```bash
lake --dir code/proof build
pnpm verify -- --suite=recursive-self-specialization
pnpm demo:scaling-lab
pnpm check:rust
pnpm check:math
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```
