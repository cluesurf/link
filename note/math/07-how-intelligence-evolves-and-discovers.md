# How Intelligence Evolves and Discovers

This note outlines the scientific methodology behind Link's minimal discrete model of general intelligence (defined as resource-bounded problem-solving capability), the four exhaustive structural levers that compress discovery cost, five mathematical traps that stall evolution alongside their Base v2 escapes, and the falsifiable `E0 → E9` scaffolding-removal ladder.

## 1. The Shannon-Turing Methodology

Information theory and computability did not emerge by cataloging thirty engineering heuristics or imitating biological tissue. Both isolated the **minimal mathematical invariant** shared across every realization of the phenomenon, proved exact **conservation and impossibility walls**, and refined the base whenever a counterexample broke it.

Applying that exact discipline to intelligence separates three distinct distances on any discrete action-game space `(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)`:

1. **Surface distance `d_S(s, g)`**: raw observational or syntactic discrepancy (symmetric, blind to bottlenecks and one-way traps).
2. **Transformational distance `d_T(s, g) = d*(s, g)`**: minimum primitive execution cost along any admissible trajectory (or minimax `r`-plausible contingent policy tree `π` under partial observation), living in the discrete Lawvere quantale `ℕ ∪ {∞}` (or viability-collapsed `Q_viable = (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` and Pareto antichain quantale `𝒫_↑(Q_viable)`).
3. **Discovery cost `d_C(A, P)`**: exact integer work `(B_steps, B_mem, B_dl)` an agent `A` expends to discover and verify a valid solution `π` to problem `P`.

An agent rarely alters the external transition laws (`d_T`), and surface proximity (`d_S`) routinely misleads it. **Intelligence is the structured compression of discovery cost `d_C` across unseen problem families `F` under pure integer budget `B = (B_steps, B_mem, B_dl)`, measured by the exact rational capability frontier `I_B(A, F)`.**

## 2. The Four Exhaustive Discovery Levers

By exact finite adaptive No-Free-Lunch conservation (Theorem 2.4), no non-repeating deterministic solver beats blind enumeration on uniformly permuted unstructured problems. Every above-chance gain exploits domain regularity through four distinct Base v2 levers:

| Lever | Base v2 Mechanism | Cost Reduced | Mathematical Guarantee |
| --- | --- | --- | --- |
| **1. Quotient and Distinction (`q_G`)** | Goal-indexed factored quotients over `P_DSL`, coinductive Moore `Merge`, immediate `k = 1` `Split` | Effective state space (`|S| → |S / ∼_bisim|`, linear `O(K · |Z_obj|)` across objects) | Unique coarsest weighted Lawvere bisimulation preserving `(G, dom, w)` and `≤ |S| − 1` splits on finite `S` |
| **2. Asymmetric Geometry and Ranked Belief (`Φ, β, π`)** | Forward/reverse `[N][K]` landmarks, modular cyclic `(θ(y) − θ(x)) mod m` (plus planned integer max-plus nets), Spohn beliefs `β ∈ [S_disc, Cost]`, contingent policy trees `π` | Search branching (`O(b^d)` toward guided descent) and noise/active-sensing deadlock | Exact Lawvere-Yoneda isometry with `∞` via `∸`, `k = 1` on `C_n`, and non-collapse under finite sensor faults |
| **3. Path and Combinator Compression (`Compose` on `L`)** | Plotkin AST anti-unification into parameterized/recursive combinators under integer Kraft weights + 2-competitive Online Ski-Rental | Description length `DL_L(π)` and search depth `H → H / k` | Levin amplification `2^{ΔDL}` inside `DL_L ≤ log_2(B / t) − 1`, `≤ (2 − 1 / C_discover) · OPT` online rental, and `L_k < L_F^k` rollout compression |
| **4. Certified Congruence and Analogy (`Equate` and Transfer)** | Stratified Certified vs Refutable `Equate` (bounded integer E-Graph) + equivariant morphisms `g ∘ φ = φ ∘ f` | **True primitive execution cost `C_exec`** and cross-domain transfer cost | Unique lever producing genuine execution shortcuts (`C_exec(γ') < C_exec(γ)`) without unsound operator deletion |

### Falsification Protocol for Missing Primitives

The four-lever Base v2 hypothesis stays continuously open to falsification:

1. **Ground-Truth Procedural Suite**: evaluate across structurally diverse domains where exact optimal policies and minimal weighted bisimulations are known (directed asymmetric cycles `C_n`, noisy multi-object `64 × 64` occluded scenes, Two-Curtain active sensing, XOR/relational hidden-predicate worlds, Towers of Hanoi, equational string rewriting, finite-group Cayley graphs, and simultaneous vs sequential multi-agent games).
2. **Exact Integer Knockout Ablation**: every component must demonstrate strictly positive integer held-out effect `Δ_ko = solved(do(on)) − solved(do(off)) > 0` under equal compute budgets against equal-budget baselines (`GreedySurfaceBaseline`, `SymmetricL1Baseline`).
3. **Obstruction Hunting**: whenever a verifiable domain exposes an irreducible gap, either upgrade the minimal base cleanly (introducing Spohn ranked beliefs, contingent policy trees, coinductive Moore refinement, modular coordinates, `P_DSL`, and 1-bit Blum-Hardt readout isolation) or prove an explicit impossibility wall (such as the Adversarial Determinism Minimax Obstruction on Matching Pennies and Stackelberg games, or Matoušek's 1996/1997 `L_∞` walls).

## 3. Five Mathematical Traps and Base v2 Escapes

Learning and evolutionary loops stall (`ΔI_B → 0`) from five concrete failure modes, each paired with a formal Base v2 escape:

### Trap 1: Fixed-Distribution Saturation
Optimizing over any static training set over-specializes to that finite distribution.
- **Escape (Deterministic Co-Evolving Distinguishing Families):** couple the frontier with a deterministic parameterized challenge enumerator `G(θ)` over bounded grid `Θ_B` (zero random seeds). Accept independently admissible challenges with `0 < passCount(P) < |ℱ_front|` minimizing exact integer frontier split imbalance `|2 · passCount(P) − |ℱ_front||`, while keeping held-out `F_eval` strictly isolated.

### Trap 2: The Stepping-Stone Trap
Greedy scalar selection (`width = 1`) discards zero-immediate-utility primitives before pairwise composition unlocks a jump.
- **Escape (Protected Champion + Exact Bitmask Pareto Frontier):** keep a strictly non-regressing champion `A*` alongside a bounded width-`W ≥ 2` frontier over exact integer vectors `(solvedCount, −totalSteps, −libraryDL, solvedBitmask)`. Any specialist solving a unique task bit survives automatically for cross-branch transfer.

### Trap 3: Library Bloat and Negative Amortization
Accumulating rare combinators enlarges Kraft code lengths and search branching across all `N − n` non-using tasks.
- **Escape (2-Competitive Online Ski-Rental + Full Corpus Bloat Tax):** crystallize a combinator only when cumulative missed savings reach `C_discover` AND empirical frequency clears the bloat floor `p_use > Δc_bloat / (Δc_use + Δc_bloat)`, enforcing exact integer Kraft weights and separating `c`-optimal search (`g_c + h_q`) from `DL_L` synthesis strictly.

### Trap 4: The Ontology Ceiling
Parameter tuning produces **variations**. Macro composition and local splits produce **innovations**. Genuine conceptual leaps require **transformations** that invent new relational predicates, cyclic coordinates, or algebraic laws across domains.
- **Escape (Three-Stage Framework Discovery Loop):**
  1. *Compositional `P_DSL` Synthesis*: synthesize relational, spatial-stencil, aggregate, and temporal-latch predicates in ascending `DL(p)` directly from observable contradictions (with zero `predicateCatalog`).
  2. *Plotkin Structural Anti-Unification*: extract shared equivariant skeletons `g ∘ φ = φ ∘ f` and recursive parameterized combinators across verified multi-domain traces.
  3. *Exact Integer `do`-Ablation Science*: run controlled knockout and cross-domain knock-in interventions (`Δ_ko`, `Δ_ki^{src}`, `Δ_ki^{tgt}`) before promoting any new module into the lineage archive.

### Trap 5: Goodhart Verifier Tampering and Adaptive Holdout Overfitting
Writable verifiers allow trivial collapse (`E_triv ≡ pass`), and even write-isolated static holdout sets overfit in `T = O(n_eval)` adaptive rounds if per-task bitmasks or scalar scores leak back to the optimizer.
- **Escape (Write-Isolated + Readout-Isolated Protected Kernel):** execute every candidate as pure data-encoded IR inside a fuel-metered and memory-metered VM under integer budget `B = (B_steps, B_mem, B_dl)` (enforced via cooperative same-realm `#private` guards and `createFuelMeteredStep` in reference TypeScript, and out-of-process WASM/VM sandboxing for untrusted code), using either **1-Bit Blum-Hardt Deterministic Ladder readout** (`promoted ∈ {0, 1}` at margin `Δ`, `(T + 1)^K` transcripts) or **single-use disjoint procedural holdout batches**.

## 4. The Experimental Rediscovery Ladder

Rather than claiming open-ended evolution solves itself in one leap, Link tests every upgrade along a falsifiable scaffolding-removal ladder (`E0 → E9`):

| Stage | External Scaffolding Removed | Falsifiable Success Criterion |
| --- | --- | --- |
| `E0` | None (full Base v2 reference architecture) | Baseline held-out `I_B(A, F_eval)` frontier across all ground-truth benchmark families |
| `E1` | Hand-crafted search heuristics removed | `[N][K]` landmarks and modular cyclic coordinates (plus planned integer max-plus potentials) beat `GreedySurfaceBaseline` and `SymmetricL1Baseline` |
| `E2` | Hand-crafted macros and rewrites removed | Plotkin AST `Compose` (2-competitive Ski-Rental) and Certified `Equate` rediscover combinators and execution shortcuts |
| `E3` | Hand-crafted state features and catalogs removed | Zero-catalog `P_DSL` CEGAR + coinductive Moore refinement rediscover factored weighted bisimulations (including XOR and paired 2-cycles) |
| `E4` | Hand-crafted active-sensing policies removed | Spohn ranked beliefs `β` and contingent policy trees `π` solve noisy occluded multi-object worlds and Two-Curtain active sensing |
| `E5` | Hand-crafted curriculum removed | Deterministic `G(θ)` co-evolution + Bitmask Pareto frontier drive rising held-out `I_B` without stagnation |
| `E6` | Single-domain training removed | Plotkin anti-unification transfers verified predicates and parameterized combinators zero-shot to withheld domains |
| `E7` | Fixed solver configuration removed | Fuel-metered 1-bit Blum-Hardt `ProtectedKernel` promotes strict `I_B(A') > I_B(A) + Δ` (`Δ > 0`) upgrades (with integer-count Rust and browser harnesses using `>=` at `ladder_margin = 1` to enforce strict `+1` solved-task gains) while blocking `100%` of tamper mutants and adaptive overfitting across `T = 250` rounds |
| `E8` | External algorithmic priors minimized | Middle-out discrete program synthesis rediscovers search, memory, and control primitives from minimal IR inside the Incremental Conditional-Complexity Bridge |
| `E9` | High-level runtime replaced | Clean-ancilla `U_f` compilation (`U_f^3 = I`) with Bennett pebbling metered inside `B` verifies reversible ternary realizability |

Every transition `E_k → E_{k+1}` carries an explicit discrete pass criterion on held-out procedural suites and an explicit falsification condition.
