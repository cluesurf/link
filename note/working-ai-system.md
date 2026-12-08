# Building a Working General AI System From Link

This blueprint maps the engineering path from `@cluesurf/link`'s strictly discrete **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)) to a GPU-accelerated, continually evolving general AI system for coding, formal mathematics, noisy multimodal control, tool use, and grounded communication.

## 1. Architectural Contrast With Existing Paradigms

Modern LLMs amortize statistical patterns across vast text and code corpora into frozen floating-point weights, yet suffer structural bottlenecks: static post-training weights with no permanent online skill acquisition, symmetric token correlation instead of directed problem geometry `d*(s, G)`, no native independent evidence boundary `(E, B)` or contradiction splitting, repeated chain-of-thought re-derivation instead of combinator and E-Graph compression, and floating-point non-determinism.

Link preserves Base v2's 100% discrete, zero-PRNG architecture (`(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)`, `(E, B)`, `(q_G, T̂, L, Φ)`, two dual moves, two kernel control laws, and self-application) and scales it to `|S| = 2^{1,000,000}` factored domains across five concrete layers.

## 2. Five-Layer Working AI Architecture

```text
+-------------------------------------------------------------------------+
| LAYER 5: CONTINUOUS SANDBOXED EVOLUTION DAEMON (ProtectedKernel)        |
|  - Pure data-encoded candidate IR + unbypassable integer fuel meter     |
|  - Champion A* + Bitmask Pareto Stepping-Stone Frontier (width 8..64)   |
|  - 1-Bit Blum-Hardt Deterministic Ladder OR single-use fresh holdouts   |
|  - Deterministic G(theta) co-evolution + exact integer do-ablations     |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 4: MULTIMODAL & LANGUAGE COMPILER (Parse/Render + Graded E)       |
|  - Discrete Event / SparseGraph adapters for ASTs, text, vision, audio  |
|  - Graded Evidence stack: V0 formal -> V1 sandbox -> V2 invariants      |
|    -> V3 calibrated external preference (strictly isolated from V0)     |
|  - Ranked-belief ambiguity detection: query when |B_0(beta)| > 1        |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 3: DUAL-MOVE REASONING & CONTROL LAWS (Rust Multi-Thread)         |
|  - Law 1: Viability-Kernel Gate (Win(G_viable) in (N x_lex N_inf^m)U{T})|
|  - Law 2: Budget-Normalized Marginal Return + immediate k = 1 Split     |
|  - Contingent policy tree search + phase-resumed Levin enumeration      |
|  - Move 1: P_DSL Split + coinductive Moore Merge preserving (G, dom, w) |
|  - Move 2: Plotkin Compose (2-comp Ski-Rental) + Stratified Equate      |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 2: GPU DISCRETE TROPICAL & RANKED-BELIEF ENGINE (Rust wgpu/WGSL)  |
|  - 2D-dispatched WGSL kernels respecting 65,535 workgroup limits        |
|  - [N][K] node-major forward + reverse landmarks + modular cyclic coords|
|  - Guarded Cost32 arithmetic ((N-1)*max_w < INF) + bit-exact CPU parity |
|  - Sparse per-action CSR Spohn ranked-belief atomicMin relaxation       |
|  - Arbitrary-width tiled u32 Bitmask Pareto frontier shader             |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 1: FACTORIZED PRODUCT QUOTIENTS & SPOHN RANKED BELIEFS            |
|  - SparseGraph<NodeId, SymbolId, SlotMask> (linear O(K * |Z_obj|))      |
|  - Factored goal-indexed quotient q_G = (q_1, ..., q_m) over P_DSL      |
|  - Spohn ranked beliefs beta : Z -> N U {inf} normalized by Cost.monus  |
+-------------------------------------------------------------------------+
```

## 3. Closing the Five Real-World Scaling Walls

### Wall 1: Combinatorial State Explosion (`|S| = 2^{1,000,000}`)
Flat state tables blow up exponentially (`|Z_obj|^K`) on codebases, `64 × 64` multi-object scenes, or structured dialogue.
- **Base v2 Solution**: represent states as sparse typed graphs partitioned by factored goal-indexed quotients `q_G = (q_1, ..., q_m)` synthesized over `P_DSL`. Each factor tracks compact discrete classes updated strictly on local deltas in `O(changed_factors)`.

### Wall 2: Noisy Real-World Sensors and Active Sensing
Unweighted `Pow(S)` collapses to `∅` on a single corrupted pixel, explodes to `S` on transition slips, and open-loop paths fail active sensing (`d* = ∞`).
- **Base v2 Solution**: Spohn/Tropical cost-ranked beliefs `β ∈ [S_disc, Cost]` updated by sparse per-action CSR min-plus `atomicMin` relaxation + `Cost.monus` normalization, paired with **Contingent Policy Tree Morphisms** `π ::= stop | branch(a, { o ↦ π_o })` optimized over `r`-plausible minimax cost `c_r(π, β)`.

### Wall 3: Flat Tropical `L_∞` Dimension and Memory Walls
Full Yoneda tables (`K = N`) need `40 GB` at `N = 10^5`, and Theorem 1.3 proves any flat `L_∞` table on `C_n` requires `k · ⌊D⌋ ≥ n` (`k = n` for all `D < 2`), while sparse graphs hit Matoušek's `Ω(n^{1/2} / log n)` `C_4`-free (1996) and `n^{c(d, λ_2)/D}` expander (1997) `L_∞` walls.
- **Base v2 Solution**: Structured Compositional Quasimetrics `Φ` combining `[N][K]` node-major forward + reverse landmarks (`K = 64..1,024`, contiguous cache lines), modular cyclic coordinates `(θ(y) − θ(x)) mod m` (compressing `C_n` to `k = 1` integer), and pure-integer `1`-Lipschitz tropical max-plus networks.

### Wall 4: Open-Ended Domains Without Binary Oracles
Formal proofs and unit-tested software supply binary witnesses, whereas open scientific inquiry, design, and dialogue do not.
- **Base v2 Solution**: Graded discrete evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)` realized across a four-tier verification stack:
  - `V_0` (Formal): Lean `4.35.0`, typecheckers, SMT, exact algebraic proofs.
  - `V_1` (Executable): fuel-metered sandboxes, compilers, property/unit test suites, tool feedback.
  - `V_2` (Structural Cross-Consistency): conservation laws, Popperian falsification probes, held-out predictive `mdlBits`.
  - `V_3` (External Preference): human rubrics strictly isolated from `V_0` truth and tracked via stake-weighted trust calibration.

### Wall 5: Adaptive Holdout Overfitting Under Long-Horizon Evolution
Reusing a static `F_eval` across adaptive proposals leaks bits even when candidates cannot write to `F_eval`.
- **Base v2 Solution**: enforce pure data-encoded fuel-metered sandboxing plus either the **1-Bit Blum-Hardt Deterministic Ladder** (`(T + 1)^K` transcripts) or **single-use disjoint procedural holdout batches** `F_1, F_2, ...` paired with longitudinal non-regression suites.

## 4. Pragmatic Two-Stage Bootstrap to Pure Native Discrete AI

1. **Hybrid Verified Bootstrap**: attach an optional external neural translator strictly as an **untrusted proposal and I/O adapter** at the outer rim (suggesting candidate AST edits, `P_DSL` hypotheses, or natural-language renderings). Every candidate passes strictly through Link's `V_0`–`V_2` discrete boundary. Every verified solution consolidates permanently into inspectable `(q_G, T̂, L, Φ)` artifacts, progressively burning off reliance on the outer adapter along the `E0 → E8` ladder.
2. **Native Discrete Base**: once GPU Product-Quotient, Spohn Ranked-Belief, Structured Quasimetric, and Certified E-Graph libraries span code, math, vision, audio, and relational pragmatics, the native discrete kernel resolves target families directly with zero neural inference dependency.

## 5. Build Milestones

| Milestone | Target System | Concrete Deliverable |
| --- | --- | --- |
| **Foundation** | Base v2 formal base | Constructive Lean `4.35.0` proofs (`0 Classical.choice`), pure-discrete TS base, multi-threaded Rust + validated 2D-dispatched WGSL kernels, and equal-budget benchmarks |
| **Native GPU Engine** | Rust `wgpu` crate | Cross-platform Metal/Vulkan/DX12/WebGPU runtime executing `[N][K]` forward/reverse landmarks, sparse CSR Spohn ranked beliefs, and tiled Bitmask Pareto with bit-exact CPU parity at `N = 10^5..10^6` |
| **Code and Proof AI** | `Link-Coder` and `Link-Prover` | Real `V_0`/`V_1` oracles (`lake`, `cargo`, `tsc`, test suites) wired into AST `P_DSL` CEGAR, bounded integer E-Graphs, and 2-competitive Ski-Rental combinators + content-addressed `.link` bundles |
| **Multimodal Control** | `Link-Sense` | Discrete integer vision, audio, and UI `Event` streams wired into factored equivariant quotients, Spohn ranked beliefs, contingent active sensing, and the Two Kernel Control Laws |
| **Grounded Language** | `Link-Omni` | Bidirectional relational language-to-graph compiler with discrete pragmatic signaling, ranked-belief clarification queries, and graded `V_0`–`V_3` provenance |
| **Evolution Daemon** | Continuous `ProtectedKernel` | Always-on fresh-holdout Bitmask Pareto evolution with deterministic `G(θ)` co-evolution, exact integer `do`-ablation audits, and community `link merge` verification |

## 6. Why Code and Formal Math Come First

Software engineering and formal proof are the strongest initial proving ground because `V_0` and `V_1` verifiers (`lake`, `cargo`, `tsc`, test runners) provide exact zero-cost ground truth, ASTs and proof terms are natively discrete graphs with rich equational symmetries, and every verified discovery improves Link's own implementation inside the isolated `ProtectedKernel`.
