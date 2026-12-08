# Building a Working General AI System From Link

This blueprint maps the concrete engineering path from `@cluesurf/link`'s minimal discrete kernel to a practical, GPU-accelerated, continually evolving general AI system capable of real-world coding, formal mathematics, multimodal perception, tool use, and natural-language interaction.

## 1. Why Existing Paradigms Stall and How Link Differs

Modern LLMs excel at amortized statistical generalization across vast high-dimensional text and code spaces, yet suffer five structural bottlenecks: frozen post-training weights (no permanent online skill acquisition), symmetric token correlation instead of directed problem geometry `d*(s, G)`, no built-in independent verifier `V` or contradiction-driven refinement, repeated chain-of-thought re-derivation instead of macro/e-graph compression, and floating-point stochastic irreproducibility.

Link keeps the minimal discrete, zero-PRNG architecture (`(S, Mor, c) + (V, B) + (q, L)` + two dual moves + self-application) and scales it to real-world `|S| = 2^{1,000,000}` domains through five concrete engineering layers.

## 2. Five-Layer Working AI Architecture

```text
+-------------------------------------------------------------------------+
| LAYER 5: CONTINUOUS SANDBOXED EVOLUTION DAEMON (ProtectedKernel)        |
|  - Champion A* + Bitmask Pareto Stepping-Stone Frontier (width 8..64)   |
|  - Fresh non-reused procedural eval batches (blocks holdout overfitting)|
|  - Deterministic structural transfer + exact integer do-ablation audit  |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 4: MULTIMODAL & LANGUAGE COMPILER (Parse / Render + Tiered V)     |
|  - Bidirectional translator between text/code/vision/audio and Graphs   |
|  - Tiered verification stack: V0 formal -> V1 sandbox -> V2 invariants  |
|    -> V3 human preference (strictly tagged, never confused with V0)     |
|  - Explicit ambiguity tracking: when min-rank belief |b| > 1, ask/probe |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 3: DUAL-MOVE REASONING & ONLINE CONSOLIDATION (Rust Multi-Thread) |
|  - Guided search (A* / Bidirectional / AND-OR + deterministic Levin)    |
|  - Move 1 (Split/Merge): CEGAR splits on real compiler/test/sensor fail |
|  - Move 2 (Compose/Equate): BigInt break-even macros + E-Graph rewrites |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 2: GPU DISCRETE TROPICAL & ASSOCIATIVE ENGINE (Rust wgpu + WGSL)  |
|  - Landmarked Tropical L_inf Yoneda GEMM (K = 64..1024 active anchors)  |
|  - Lock-free atomicMin Bellman relaxation (> 5B edges/s on Apple/RTX)   |
|  - Sparse bitmask + Legendre ternary VSA persistent associative memory  |
|  - Zero floats, zero PRNGs, bit-exact CPU <-> GPU parity                |
+------------------------------------+------------------------------------+
                                     |
+------------------------------------+------------------------------------+
| LAYER 1: FACTORIZED PRODUCT QUOTIENT & RANKED DISCRETE BELIEFS          |
|  - SparseGraph<NodeId, SymbolId, SlotMask> (handles 10^230 real states) |
|  - Product Quotient q = q_1 x q_2 x ... x q_m (sparse delta updates)    |
|  - Ranked Tropical Beliefs beta : Z -> Nat U {inf} (Spohn ranking:      |
|    beta = 0 exact match, beta = k means k mismatches; never collapses   |
|    to empty set under noisy real-world pixels, audio, or sensors)       |
+-------------------------------------------------------------------------+
```

## 3. Solving the Four Real-World Scaling Walls

### Wall 1: Combinatorial State Explosion (`|S| = 2^{1,000,000}`)
Flat tabular state tables fail immediately on codebases, video, or text.
- **Solution (Factorized Product Quotient `q = q_1 × ... × q_m`)**: Decompose every state into a sparse graph of typed discrete slots (AST nodes, visual object slots, active memory registers). Each factor `q_j` maintains a compact discrete quotient (`64..4,096` classes) updated strictly on local deltas. A 64-factor product represents `> 10^{230}` configurations in kilobytes of flat `u32` GPU memory.

### Wall 2: Noisy Real-World Sensors Breaking Exact `Pow(S)`
Under strict unweighted subset filtering (`b' = { T(s, a) | obs = o }`), a single corrupted pixel or audio spike collapses `b'` to the empty set `∅`.
- **Solution (Discrete Tropical Ranked Beliefs `β: Z → ℕ ∪ {∞}`)**: Lift unweighted subsets `{0, 1}` to exact discrete mismatch counts (`0` = fully consistent, `k` = minimum `k` discrete observation/transition surprises, `∞` = structurally impossible). Belief propagation becomes exact min-plus relaxation (`β'(z') = min_z (β(z) + trans_surprise(z, a, z') + obs_surprise(z', o))`), using the **exact same lock-free `atomicMin` WGSL kernel** as Bellman shortest paths with zero floating-point probabilities and zero empty-set crashes.

### Wall 3: `O(|S|²)` Yoneda Channel Explosion
Exact Yoneda universality uses `K = |S|` channels in the worst case, which cannot fit in memory at `|S| = 10^7`.
- **Solution (Dynamic Landmark Tropical Anchors `K ≪ |S|`)**: Maintain `K = 64..1,024` landmark channels anchored at discovered bottlenecks, subgoals, and loop-closing hubs (`TropicalPotentials[K][N]`). Whenever search encounters a directed dead-end where `h_∞` under-estimates true cost sharply, insert that bottleneck as a new anchor channel (CEGAR-style tropical refinement) and re-relax in `< 1 ms` on GPU.

### Wall 4: Real Problems Without a Binary Ground-Truth Oracle `V`
Pure formal proof and unit-tested software have clean binary `V`, whereas open scientific exploration, design, and dialogue do not.
- **Solution (Four-Tier Verification Stack `V_0` through `V_3`)**:
  - `V_0` (Formal): Lean `4.35.0` kernel, typechecker, SMT solver, algebraic identity checker.
  - `V_1` (Executable): Sandboxed program execution, build/test runner, physical/tool environment response.
  - `V_2` (Structural Cross-Consistency): Conservation invariants, round-trip reversibility checks, adversarial counterexample hunting, independent multi-path agreement.
  - `V_3` (External Preference): Human approval or domain rubrics, explicitly tagged with calibrated exact `trustRatio` and isolated from `V_0` mathematical truth so preference never overrides soundness.

## 4. Practical Bootstrapping Path: Hybrid Bridge to Pure Native AI

Rather than waiting years to rediscover English grammar from raw bytes before doing useful work, build in two clean phases:

1. **Phase A (Hybrid Verified Bootstrap — Immediately Useful):**
   Attach a lightweight external neural model strictly as an **untrusted candidate proposal and I/O translation adapter** at the outer rim (proposing candidate AST edits, candidate CEGAR predicates, or natural-language drafts). Every proposal enters the Rust + WebGPU discrete Link kernel as an untrusted morphism checked by `V_0`–`V_2`. Every verified solution is permanently compressed into `q` (quotient predicates), `L` (e-graph shortcuts & break-even macros), and Persistent Associative Memory with exact provenance. Over time, the native discrete kernel resolves an increasing fraction of problems directly in `< 1 ms` without calling the outer adapter (`E0 → E8` scaffolding removal).
2. **Phase B (Native Discrete Multimodal Core):**
   Once the GPU Product-Quotient + Ranked-Belief + Tropical `L_∞` + E-Graph library spans code, math, vision, audio, and symbolic language, the outer neural adapter is no longer required for core perception, reasoning, or synthesis.

## 5. Six-Stage Build Roadmap

| Stage | Target System | Primary Hardware | Concrete Working Milestone |
| --- | --- | --- | --- |
| **1 (Complete)** | Formal core (`37` Lean `4.35.0` proofs), zero-PRNG TS + multi-threaded Rust engine (`141.75M` edges/s), 4 WGSL shaders, browser WebGPU sim | Laptop | Machine-checked base + bit-exact CPU/WGSL kernels |
| **2 (Next)** | Native Rust `wgpu` crate (`code/gpu/`) running WGSL on Metal/Vulkan + Product Quotient `q_1 × ... × q_m` + Tropical Ranked Beliefs `β: Z → ℕ ∪ {∞}` + Dynamic Landmark `K` anchors | Apple M3 / Mac Studio | `10^6+`-state GPU discrete planner (`> 5B` edges/s, noise-tolerant, zero floats) |
| **3 (First Real AI)** | **Link-Coder & Link-Prover**: plug real `V_0`/`V_1` oracles (`rustc`, `tsc`, `lake`, test runners) directly into AST E-Graph + CEGAR error splitting + persistent macro library | M3 + GPU | Working self-improving code and proof AI that permanently learns every repo's invariants with zero hallucinated APIs |
| **4 (Multimodal)** | Discrete integer video/audio/UI `Event` streams wired into GPU Product Quotient + `CrossModalBinder` + Functional Emotion meta-controller | M3 / RTX GPU | Real-time occluded object tracking, causal UI/physics interaction, trap-avoidant planning |
| **5 (Language AI)** | Bidirectional Language↔Graph compiler (`Parse/Render` + ranked belief ambiguity clarification) + hybrid untrusted proposal adapter gated `100%` by `V_0`–`V_2` | M3 / GPU server | Conversational + coding + research AI with persistent zero-forgetting memory, exact citations, and calibrated uncertainty |
| **6 (Evolution Daemon)** | Always-on sandboxed `ProtectedKernel` running Bitmask Pareto Frontier (`W = 8..64`), co-evolving distinguishing challenges, fresh non-reused holdouts, and automated `do`-ablation audits | Dedicated GPU host | Auditable, strictly non-regressing continual capability growth across domains |

## 6. Why Start With Stage 3 (Code + Formal Math) First

Code and formal mathematics are the ideal real-world proving ground for surpassing LLMs and JEPA because:
1. Ground-truth `V_0` and `V_1` verifiers (`lake`, `cargo`, `tsc`, test suites) already exist at zero labeling cost.
2. ASTs, type systems, and proof trees are natively discrete graphs with rich equational symmetries (`E-Graph`) and high macro reuse (`Compose`).
3. Every verified capability discovered on software engineering and formal proof directly feeds back into improving Link's own Rust/WGSL/Lean implementation inside the write-isolated `ProtectedKernel`.
