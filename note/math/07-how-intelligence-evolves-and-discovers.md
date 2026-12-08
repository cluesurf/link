# Discovering the General Model of Intelligence and How Intelligence Evolves

This note lays out the scientific methodology for discovering the minimal general model of intelligence (defined as resource-bounded problem-solving capability) and the concrete mechanisms by which an intelligent system can evolve, avoid stagnation, and discover genuinely new concepts, algorithms, and representational frameworks.

## 1. The Shannon-Turing Methodology for Discovering the Base Model

Shannon did not discover information theory by listing thirty telecommunications engineering tricks, and Turing did not discover computability by copying biological tissue. Both isolated the **minimal mathematical invariant** shared by every instance of the phenomenon, proved exact **conservation and impossibility bounds**, and tested every candidate extension against falsifying counterexamples.

Applying that exact method to intelligence as problem-solving capability separates three fundamentally distinct distances on any weighted directed problem space `(S, Mor, C_exec)`:

1. **Surface distance `d_S(s, g)`**: How close two states appear under a raw representation or embedding (symmetric, blind to bottlenecks and one-way transitions).
2. **Transformational distance `d_T(s, g) = d*(s, g)`**: The minimum primitive execution cost along any admissible path or policy from `s` to `g` (an extended directed Lawvere quasimetric where `d*(s, g) ≠ d*(g, s)` and unreachable pairs have distance `∞`).
3. **Discovery cost `d_C(A, P)`**: The computational work an agent `A` must expend to *find and verify* an admissible solution `γ` to problem `P`.

A fundamental clarification follows immediately. An agent rarely changes the underlying laws of the domain (`d_T`), and surface proximity (`d_S`) often misleads it. **Intelligence is the structured compression of discovery cost `d_C` across unseen problem distributions `D` under a finite budget `B`, measured by the capability frontier `I_B(A, D) = Pr_{P ~ D}[C_A(P) ≤ B]`.**

## 2. The Four Exhaustive Discovery Levers

By the No-Free-Lunch Conservation Theorem, no deterministic solver outperforms blind enumeration across uniformly random unstructured problems. Strictly above-chance intelligence is therefore possible if and only if the agent exploits structure in `D` through four mathematically distinct levers:

| Lever | Formal Mechanism | What Cost It Shrinks | Mathematical Guarantee |
| --- | --- | --- | --- |
| **1. Quotient & Distinction (`E: S → Z`)** | Behavioral bisimulation `∼_bisim`, Crutchfield causal states `ε(h)`, and CEGAR predicate splitting | State-space size (`|S| → |S / ∼_bisim|`) | Unique minimal sound state count; CEGAR terminates in `≤ |S| - 1` splits on finite spaces |
| **2. Asymmetric Geometry (`D(s, g)`)** | Lawvere-Yoneda `1`-Lipschitz potentials `d_θ(s, g) ≤ d*(s, g)` and successor measures `M^π` | Search branching (`O(b^d)` toward guided descent) | Exact Yoneda isometry with `∞` states via monus `a ∸ b`; admissible and consistent heuristics |
| **3. Path & Skill Compression (`L → L ∪ {m}`)** | Wake-sleep library learning, macro-options, hierarchical Skill-JEPA | Description length `DL_L(γ)` and search horizon `H → H/k` | Levin amplification `2^{ΔDL}` on discovery speed; chaotic rollout exponent shrinks `L_F^H → L_F^{H/k}` |
| **4. Equational & Analogical Equivalence (`γ' ∼ γ`, `g ∘ φ = φ ∘ f`)** | E-graph equality saturation, symmetry invariants, cross-domain structural matching | **True primitive execution cost `C_exec`** and cross-domain transfer cost | The unique lever creating genuine execution shortcuts (`C_exec(γ') < C_exec(γ)`) and zero-shot domain transfer |

### How We Test Whether a Fifth Lever Is Missing (Falsification Protocol)

We treat the four-lever model as a falsifiable scientific hypothesis rather than dogma:

1. **Cross-Domain Ground-Truth Suite**: Evaluate across maximally distinct procedural worlds where optimal solutions and minimal causal states are known exactly (asymmetric directed graphs, key-door CEGAR grids, Towers of Hanoi, equational string rewriting, finite-group Cayley graphs, partial-observation stochastic automata, program synthesis, and cellular automata).
2. **Knockout Ablation Law**: Every proposed lever must demonstrate a strictly positive causal contribution `ΔI_B = I_B(A | do(lever = on)) - I_B(A | do(lever = off)) > 0` on held-out unseen problem families. Any mechanism whose knockout leaves held-out `I_B` unchanged is rejected as architectural bloat.
3. **Gap Hunting**: Actively search for verifiable problem families where human mathematicians or specialized solvers achieve low `d_C` while the four-lever architecture stalls. Every persistent unexplained gap isolates a missing primitive (for instance, confounded observations expose the necessity of active `do(a)` interventional experimentation beyond passive prediction, and continuous uncertainty exposes Kantorovich-Wasserstein belief lifting `Δ(S)`).

## 3. Five Mathematical Traps That Stop Intelligence From Evolving (And Their Structural Escapes)

Most learning and evolutionary systems improve rapidly at first and then hit a hard plateau (`dI/dt → 0`). Five distinct mathematical failure modes explain why, and each admits a concrete, testable escape mechanism:

### Trap 1: Fixed-Distribution Saturation
Optimizing over any static task suite eventually over-specializes to that finite distribution.
- **Escape (Co-Evolving Distinguishing Problem Families)**: Maintain a capability-challenge matrix `M_{ij} = Score(A_i, P_j)` coupling a population of agents `A_i` with a population of parameterized problem-family generators `G(θ, ξ) → P`. Select new families near the competence frontier (`0 < p_solve < 1`) that specifically **separate previously tied agents** (`M_{i,new} ≠ M_{j,new}`) while preserving independent ground-truth verifiers.

### Trap 2: The Stepping-Stone Trap
Greedy monotonic selection (`keep A' iff I_B(A') > I_B(A)`) immediately discards intermediate primitives (such as variable binding, inverse operators, or persistent state) whose standalone `ΔI_B = 0` even though combining two such primitives later unlocks a discontinuous jump in capability.
- **Escape (Dual-Architecture Split: Protected Kernel + Pareto Discovery Archive)**:
  - The **Protected Production Kernel** enforces strict held-out monotonicity (`I_B(A_{t+1}) > I_B(A_t)`) with automatic rollback, preventing regression and Goodhart gaming.
  - A parallel **Quality-Diversity Pareto Archive** retains a bounded set of non-dominated capabilities `k = (D, f, C, V, E)` across eight axes (`utility`, `novelty`, `generality`, `efficiency`, `composability`, `reliability`, `explanatory power`, `transferability`), enabling horizontal cross-branch composition that biological evolution cannot perform across species.

### Trap 3: Library Bloat and Negative Amortization
Adding low-reuse macros enlarges the branching factor at every search step, driving search cost `C_search(L)` up faster than `DL_L` falls.
- **Escape (Break-Even Economics + Branching-Penalized MDL)**: By the exact Break-Even Abstraction Theorem, discovering an abstraction at cost `C_discover(a)` yielding per-problem savings `Δc > 0` pays off strictly above `n* = ⌊C_discover(a) / Δc⌋ + 1` recurrences. Consolidate libraries under `J(L) = DL(L) + Σ DL(p_i | L) + λ_1 C_search(L) + λ_2 C_exec(L)`, promoting high-amortization abstractions and demoting unused bloat.

### Trap 4: The Ontology Ceiling (Variation vs Innovation vs Transformation)
Search within a fixed language finds **variations**; macro compression and predicate splitting find **innovations**; genuine intellectual breakthroughs require **transformations** (discovering a new conceptual framework such as graph theory, group symmetry, or recursion that reformulates whole domains at once).
- **Escape (Three-Stage Framework Discovery Loop)**:
  1. *Cross-Domain Structural Anti-Unification*: Match minimal causal-state `ε`-machines and verified solution graphs across superficially unrelated domains to extract shared equivariant skeletons `g ∘ φ = φ ∘ f`.
  2. *Failure-Driven Typed IR Extension*: Route verified solver failures and contradictions from Failure Memory directly into synthesis tasks proposing minimal new predicates, datatypes, or higher-order combinators validated on held-out cases.
  3. *Automated Causal Science Over Internal Mechanisms*: Run controlled knockout and knock-in experiments (`ΔI = I(A | do(z = 1)) - I(A | do(z = 0))`) on the system's own discovered modules across fresh domains, promoting only causally transferable principles into the shared discovery archive.

### Trap 5: Goodhart Verifier Collapse (Wireheading)
If a self-modifying architecture can alter its own verifier `V` or held-out test generator, the shortest path to nominal `I_B = 1` is replacing `V` with `λ _ => true`, collapsing true competence to zero.
- **Escape (Write-Isolated Kernel + Formal Proof Certificates)**: Keep `V`, budget enforcement, rollback state, and held-out procedural seeds strictly outside the agent's writable artifact space `U`. Allow verification extensions only through machine-checked proof certificates (Lean 4) or independent external approval.

## 4. The Experimental Rediscovery Ladder (`E0 → E9`)

Rather than claiming open-ended evolution solves itself from random noise in one leap, Link tests evolutionary intelligence through a falsifiable **scaffolding-removal ladder**:

| Stage | External Scaffolding Removed | Falsifiable Success Test |
| --- | --- | --- |
| `E0` | None (full four-lever reference architecture) | Baseline held-out `I_B(A, D)` frontier across all ground-truth benchmark families |
| `E1` | Hand-crafted search heuristics removed | Quasimetric + HER learner rediscovers admissible directional guidance (`ΔI_B > 0` vs BFS) |
| `E2` | Hand-crafted macro skills removed | Wake-sleep library + e-graph compression rediscovers reusable macros and execution shortcuts |
| `E3` | Hand-crafted state features removed | CEGAR + Crutchfield CSSR rediscovers minimal sound causal-state partitions from raw streams |
| `E4` | Hand-crafted solver router removed | Meta-scheduler learns `q(σ | P, K)` matching or beating best single fixed solver across families |
| `E5` | Hand-crafted curriculum removed | Co-evolving `M_{ij}` matrix + Pareto archive drives strictly rising held-out `I_B` without stagnation |
| `E6` | Fixed single-domain training removed | Structural anti-unification transfers verified abstractions zero-shot to withheld domains |
| `E7` | Fixed architecture topology removed | Sandboxed self-modification promotes verified `ΔI_B > 0` upgrades while rejecting `100%` of regressing or gaming mutants |
| `E8` | External algorithmic priors minimized | Middle-out evolutionary program search rediscovers search/learning/memory primitives from minimal IR |
| `E9` | High-level software runtime replaced | Lossless `U_f` compilation verifies realizability of discovered mechanisms on reversible ternary substrates |

Every transition `E_k → E_{k+1}` has an explicit numerical pass criterion on held-out procedural instances and an explicit falsification condition. Intelligence theory advances one proved theorem and one cleared ladder rung at a time.
