# Computational Ecology and Evolutionary Capability

An isolated solver optimizing one scalar objective inside a fixed state and operator space hits a structural ceiling. Multi-step breakthroughs require intermediate capabilities that yield zero standalone score until composed. Reusable abstractions pay off only when amortized past both upfront discovery cost and corpus-wide Kraft bloat tax, without clairvoyant knowledge of future horizons. Active environments must co-evolve alongside solvers to separate tied branches, and architectural claims require surgical interventions rather than passive correlation. This chapter formalizes discrete capability libraries, **2-Competitive Deterministic Online Ski-Rental** with full corpus bloat tax, unified **Lexicographic-Pareto and Bitmask Pareto** stepping-stone frontiers, guarded co-evolution separation, exact integer interventional causal science, and open-ended expansion.

## Capability Algebra and Discovery Reach

Every verified combinator, predicate module, certified rewrite, or solver configuration is represented as an explicit inspectable discrete capability object rather than opaque continuous weights.

### Definition 1 (Discrete Capability Tuple)

A verified capability is a five-tuple

$$k = (D,\, f,\, C,\, E_{\mathrm{ver}},\, R)$$

with five exact discrete fields:

- Applicable domain `D` specifying the class of problem instances where `k` is admissible.
- Pure data-encoded executable procedure `f` mapping admissible inputs to candidate outputs inside the fuel-metered sandbox.
- Integer resource profile `C = (C_discover, C_exec, C_mem, C_dl) ∈ ℕ^4` recording upfront discovery work, per-invocation execution cost, memory cells, and integer Kraft description length.
- Independent graded evidence boundary `E_ver(β_0, π, G) → (falsified, residualCost, mdlBits)` certifying correctness outside the solver's writable space.
- Exact integer evidence record `R = (passes, trials, bitmask)` storing verified pass counts and solved task subsets across tested domains.

### Definition 2 (Capability Library and Acyclic Composition Closure)

A capability library `K` is a finite set of verified capabilities forming an acyclic dependency DAG obeying the exact integer prefix-free Kraft constraint `Σ_{e ∈ K} 2^{W_bits − ℓ(e)} + 2^{W_bits − ℓ(⊥)} ≤ 2^{W_bits}`. A composite capability `k_c` invokes verified constituents while preserving true primitive execution cost (`C_exec` sums constituent primitive work) and shortening search depth and description length `DL_K`.

### Definition 3 (Resource-Bounded Discovery Reach)

For library `K` and pure integer budget `B = (B_steps, B_mem, B_dl) ∈ ℕ^3`, the resource-bounded discovery reach collects every procedure discoverable and verifiable within `B` given `K`:

$$R_B(K) := \bigl\{ f \in \mathcal{F} \mid \operatorname{Cost}(f \mid K) \le B \bigr\}$$

### Proposition 1 (Monotonicity Under Overhead-Bounded Augmentation)

Suppose adding a verified capability `k` to `K` never increases conditional cost for any target procedure `f` (meaning any Kraft or dispatch overhead introduced by `k` stays bounded so `Cost(f | K ∪ {k}) ≤ Cost(f | K)` for all `f ∈ ℱ`). Then discovery reach is monotone:

$$R_B(K) \subseteq R_B(K \cup \{k\})$$

**Proof.** Any `f ∈ R_B(K)` satisfies `Cost(f | K ∪ {k}) ≤ Cost(f | K) ≤ B`, placing `f` inside `R_B(K ∪ {k})`. QED.

When library growth raises dispatch cost or Kraft length on unrelated problems, unconditional monotonicity fails. Exact online amortization with full corpus bloat accounting decides when an abstraction earns promotion into `L`.

## Deterministic Online Ski-Rental With Corpus Bloat Tax

Offline break-even formulas (`n > C_discover / Δc`) are clairvoyant: an online agent does not know in advance how many times a recurring pattern will appear across a future stream of `N` problems, nor how many non-using tasks (`N − n`) will pay the search and Kraft bloat tax `Δc_bloat`. Base v2 governs Move 2a (`Compose`) with **2-Competitive Deterministic Online Ski-Rental** coupled to empirical frequency `p_use` and full corpus bloat tax `(N − n) · Δc_bloat`.

Consider an online stream of `N` problems in which a candidate combinator `a` applies to `n ≤ N` problems. Solving each applicable instance directly costs `c_base ∈ ℕ`. Crystallizing `a` into `L` pays upfront discovery and verification cost `C_discover ∈ ℕ_{≥ 1}`, cuts per-use cost on applicable problems to `c_reuse < c_base` (saving `Δc_use := c_base − c_reuse > 0` per use), and charges non-use dispatch and Kraft bloat tax `Δc_bloat ∈ ℕ` on every problem where `a` does not apply.

**Offline Hindsight Criterion (With Full Corpus Bloat Tax).** Across a known stream `(n, N)`, installing `a` beats never installing `a` strictly if and only if:

$$n \cdot \Delta c_{\mathrm{use}} > C_{\mathrm{discover}} + (N - n) \cdot \Delta c_{\mathrm{bloat}}$$

Dividing by `N` yields the asymptotic frequency floor that `a` must exceed even on infinite streams:

$$p_{\mathrm{use}} := \frac{n}{N} > \frac{\Delta c_{\mathrm{bloat}}}{\Delta c_{\mathrm{use}} + \Delta c_{\mathrm{bloat}}}$$

**Theorem 1 (2-Competitive Deterministic Online Ski-Rental and Bloat Floor).** Suppose a candidate combinator `a` has `C_discover ≥ 1`, `Δc_use ≥ 1`, and per-non-use bloat tax `Δc_bloat ≥ 0`. Define the deterministic online threshold:

$$k_{\mathrm{buy}} := \left\lceil \frac{C_{\mathrm{discover}}}{\Delta c_{\mathrm{use}}} \right\rceil \in \mathbb{N}_{\ge 1}$$

1. **Zero-Bloat Exact 2-Competitiveness (`Δc_bloat = 0`).** Consider the deterministic online policy `Π_det` that solves applicable instances directly (renting) for the first `k_buy − 1` occurrences, and crystallizes `a` into `L` on occurrence `k_buy` (buying once). Against every adversarial unknown total recurrence count `n ≥ 1`, letting `OPT(n) := min(n · Δc_use, C_discover)` denote the clairvoyant hindsight excess cost above `n · c_reuse`:

$$\operatorname{Cost}_{\mathrm{excess}}(\Pi_{\mathrm{det}}, n) \le \left(1 + \frac{(k_{\mathrm{buy}} - 1)\,\Delta c_{\mathrm{use}}}{C_{\mathrm{discover}}}\right) \mathrm{OPT}(n) \le \left(2 - \frac{1}{C_{\mathrm{discover}}}\right) \mathrm{OPT}(n) < 2 \cdot \mathrm{OPT}(n)$$

No deterministic online algorithm can achieve a worst-case competitive ratio strictly below `2` as `C_discover / Δc_use → ∞`.
2. **Deterministic Price Relative to Randomized Ski-Rental.** Randomized online ski-rental attains optimal competitive ratio `e / (e − 1) ≈ 1.582`. Because Link enforces 100% determinism (zero PRNGs), paying worst-case ratio `2` instead of `e / (e − 1)` is an explicit, irreducible `≈ 26%` deterministic overhead.
3. **Bloat-Guarded Promotion Gate (`Δc_bloat > 0`).** When `Δc_bloat > 0`, gating crystallization on BOTH (a) cumulative missed savings reaching `k_buy · Δc_use ≥ C_discover` AND (b) exact integer empirical frequency check

$$n_{\mathrm{seen}} \cdot \Delta c_{\mathrm{use}} > (N_{\mathrm{seen}} - n_{\mathrm{seen}}) \cdot \Delta c_{\mathrm{bloat}}$$

(equivalently `p_use > Δc_bloat / (Δc_use + Δc_bloat)`) blocks negative-return bloat macros whose non-use tax exceeds their per-use savings across the stream.

**Proof.** For Part 1, measure excess cost above the unavoidable floor `n · c_reuse`. If `n < k_buy`, `Π_det` never buys and pays `n · Δc_use`. Because `n ≤ k_buy − 1 < C_discover / Δc_use`, `n · Δc_use < C_discover`, so `OPT(n) = n · Δc_use` and `Π_det` achieves exact ratio `1 ≤ 1 + ((k_buy − 1) · Δc_use) / C_discover`.

If `n ≥ k_buy`, `Π_det` pays `(k_buy − 1) · Δc_use` during the rent phase plus `C_discover` upon buying, while `OPT(n) = min(n · Δc_use, C_discover) = C_discover` (since `n · Δc_use ≥ k_buy · Δc_use ≥ C_discover`). By definition of ceiling, `k_buy − 1 < C_discover / Δc_use`, so `(k_buy − 1) · Δc_use < C_discover`. Because both `(k_buy − 1) · Δc_use` and `C_discover` are integers, integrality yields the exact inequality `(k_buy − 1) · Δc_use ≤ C_discover − 1`. Therefore:

$$\operatorname{Cost}_{\mathrm{excess}}(\Pi_{\mathrm{det}}, n) = (k_{\mathrm{buy}} - 1)\,\Delta c_{\mathrm{use}} + C_{\mathrm{discover}} = \left(1 + \frac{(k_{\mathrm{buy}} - 1)\,\Delta c_{\mathrm{use}}}{C_{\mathrm{discover}}}\right) \mathrm{OPT}(n) \le \left(2 - \frac{1}{C_{\mathrm{discover}}}\right) \mathrm{OPT}(n) < 2 \, \mathrm{OPT}(n)$$

with exact equality `2 − 1 / C_discover` attained whenever `(k_buy − 1) · Δc_use = C_discover − 1` (for example `Δc_use = 1`, or `C_discover = 5, Δc_use = 2` where `k_buy = 3` gives ratio `9 / 5 = 2 − 1 / 5`).

For optimality of `2` among deterministic algorithms, any deterministic algorithm that never buys incurs unbounded ratio as `n → ∞`, while any deterministic algorithm that buys at integer occurrence `b ≥ 1` faces adversary `n = b` with competitive ratio `R(b) = ((b − 1) Δc_use + C_discover) / min(b Δc_use, C_discover)`. If `b Δc_use < C_discover` (so `C_discover > Δc_use`), then `R(b) = 1 + (C_discover − Δc_use) / (b Δc_use) > 1 + (C_discover − Δc_use) / C_discover = 2 − Δc_use / C_discover`. If `b Δc_use ≥ C_discover`, then `R(b) = 1 + (b Δc_use − Δc_use) / C_discover ≥ 1 + (C_discover − Δc_use) / C_discover = 2 − Δc_use / C_discover`. Hence every integer `b ≥ 1` obeys `R(b) ≥ 2 − Δc_use / C_discover`, proving the exact limiting lower bound `2` as `C_discover / Δc_use → ∞`. Part 3 follows directly because under stationary frequency `p_use ≤ Δc_bloat / (Δc_use + Δc_bloat)`, net marginal return per stream step `p_use Δc_use − (1 − p_use) Δc_bloat` is non-positive, so refusing promotion preserves zero bloat loss. QED.

## Unified Discrete Pareto Orders and Stepping-Stone Retention

Greedy scalar selection (`width = 1`) routinely destroys intermediate building blocks that carry zero immediate utility until composed. Base v2 eliminates ad-hoc continuous `[0, 1]^8` weighting in favor of two unified exact discrete partial orders:

1. **Control-Level Viability-Collapsed Lexicographic-Pareto Monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}`**: places finite viability loss strictly above `m` integer task costs and collapses all `viability = ∞` outcomes to a single absorbing top `⊤` (restoring monotone addition `a ≤ b ⇒ a + c ≤ b + c`, and lifting to minimal Pareto antichains `𝒫_↑(Q_viable)` under union and Minkowski sum for multi-objective shortest-path enrichment).
2. **Meta-Level Exact Integer Bitmask Pareto Order**: evaluates every frontier agent `A` on finite training family `F_train` by the exact four-tuple of integers:

$$v(A) = \bigl(\mathrm{solvedCount},\; -\mathrm{totalSteps},\; -\mathrm{libraryDL},\; \mathrm{solvedBitmask}\bigr) \in \mathbb{N} \times \mathbb{Z} \times \mathbb{Z} \times \{0, 1\}^{|F_{\mathrm{train}}|}$$

### Definition 4 (Bitmask Pareto Dominance and Specialist Protection)

Agent `A_1` Bitmask-Pareto-dominates agent `A_2` (`A_1 ≻ A_2`) if and only if:

1. `solvedBitmask(A_2) ⊆ solvedBitmask(A_1)` (every task solved by `A_2` is also solved by `A_1`, checked bitwise by `(mask_2 ∧ ¬mask_1) = 0`),
2. `totalSteps(A_1) ≤ totalSteps(A_2)` and `libraryDL(A_1) ≤ libraryDL(A_2)`, and
3. at least one of those relations is strict (`mask_1 ≠ mask_2`, or `totalSteps(A_1) < totalSteps(A_2)`, or `libraryDL(A_1) < libraryDL(A_2)`).

Whenever two agents solve distinct non-nested subsets of tasks (`(mask_1 ∧ ¬mask_2) ≠ 0` and `(mask_2 ∧ ¬mask_1) ≠ 0`), neither dominates the other. Specialist stepping stones survive automatically without floating-point novelty bonuses.

### Theorem 2 (Stepping-Stone Escape From Greedy Traps)

There exists a two-stage discrete compositional landscape on which greedy scalar top-1 selection (`width = 1`, maximizing `solvedCount`) stays permanently trapped at a strict local optimum, whereas a Bitmask Pareto frontier (`width ≥ 2`) preserves non-dominated stepping stones and discovers the global optimum in Generation 2.

**Proof.** Consider four discrete tasks `F = {T_0, T_1, T_2, T_3}` and initial candidate set `K_0 = {A_trap, A_1, A_2}` under deterministic structural transfer `Compose(A_i, A_j)`:

- `A_trap` solves `{T_0, T_1}` (`solvedCount = 2`, `mask = 0b0011`) via a monolithic high-`DL` lookup rule (`libraryDL = 100`) that cannot compose to solve `T_2` or `T_3`.
- `A_1` discovers a low-`DL` quotient predicate `p_A` (`libraryDL = 8`) solving `{T_2}` (`solvedCount = 1`, `mask = 0b0100`).
- `A_2` discovers a low-`DL` combinator `m_B` (`libraryDL = 8`) solving `{T_3}` (`solvedCount = 1`, `mask = 0b1000`).
- Transferring `p_A` and `m_B` together (`A_* = transfer(A_1, A_2)`) solves all four tasks `{T_0, T_1, T_2, T_3}` (`solvedCount = 4`, `mask = 0b1111`, `libraryDL = 16`).

Under greedy scalar top-1 selection (`width = 1`), Generation 1 keeps only `A_trap` (`2 > 1`) and discards both `A_1` and `A_2`, locking `max solvedCount = 2` for every generation `t ≥ 1`. Under Bitmask Pareto selection (`width ≥ 3`), neither `A_trap` (`0b0011`), `A_1` (`0b0100`), nor `A_2` (`0b1000`) has a subset bitmask of any other (and `A_1, A_2` also strictly beat `A_trap` on `libraryDL = 8 < 100`). All three survive Generation 1, enabling `transfer(A_1, A_2)` in Generation 2 to jump directly to `solvedCount = 4`. QED.

## Guarded Co-Evolving Capability and Challenge Matrices

Evaluating solvers on a frozen training suite saturates and leaves distinct solver branches tied. Co-evolution pairs the Pareto frontier with a **strictly deterministic parameterized challenge enumerator `G(θ)`** (zero random seeds `ξ`) indexed by canonical discrete structural parameters `θ ∈ Θ_B`.

### Definition 5 (Capability-Challenge Matrix and Integer Frontier Balance)

For active frontier `ℱ_front = {A_1, ..., A_m}` and verifiable problem families `𝒫 = {P_1, ..., P_r}`, the exact rational performance matrix has entries `M_{ij} = I_{B_j}(A_i, P_j) ∈ ℚ ∩ [0, 1]` certified by independent boundary `(E_j, B_j)`. A candidate family `P_new = G(θ)` is accepted into training curriculum `F_train` (keeping held-out `F_eval` strictly untouched) when:

1. **Independent Admissibility:** `E_new` is well-defined and admits a verified solution within integer budget `B_new`.
2. **Exact Integer Separating Split:** letting `passCount(P_new) := |{ A_i ∈ ℱ_front | A_i solves P_new within B_new }|`, strict frontier separation holds:

$$0 < \mathrm{passCount}(P_{\mathrm{new}}) < |\mathcal{F}_{\mathrm{front}}|$$

with ties broken deterministically by minimizing exact integer frontier split imbalance:

$$\mathrm{imbalance}(P_{\mathrm{new}}) := \bigl|\, 2 \cdot \mathrm{passCount}(P_{\mathrm{new}}) - |\mathcal{F}_{\mathrm{front}}| \,\bigr|$$

### Theorem 3 (Guarded Tie-Breaking Separation and Non-Regressing Transfer)

Suppose two frontier agents `A_i` and `A_j` tie across every existing family in `𝒫`, yet there exists an admissible parameter `θ_*` inside the bounded computable enumeration grid `Θ_B` such that `A_i` produces a verified solution within budget while `A_j` exceeds budget:

$$V\bigl(G(\theta_{\ast}),\, A_i(G(\theta_{\ast}))\bigr) = 1 \quad \land \quad C_{A_i}\bigl(G(\theta_{\ast})\bigr) \le B(\theta_{\ast}) < C_{A_j}\bigl(G(\theta_{\ast})\bigr)$$

1. **Guaranteed Separation Over Bounded `Θ_B`.** Exhaustive canonical enumeration of `Θ_B` discovers an independently admissible distinguishing challenge `P_new = G(θ_*)` satisfying `M_{i,new} = 1 ≠ 0 = M_{j,new}`. (Over unbounded Turing-complete parameter spaces `Θ`, deciding whether ANY separating `θ_*` exists is undecidable in general by Rice's Theorem, so practical co-evolution strictly searches bounded enumerable grids `Θ_B`.)
2. **Dispatch-Guarded Cross-Branch Transfer.** Suppose `A_i`'s advantage comes from a verified capability `k_win` absent from `A_j`, and grafting `k_win` (together with its verified dependency closure) onto `A_j` satisfies both:
   - **Dependency-Closed Transfer Adequacy on `P_new`:** `V(P_new, A_j ∪ {k_win}) = 1 ∧ C_{A_j ∪ {k_win}}(P_new) ≤ B(θ_*)`, and
   - **Semantic, Kraft, and Dispatch Non-Regression Guard on `𝒫`:** for every prior family `P ∈ 𝒫` previously solved by `A_j`, the grafted solver preserves semantic correctness and keeps total cost including `k_win`'s dispatch and Kraft overhead inside budget:

$$V\bigl(P,\, (A_j \cup \{k_{\mathrm{win}}\})(P)\bigr) = 1, \qquad C_{A_j \cup \{k_{\mathrm{win}}\}}(P) \le B(P), \qquad \mathrm{DL}\bigl(L_{A_j} \cup \{k_{\mathrm{win}}\}\bigr) \le B_{\mathrm{dl}}$$

Then `A_j ∪ {k_win}` strictly raises `M_{j,new}` from `0` to `1` with zero regression across all prior columns of `M`.

**Proof.** Because `Θ_B` is finite and `G(θ)` and `E` are deterministic and budget-bounded, canonical enumeration reaches `θ_*` in finite steps. At `θ_*`, the explicit verification hypothesis `V(G(θ_*), A_i(G(θ_*))) = 1` together with `C_{A_i}(G(θ_*)) ≤ B(θ_*)` gives `M_{i,new} = 1`, while `C_{A_j}(G(θ_*)) > B(θ_*)` gives `M_{j,new} = 0`, establishing `0 < passCount < |ℱ_front|` and `|M_{i,new} − M_{j,new}| = 1`. Upon grafting `k_win` onto `A_j`, dependency-closed transfer adequacy guarantees `V(P_new, A_j ∪ {k_win}) = 1` within `B(θ_*)`, raising `M_{j,new}` from `0` to `1`, while the explicit semantic, dispatch, and Kraft non-regression guard ensures every previously solved task `P ∈ 𝒫` remains verified (`V(P, (A_j ∪ {k_win})(P)) = 1`) and finishes within `B(P)` and `B_dl` (if a prior task breaks semantically or sat at exact budget tightness `C_{A_j}(P) = B(P)` and `k_win` added `+1` dispatch step, the guard detects and rejects the regression rather than assuming free or interference-free transfer). QED.

## Exact Integer Interventional Causal Science

Passive observational logs couple cosmetic passenger flags to genuine causal mechanisms. Distinguishing real capability levers from confounded passengers requires surgical deterministic interventions (`do`-calculus) scored purely in exact integer deltas.

### Definition 6 (Exact Integer Architectural Intervention)

For a deterministic solver `A` parameterized by discrete component switches `z ∈ {0, 1}` and finite held-out suites `F_src` and `F_tgt` under fixed budget `B ∈ ℕ^3`:

- **Knockout delta:** `Δ_ko(z) := solved(A_full | do(z = 1), F_src) − solved(A_full | do(z = 0), F_src) ∈ ℤ`
- **Source knock-in delta:** `Δ_ki^{src}(z) := solved(A_base | do(z = 1), F_src) − solved(A_base | do(z = 0), F_src) ∈ ℤ`
- **Transfer knock-in delta:** `Δ_ki^{tgt}(z) := solved(A_base | do(z = 1), F_tgt) − solved(A_base | do(z = 0), F_tgt) ∈ ℤ`

### Theorem 4 (Causal Identifiability Under Observational Confounding)

Suppose historical archives show `100%` observational co-occurrence between a passenger switch `z_pass` and an active mechanism `z_mech`, while solver execution never branches on `z_pass`. Then passive correlation cannot separate them, whereas surgical interventions clamping `z_pass` while holding `z_mech` fixed yield exact integer zeros:

$$\Delta_{\mathrm{ko}}(z_{\mathrm{pass}}) = 0, \qquad \Delta_{\mathrm{ki}}^{\mathrm{src}}(z_{\mathrm{pass}}) = 0, \qquad \Delta_{\mathrm{ki}}^{\mathrm{tgt}}(z_{\mathrm{pass}}) = 0$$

while the active mechanism retains strictly positive integer delta under knockout or knock-in.

**Proof.** Clamping `do(z_pass = 1)` vs `do(z_pass = 0)` holds every active component and problem instance identically fixed. Since execution never branches on `z_pass`, both deterministic runs emit byte-identical traces and identical integer pass counts, giving exact zero difference on all three tests. QED.

Every candidate capability receives one of four mutually exclusive exact integer verdicts: `spurious` (all three deltas `≤ 0`), `causally_necessary` (`Δ_ko > 0`, `Δ_ki^{src} ≤ 0`), `causally_sufficient` (`Δ_ki^{src} > 0`, `Δ_ki^{tgt} ≤ 0`), or `cross_domain_transferable` (`Δ_ki^{src} > 0` and `Δ_ki^{tgt} > 0`).

## Fixed-Space Saturation and Open-Ended Expansion

### Theorem 5 (Finite-Space Saturation Bound)

Let `Ω = (S_0, M_0, 𝒫_0)` be a fixed finite state space, operator monoid, and problem-family set under finite integer budget `B ∈ ℕ^3`. Then the ambient universe `ℱ_max(Ω, B)` of distinct verified procedures executable within `B` has finite cardinality `N_max < ∞`. Along any monotone overhead-bounded library sequence `K_0 ⊆ K_1 ⊆ ... ⊆ ℱ_max(Ω, B)`, strict increases in discovery reach `|R_B(K_t)|` occur at most `N_max` times before exact saturation.

**Proof.** Finiteness of `Ω` and `B` restricts distinct bounded execution traces to a finite set `N_max < ∞`. The bounded integer sequence `0 ≤ |R_B(K_0)| ≤ |R_B(K_1)| ≤ ... ≤ N_max` admits at most `N_max` strict unit jumps. QED.

### Proposition 2 (Three Evolutionary Regimes)

Theorem 5 partitions long-horizon capability evolution into three nested regimes:

1. **Variation** tunes meta-policy parameters inside fixed `(S_0, M_0, 𝒫_0)` and saturates rapidly.
2. **Innovation** preserves Bitmask Pareto stepping stones and composes verified `P_DSL` predicates and combinators inside the closure of `(S_0, M_0)`, escaping greedy local traps while remaining bounded by `N_max`.
3. **Transformation** co-evolves richer verifiable families `𝒫_{t+1} ⊃ 𝒫_t` and extends the active ontology through cross-domain Plotkin anti-unification (`g ∘ φ = φ ∘ f`) and compositional `P_DSL` discovery, raising the ambient ceiling `N_max(t) < N_max(t + 1)` within external physical memory and step envelopes.
