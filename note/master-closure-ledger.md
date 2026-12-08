# Master Closure Ledger

Canonical status ledger for `@cluesurf/link` (`v0.1.0`), recording every machine-checked Lean 4 theorem, deterministic TypeScript verification suite, Rust unit test, and open formal obligation.

## Formal Proof Suite (`code/proof/`)

Toolchain: `leanprover/lean4:v4.35.0` (pure Lean 4 standard library, zero `sorry`, zero custom axioms, zero `native_decide`).

### `Link.ProblemSpace`

- `Link.path_append_length` proves admissible path concatenation adds lengths exactly.
- `Link.path_append_assoc` proves admissible path composition is strictly associative.
- `Link.path_triangle_inequality` proves bounded shortest-path transformational distance obeys the directed triangle inequality.
- `Link.three_distance_strict_separation` provides a certified finite graph witness proving strict inequality `d_S(s_i, s_g) < d_T(s_i, s_g)` (`1 < 5`).
- `Link.admissible_heuristic_lower_bound` proves every consistent admissible heuristic lower-bounds exact path cost for all admissible paths to the goal.

### `Link.ReversibleAssociative`

- `Link.reversibleEmbed_left_inverse` proves exact left invertibility of `U_R(x, y) = (x, (y + R(x)) mod 3)` for arbitrary `R`.
- `Link.reversibleEmbed_right_inverse` proves exact right invertibility of `U_R`.
- `Link.reversibleEmbed_order_three` proves `U_R³ = I` identically for every retrieval map `R`.
- `Link.reversibleEmbed_bijective_for_noninjective_R` proves a strictly non-injective many-to-one retrieval map embeds into a strict bijection.
- `Link.fixedLaw_tripartite_bijective` proves the fixed-law tripartite map `F(x, m, w)` is globally bijective with exact explicit inverse.
- `Link.fixedLaw_tripartite_realizes_distinct_behaviors` proves distinct coupling states `w₁ ≠ w₂` under the same immutable bijection `F` realize distinct effective input-output functions.
- `Link.deterministic_global_partial_observation_branching` proves a globally deterministic bijection paired with a coarse observation projection produces local branching uncertainty.

### `Link.CegarRefinement`

- `Link.splitMap_strictly_refines` proves a valid CEGAR split strictly increases the count of realized equivalence classes on finite `Fin n`.
- `Link.classCount_le_card` proves the realized equivalence class count never exceeds `|S|`.
- `Link.cegar_split_terminates` proves finite CEGAR refinement terminates in at most `|S| − 1` splits.
- `Link.behavioral_merge_preserves_transitions` proves merging transition-equivalent states preserves transition consistency.

### `Link.MacroComposition`

- `Link.macro_edge_preserves_reachability` proves adding a macro-edge witnessed by a base path preserves exact graph reachability.
- `Link.macro_edge_depth_compression` proves crystallizing a multi-step base path of length `k ≥ 2` reduces planning depth to `1`.
- `Link.equivariant_analogy_transfers_paths` proves an equivariant morphism `g ∘ φ = φ ∘ f` transports admissible paths at equal length across domains.
- `Link.orthogonal_triad_independence` proves all eight assignments of `(Intelligence, Utility, Valence)` in `Fin 8` are pairwise and jointly independent.

## Deterministic TypeScript Verification Suites (`test/verify/`)

- `test/verify/problem-space-three-distances.ts` verifies BFS, Dijkstra, A*, bidirectional search, strict `d_S < d_T` separation, computational search reduction `d_C` under admissible heuristics, macro-edge crystallization depth compression, and negative-control mutants.
- `test/verify/reversible-ternary-associative.ts` verifies `R(q) = V σ(Kᵀ q)`, Modern Hopfield monotonic energy descent, exact `U_R³ = I` bijection over non-injective retrieval maps, fixed-law tripartite learning `s = (x, m, w)`, partial-observation local branching, and negative-control mutants.
- `test/verify/cegar-autonomous-solver.ts` verifies live CEGAR Split, behavioral-equivalence Merge, resource-weighted macro Compose, bidirectional gap discovery `P_missing = (s_f, s_b)`, and equivariant transfer on a zero-label hidden-ontology grid-world and its surface-permuted isomorphic twin, plus fail-closed ablation mutants disabling Split, Merge, Macro Compose, and Transfer.

## Rust Crate (`code/rust/`)

- `ProblemGraph` with deterministic A* and bidirectional shortest-path search.
- `ReversibleTernaryEmbedding` verifying `U_R³ = I` and exact invertibility on arbitrary non-injective lookup tables.
- `CegarSplitter` verifying failure-driven state splitting, class count monotonicity, and bounded convergence.

## Open Formal Obligations

See [Complete Closure Roadmap](open/complete-closure-roadmap.md) for the six full research areas, including continuous Koopman-Crutchfield error bounds, multi-chart dynamic atlas optimization, rational VOC metareasoning proofs, and large-scale hidden-ontology `I_B(A, D)` benchmark suites.
