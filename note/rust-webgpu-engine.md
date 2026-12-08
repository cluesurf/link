# Scaling Link on Multi-Threaded Rust and WebGPU

This document specifies the integer compute architecture that scales [`LinkAgent`](agent-design.md) across multi-threaded Rust CPUs and WebGPU (`WGSL 1.0`) hardware with bit-exact parity.

Every distance, potential, ranked belief, quotient tree decision, and Pareto dominance kernel operates exclusively over 32-bit and 64-bit integers (`u32`, `i32`, `u64`, `atomic<u32>`) with `INF = 0xFFFFFFFFu`. There are zero floating-point operations in any compute kernel, zero random number generators, and zero external Rust crate dependencies.

Implementations live in [`../code/rust/src/shaders.rs`](../code/rust/src/shaders.rs), [`../code/rust/src/lib.rs`](../code/rust/src/lib.rs), [`../code/rust/src/engine.rs`](../code/rust/src/engine.rs), and the browser WebGPU runner in [`../view/link-webgpu-sim.html`](../view/link-webgpu-sim.html).

## 1. Integer Semilattices and Checked Lawvere Arithmetic

Floating-point reduction trees (`f32`, `f16`, `bf16`) depend on warp schedule and FMA lowering because `(a + b) + c != a + (b + c)`. Running identical workloads across GPU drivers or CPU thread counts drifts across generations and breaks deterministic rollback digests.

Link eliminates floating-point drift by expressing every parallel kernel over a finite commutative, associative, idempotent integer semilattice:

- **Bellman Relaxation (`BELLMAN_ATOMIC_MIN_WGSL`)**: meet-semilattice `(u32, min, INF)` using saturating addition and `atomicMin` (`AtomicU32::fetch_min` on CPU).
- **Tropical ALT and Cyclic Distance (`TROPICAL_LINF_MONUS_WGSL`)**: join-semilattice `(u32, max, 0)` with Lawvere truncated subtraction `a monus b` (`INF monus INF = 0`, `INF monus fin = INF`, `fin monus INF = 0`) plus optional modular cyclic coordinates `(theta(dst) - theta(src)) mod m`.
- **Sparse Spohn Ranked Belief (`SPARSE_SPOHN_BELIEF_WGSL`)**: min-plus Viterbi meet-semilattice `(u32, min, INF)` over sparse per-action CSR edges followed by exact `cost_monus_u32` rank normalization.
- **Arbitrary-Width Bitmask Pareto (`PARETO_BITMASK_FRONTIER_WGSL`)**: exact unsigned integer partial order over `(solved_count, total_steps, library_dl)` and arbitrary-width task bitmasks (`words_per_mask` `u32` words per candidate) with lowest-index canonical tie-breaking.
- **Quotient Decision Tree Evaluation (`QUOTIENT_TREE_EVAL_WGSL`)**: iterative branchless-friendly descent over packed 16-byte `QuotientNode` records compiled from failure-driven CEGAR refinement.

### Checked Lawvere Precondition

Saturating `u32` addition collapses sums `>= 0xFFFFFFFFu` into `INF`. If a reachable simple path ever reached `INF`, Lawvere residuation would break and a reachable goal could be misclassified as unreachable. Before running Bellman or Dijkstra potential passes, `CsrGraph::checked_max_path_bound()` (enforced inside both `parallel_bellman_relax` and `exact_single_source_dijkstra_counted`, as well as `buildCsr` in the browser runner) asserts in 128-bit integer arithmetic that:

```text
(num_nodes - 1) * max_edge_weight < 0xFFFFFFFF
```

When this check holds, no finite simple path can saturate into `INF`, and the Lawvere adjunction `cost_monus_u32(a, b) <= c  <==>  a <= cost_add_u32(b, c)` holds identically across all reachable distances. `CsrGraph::from_edges` also asserts `num_nodes <= u32::MAX`, rejects edges with weight `INF`, and deduplicates parallel `(u, v)` edges by retaining minimum weight.

### Zero-Cost Cycle Termination in Graph Search

Both `ProblemGraph::astar_search` and `ProblemGraph::bidirectional_search` track integer `hop_count` alongside `g_score` and break equal-cost ties strictly by `(next_hops, prev_node, action)`. Because a cycle strictly increases `hop_count`, parent pointers can never form a cycle even on zero-cost cycles, guaranteeing deterministic termination and optimal path reconstruction.

## 2. 2D WebGPU Dispatch and Flat Buffer Layouts

WebGPU 1.0 caps every dispatch axis (`maxComputeWorkgroupsPerDimension`) at `65,535` workgroups. A 1D dispatch at `@workgroup_size(64)` caps at `4,194,240` threads, which overflows immediately at `N = 10^6, K = 16` (`16,000,000` invocations).

Every shader in `shaders.rs` uses 2D dispatch via `compute_dispatch_2d(total_invocations)`:

```text
total_wgs  = ceil(total_invocations / 64)
dispatch_x = min(total_wgs, 65535)
dispatch_y = ceil(total_wgs / 65535)
grid_width = dispatch_x * 64
idx        = gid.y * params.grid_width + gid.x
```

This handles `160,000,000` invocations (`N = 10^7, K = 16`) with `dispatch_x = 65,535` and `dispatch_y = 39`, well inside hardware limits. Every uniform parameter block is padded to a strict multiple of 16 bytes, every shader stays at or below 7 storage buffers (within the WebGPU 1.0 baseline limit of 8 per stage), and every `workgroupBarrier()` executes strictly inside uniform control flow.

### 2.1 `EdgeCSR` (Compressed Sparse Row Graph)

```text
row_offsets : array<u32>   length = N + 1       bytes = 4 * (N + 1)
col_indices : array<u32>   length = E           bytes = 4 * E
weights     : array<u32>   length = E           bytes = 4 * E
```

Outgoing edges of node `u` span `[row_offsets[u], row_offsets[u + 1])`. The transpose graph `G^rev` uses the identical CSR structure to compute reverse potentials `g_k(x) = d(x, anchor_k)`.

### 2.2 Node-Major `[N][K]` Forward and Reverse ALT Potentials

```text
fwd_potentials : array<u32>   length = N * K    fwd[node * K + k] = d(anchor_k, node)
rev_potentials : array<u32>   length = N * K    rev[node * K + k] = d(node, anchor_k)
cyclic_coords  : array<u32>   length = N        optional modular phase theta(node)
```

Transposing from anchor-major `[K][N]` to node-major `[N][K]` places all `K = 16` potentials of a node into a single contiguous 64-byte cache line. During `TROPICAL_LINF_MONUS_WGSL`, each query reads two contiguous cache lines instead of `2K = 32` strided DRAM lines. During `BELLMAN_ATOMIC_MIN_WGSL`, 16 consecutive threads share the same source node `u` (broadcasting CSR metadata from L1) and update contiguous destination lines `dist[v * K + 0..15]`.

For each query `(src, dst)`, `TROPICAL_LINF_MONUS_WGSL` evaluates the exact admissible directed lower bound:

```text
d_ALT(src, dst) = max(
    max_k (fwd[dst * K + k] monus fwd[src * K + k]),
    max_k (rev[src * K + k] monus rev[dst * K + k]),
    cyclic_scale * ((theta(dst) - theta(src)) mod m)
)
```

Exact `K = N` Yoneda isometry (`0` error on every pair) is practical only on small or quotient graphs with `|Z| <= 10^4` (`400 MB` at `10^4`, versus `40 GB` at `10^5` and `4 TB` at `10^6`). On large graphs (`N = 10^5` to `10^7`), Link uses `K = 16` forward and reverse ALT landmarks (`O(N * K)` memory) paired with `k = 1` modular cyclic coordinates that compress unit directed cycles `C_n` from `k = n` down to one integer per node with zero error.

### 2.3 Sparse Per-Action CSR Spohn Ranked Beliefs (`SPARSE_SPOHN_BELIEF_WGSL`)

Dense bitset adjacency tables require `O(A * N^2 / 8)` memory (`10 GB` at `N = 10^5` and `1 TB` at `N = 10^6`) and overflow `u32` indexing. Replacing dense adjacency masks with sparse per-action CSR reduces memory to `O(A * E)`:

```text
struct SparseBeliefEdge { target: u32, fault_cost: u32 }  // 8 bytes, #[repr(C)]
row_offsets         : array<u32>              length = A * N + 1
edges               : array<SparseBeliefEdge> length = E_total
cur_ranks           : array<u32>              length = B * N
action_for_belief   : array<u32>              length = B       (validated: action < num_actions)
obs_faults          : array<u32>              length = B * N
next_ranks          : array<atomic<u32>>      length = B * N   (initialized to INF)
min_rank_per_belief : array<atomic<u32>>      length = B       (initialized to INF)
```

Entry point `main` computes unnormalized min-plus Viterbi ranks `beta_tilde'(v) = min_s (beta(s) + tau(s, a, v) + lambda(v, o))` and tracks `min_rank_per_belief[b]`. Entry point `normalize` subtracts `min_rank_per_belief[b]` via `cost_monus_u32`. When all transition and observation fault costs lie in `{0, INF}`, `{s | beta'(s) == 0}` recovers exact unweighted `Pow(S)` filtering identically. Under a genuine state-corrupting 1-bit sensor flip (where a noisy tick emits an observation that matches a wrong state at `obs_fault = 0` while the true state incurs `obs_fault = 1`), unweighted `Pow(S)` either collapses to the empty set or commits irreversibly to the wrong state, while Spohn ranked belief retains the true state at anomaly rank `1`, decrements the remaining cumulative fault budget cleanly along contingent branches, and recovers on subsequent confirmation.

### 2.4 Arbitrary-Width Tiled Bitmask Pareto (`PARETO_BITMASK_FRONTIER_WGSL`)

```text
struct AgentProfileGpu {   // 16 bytes, #[repr(C)] exact ABI match with Rust
    solved_count: u32,     // INF = inactive slot
    total_steps: u32,      // lower is better (unsigned u32, zero i32 negation wrap)
    library_dl: u32,       // lower is better
    flags: u32,            // bit 0 = inactive/quarantined
}

profiles      : array<AgentProfileGpu>   length = M
bitmasks      : array<u32>               length = M * words_per_mask
non_dominated : array<u32>               length = M
```

Supporting `words_per_mask` `u32` words removes the 64-task ceiling and masks trailing bits in the final word with `params.last_word_mask`. Each workgroup loads 64-candidate rival blocks into `var<workgroup> tile_profiles: array<AgentProfileGpu, 64>` and rejects dominated scalar headers from shared memory before issuing global bitmask reads. When truncating a non-dominated frontier to fixed width `W`, `truncate_frontier_preserving_specialists` retains the scalar champion and unique or rarest-task specialists via greedy set cover before filling remaining slots by scalar rank.

### 2.5 Packed 16-Byte CEGAR Quotient Tree (`QUOTIENT_TREE_EVAL_WGSL`)

```text
struct QuotientNode {      // 16 bytes, #[repr(C)] matching QuotientNodeGpu
    feature_idx: u32,      // integer observation channel index
    op_and_thresh: u32,    // bits 31..30: Eq/Ge/Lt/BitTest, bits 29..0: biased i32 threshold
    left_or_class: u32,    // leaf class id, or false-branch child index
    right_or_flag: u32,    // bit 31 = is_leaf, bits 30..0 = true-branch child index
}
```

`CegarSplitter::to_quotient_tree` compiles learned CEGAR splits (including coupled XOR predicates discovered via canonical order-independent witness-pair fallback) into a balanced binary decision tree over actual observed base channel values with exact `Eq` leaf guards routed to a shared `INF` leaf at index `1`. Out-of-range or gap base values return `INF` cleanly instead of silently aliasing onto neighboring buckets, and a separate predicate-only tree (`pred_nodes`) lets callers fall back to `(base_val, predicate_bits)` cleanly. Tree depth is capped at `<= 64`, predicate splits at `<= 10`, and total compiled nodes at `<= 65,536`, executing iteratively in `O(log R + |predicates|)` steps on both CPU and GPU.

## 3. Multi-Threaded Parity and Hardware Validation

- **Pre-Atomic Check and Workgroup Coalescing**: `BELLMAN_ATOMIC_MIN_WGSL` reads `atomicLoad(&dist[dst_idx])` before issuing `atomicMin`, avoiding atomic cache-line invalidation on non-improving relaxations, and reduces `local_changed` into `var<workgroup> wg_changed` so `changed[0]` is written at most once per 64-thread workgroup.
- **Batched GPU Command Submissions**: `view/link-webgpu-sim.html` encodes up to 8 Bellman passes per command encoder submission (clearing `changed[0]` before the final pass of each batch) instead of stalling on a synchronous `mapAsync` PCIe readback every single round.
- **Fail-Closed Shader and Pipeline Validation**: In Rust, `validate_wgsl_module` lexes and structurally validates all five shaders (balanced delimiters, zero floats or randomness tokens, zero negated `i32` cost fields, WGSL struct alignment and implicit-padding verification, 16-byte uniform alignment, token-exact `params.field` liveness for every non-padding uniform field, 2D dispatch, <= 8 storage buffers, and control-flow nesting verification rejecting `workgroupBarrier()` inside `if`/`else`/`switch`/`while` or barrier-containing loops with direct `break`/`continue`). In the browser, `link-webgpu-sim.html` uses zero `Math.*` calls and zero floating-point literals across its entire solver and UI script, awaits `getCompilationInfo()`, compiles every pipeline with `createComputePipelineAsync`, wraps every validation error scope and GPU buffer cleanup in `try/finally`, guards `minBindingSize` and empty arrays, serializes async evolution steps behind a run-token mutex, and clearly displays `"WebGPU Inactive: Running Pure Integer JS Mirror"` whenever no GPU adapter is present.
- **Zero-Atomic Persistent Rust Threads**: On CPU, `parallel_dijkstra_potentials` partitions anchors across persistent worker threads with zero atomics and zero per-round thread spawns, while `parallel_bellman_relax` uses a persistent `std::sync::Barrier` pool for bit-exact GPU differential testing and counts strictly genuinely relaxed edges (skipping `du == INF` nodes).

## 4. Measured Rust Benchmarks and Hardware Scaling

### Measured Disjoint Evolution Benchmark (`F_train = 20` vs `F_eval = 24`)

Measured identically in both Rust (`cargo test --release -- --nocapture`, `test_real_opaque_evolution_blum_hardt_ladder_and_wireheading_blocks`) and the browser pure-integer mirror (`view/link-webgpu-sim.html`) with fail-closed `assert_f_train_eval_disjoint()` verification proving `F_train ∩ F_eval = ∅` across all four families (including three structurally distinct held-out POMDP worlds in `F_eval`), zero `SearchFocus` solver lockouts, identical `F_train` access for every baseline, 100% probe billing (zero discounts), opaque `KernelMeteredEnv` Hanoi execution (zero analytical `h_admissible()` oracle, zero `S_3` permutation closure), semantic `IntEGraph` valuation-grid axiom verification, and an unconditional Blum-Hardt Ladder cap. On known-map directed graph tasks, `solve_directed_graph` meters **post-potential amortized A* search efficiency** (comparing reactive greedy, symmetric `L_1` landmarks, and directed `[N][K]` forward+reverse tropical ALT over identical precomputed canonical landmarks) rather than single-shot preprocessing plus search:

- **GreedySurfaceBaseline (trained on `F_train`, audited on `F_eval`)**: `2 / 24` (`8%`).
- **SymmetricL1Baseline (genuine symmetric `L_1` landmark A*, trained on `F_train`, audited on `F_eval`)**: `3 / 24` (`13%`).
- **GreedyWidth1Baseline (width `1` scalar hill-climber, identical operators, 5 generations)**: `17 / 24` (`71%`).
- **LinkAgent (width `8` specialist-preserving Bitmask Pareto + 1-bit Blum-Hardt Ladder, 5 generations)**: `24 / 24` (`100%`, `[6, 6, 6, 6]` across all 4 families, `4` Ladder promotions).
- **Opaque Metered 4-Disk Hanoi (Macro-Subsumption Hierarchical Search vs uninformed opaque BFS)**: `205` kernel-metered probes with `F_train`-mined Ski-Rental macros versus `388` kernel-metered probes without macros, using zero analytical heuristic.
- **Adversarial Wireheading Suite (`ProtectedKernel`)**: `4 / 4` rejected with zero champion digest drift (`3` hard audit rejections for `TamperClaimMismatch`, `ForgedMacroExecCost`, and semantic `UnsoundRewriteAxiom` plus `1` `BelowLadderThreshold` rejection for Goodhart `QuotientTree` predicate drop).

### Measured Multi-Threaded Rust Release Benchmark (`N = 100,000`)

Measured via `cargo test --release -- --nocapture` (`test_large_scale_100k_nodes_800k_edges_benchmark`) on a deterministic directed sparse graph with `N = 100,000` states, `E = 800,000` edges (out-degree `8`), `K = 16` forward and reverse ALT landmarks, and `4` CPU worker threads:

- **GPU-resident footprint (`CSR + fwd[N][16] + rev[N][16]`)**: `19,600,004` bytes (`19,140 KiB` / `18.69 MiB` binary, `19.60 MB` decimal: `6.80 MB` CSR + `6.40 MB` forward + `6.40 MB` reverse).
- **Persistent 4-thread zero-atomic Dijkstra (`32` SSSP solves, `25,600,000` genuine relaxations)**: `~123` to `130 ms` (`~196M` to `208M` genuine edges/sec).
- **Batched `[N][16]` forward+reverse ALT queries (`200,000` queries)**: `~15.5` to `21 ms` (`~9.6M` to `12.9M` queries/sec).
- **Correctness and tightness audit (`4 x 64 = 256` sampled pairs vs ground-truth Dijkstra)**: `0` admissibility violations, `564 / 1000` (`56.4%`) mean lower-bound tightness on a small-world directed topology.

### Hardware Scaling Budgets (`10^4` to `10^7` States)

Assume directed sparse graphs with out-degree `8` (`E = 8 * N`) and `K = 16` forward and reverse ALT landmarks (`32` `u32` values per node = `128 B/node`):

- **Scale `N = 10^4` states (`E = 8 * 10^4` edges)**
  - `EdgeCSR` takes `0.68 MB`, `[10^4][16]` forward + reverse potentials take `1.28 MB`, and the total resident set is `1.96 MB` (fits inside GPU L2 cache).
  - Exact `K = N` Yoneda isometry is also feasible at this scale (`400 MB` single direction).
- **Scale `N = 10^5` states (`E = 8 * 10^5` edges)**
  - `EdgeCSR` takes `6.8 MB`, `[10^5][16]` forward + reverse potentials take `12.8 MB`, and the total resident set is `19.6 MB`.
  - Fits well below WebGPU's `128 MiB` default `maxStorageBufferBindingSize`.
- **Scale `N = 10^6` states (`E = 8 * 10^6` edges)**
  - `EdgeCSR` takes `68 MB` (`col_indices` `32 MB` + `weights` `32 MB` + `row_offsets` `4 MB`).
  - Forward `[10^6][16]` potentials take `64 MB`, reverse potentials take `64 MB`, and the total resident set is `196 MB`.
  - Every individual storage buffer stays below WebGPU's `128 MiB` default binding limit. Because irregular CSR scatter and `atomicMin` updates achieve roughly `20%` to `35%` of peak streaming memory bandwidth (`80` to `140 GB/s` effective on a `400 GB/s` card), expect roughly `10` to `20 ms` per dense Bellman sweep across all `16` channels (and faster once the active frontier shrinks).
- **Scale `N = 10^7` states (`E = 8 * 10^7` edges)**
  - `EdgeCSR` takes `680 MB` (`col_indices` `320 MB`, `weights` `320 MB`, `row_offsets` `40 MB`).
  - Forward `[10^7][16]` potentials take `640 MB`, reverse potentials take `640 MB`, and the total resident set is `1.96 GB`.
  - Exceeds WebGPU's default `128 MiB` `maxStorageBufferBindingSize` and `256 MiB` `maxBufferSize`. Deploying `N = 10^7` on WebGPU requires requesting higher `requiredLimits` from the adapter (supported up to `1` to `4 GiB` on desktop GPUs) or partitioning anchors into `K = 4` chunks (`160 MB` per chunk) and edge ranges across tiled passes. At realistic `80` to `140 GB/s` effective scatter bandwidth, expect roughly `100` to `200 ms` per full Bellman sweep.

For concrete environments larger than `10^7` states, CEGAR splitting (`QuotientNodeGpu`) and bisimulation coarsening compress the active planning graph into a quotient space `|Z| <= 10^6` while keeping all verification grounded on opaque concrete replay.

### Zero Integer Quantization Loss

In `f16` (10-bit mantissa) and `bf16` (7-bit mantissa), unit integer distances lose exact resolution above `2,048` and `128`, breaking shortest-path tie-breaking and `1`-Lipschitz admissibility. Even `f32` loses exact unit integer precision above `2^24 = 16,777,216`. Operating natively on checked `u32` preserves exact unit resolution across `[0, 4,294,967,294]` with sentinel `0xFFFFFFFFu` for `INF`.
