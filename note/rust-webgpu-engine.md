# Scaling LinkAgent on Multi-Threaded Rust and WebGPU

This specification defines the integer compute architecture that scales [`LinkAgent`](agent-design.md) from small discrete graphs to multi-million-state problem spaces on multi-threaded Rust CPUs and WebGPU (`WGSL`) hardware with bit-exact parity.

Every distance, cost, potential, belief set, and Pareto frontier kernel runs exclusively over 32-bit and 64-bit integers (`u32`, `i32`, `u64`, `atomic<u32>`) with `INF = 0xFFFFFFFFu`. There are zero floating-point types, zero random number generators, and zero external Rust crate dependencies.

Implementations live in [`../code/rust/src/shaders.rs`](../code/rust/src/shaders.rs), [`../code/rust/src/engine.rs`](../code/rust/src/engine.rs), and the browser WebGPU explorer in [`../view/link-webgpu-sim.html`](../view/link-webgpu-sim.html).

## 1. Why Integer Semilattices Guarantee Bit-Exact CPU and GPU Parity

Standard neural and numerical GPU pipelines rely on floating-point reduction trees (`f32`, `f16`, `bf16`). Floating-point addition is neither associative nor invariant across fused multiply-add lowering, warp shuffle order, or thread scheduling:

```text
(a + b) + c  !=  a + (b + c)    in IEEE-754 floating point
```

As a result, running the same model on two GPU vendors, two thread counts, or CPU vs GPU drifts across generations and breaks exact rollback digests.

Link avoids floating-point drift completely because every parallel GPU kernel in `LinkAgent` reduces over a finite bounded commutative, associative, idempotent semilattice:

- **Bellman Relaxation (`BELLMAN_ATOMIC_MIN_WGSL`)**: meet-semilattice `(u32, min, INF)` using saturating integer addition `sat_add(a, b)` and `atomicMin` (`AtomicU32::fetch_min` on CPU).
- **Tropical `L_∞` Yoneda Distance (`TROPICAL_LINF_MONUS_WGSL`)**: join-semilattice `(u32, max, 0)` paired with exact Lawvere truncated subtraction `a ∸ b` (`INF ∸ INF = 0`, `INF ∸ fin = INF`, `fin ∸ INF = 0`).
- **Powerset `Pow(S)` Belief Stepping (`BELIEF_BITSET_STEP_WGSL`)**: join-semilattice `(u32, |, 0)` over packed 32-bit bitsets using `atomicOr` (`AtomicU32::fetch_or` on CPU) masked by exact observation compatibility words.
- **Bitmask Pareto Dominance (`PARETO_BITMASK_FRONTIER_WGSL`)**: exact integer partial order over `(solved_count, neg_steps, neg_dl, solved_bitmask_lo, solved_bitmask_hi)` with canonical lowest-index tie-breaking on exact duplicates.

### Schedule-Independent Fixed-Point Uniqueness

For unsigned integer edge weights `w >= 0`, every distance slot initializes to `INF` except anchor roots `dist[k, anchor_k] = 0`. Every `atomicMin` step reads a value `du >= d*(anchor_k, u)` and writes `min(dv, sat_add(du, w)) >= d*(anchor_k, v)`. Values decrease monotonically along a finite chain bounded below by exact shortest-path distance `d*`.

Whether threads relax edges in lockstep or asynchronously across warps, once a full sweep terminates with `changed[0] == 0`, every edge `(u, v, w)` satisfies `dist[k, v] <= sat_add(dist[k, u], w)` and every finite entry is witnessed by a concrete path of equal cost. Therefore the converged `u32` buffer is uniquely equal to the exact shortest-path table, producing zero bit differences across `1`, `2`, `4` CPU threads and across any WebGPU device.

## 2. Flat `u32` GPU Storage Buffer Memory Layout

All GPU buffers use flat, 4-byte-aligned `u32` arrays (with 16-byte-aligned uniform parameter headers and 32-byte-aligned frontier structs) to guarantee coalesced memory transactions and zero host-to-device serialization overhead.

### 2.1 `EdgeCSR` (Compressed Sparse Row Graph)

```text
Buffer: row_offsets : array<u32>   length = N + 1       bytes = 4 * (N + 1)
Buffer: col_indices : array<u32>   length = E           bytes = 4 * E
Buffer: weights     : array<u32>   length = E           bytes = 4 * E

Outgoing edges of node u occupy indices [row_offsets[u], row_offsets[u + 1]).
Canonical ordering sorts edges by (src, dst, weight) prior to upload.
```

### 2.2 `TropicalPotentials[K][N]`

```text
Buffer: potentials  : array<u32>   length = K * N       bytes = 4 * K * N

Row-major anchor-first layout:
  potentials[k * N + x] = f_k(x) = d(anchor_k, x) in [0, 0xFFFFFFFE] union { INF }

Query batch buffer:
  queries           : array<u32>   length = 2 * Q       pairs [src_q, dst_q]
  out_dist          : array<u32>   length = Q           d_inf(src_q, dst_q)
```

Storing each anchor channel `k` as a contiguous `N`-word row gives stride-1 coalescing during `BELLMAN_ATOMIC_MIN_WGSL` sweeps and tight cache locality when querying `f_k(src)` and `f_k(dst)` inside `TROPICAL_LINF_MONUS_WGSL`.

### 2.3 `BeliefBitsets[B][W]`

```text
W = ceil(N / 32) words per discrete belief set in Pow(S)

Buffer: cur_beliefs       : array<u32>          length = B * W
Buffer: action_for_belief : array<u32>          length = B         (INF = inactive)
Buffer: adj_masks         : array<u32>          length = A * N * W
Buffer: obs_masks         : array<u32>          length = B * W
Buffer: next_belief       : array<atomic<u32>>  length = B * W     (zero-cleared)

State s belongs to belief b iff:
  ((cur_beliefs[b * W + (s >> 5)] >> (s & 31)) & 1) == 1
```

Bitset propagation executes `B * N` threads with zero branch divergence across packed words. When `W = 2` (`N <= 64`), the two `u32` words match the Rust `u64` `step_belief_bitset` routine bit-for-bit.

### 2.4 `QuotientDecisionTree`

```text
Buffer: quotient_nodes : array<u32>   length = 4 * M    (16 bytes per node)

Node m occupies 4 contiguous u32 words:
  word 0 : tag_and_class   bit 31 = 1 for leaf (bits 0..30 = class_id), 0 for branch
  word 1 : predicate_id    decidable feature channel or predicate index
  word 2 : on_false_idx    child node index when predicate(s) == 0
  word 3 : on_true_idx     child node index when predicate(s) == 1
```

This 16-byte record aligns cleanly to GPU cache lines, supports branchless iterative descent from root `m = 0` without recursion, and updates append-only whenever the CPU CEGAR loop splits a contradicting leaf.

### 2.5 `FrontierBitmasks` (`AgentProfile`)

```text
Struct AgentProfile (32 bytes, power-of-two stride):
  offset  0 : solved_count      : u32   (0xFFFFFFFFu marks an inactive slot)
  offset  4 : neg_steps         : i32   (-total_steps, higher is better)
  offset  8 : neg_dl            : i32   (-library_dl, higher is better)
  offset 12 : solved_bitmask_lo : u32   tasks  0..31 solved bitset
  offset 16 : solved_bitmask_hi : u32   tasks 32..63 solved bitset
  offset 20 : pad0              : u32
  offset 24 : pad1              : u32
  offset 28 : pad2              : u32

Output buffer:
  non_dominated : array<u32>    length = M    (1u = survive, 0u = dominated)
```

Because specialist bitmask protection checks `(cand_lo & ~rival_lo) == 0 && (cand_hi & ~rival_hi) == 0`, two agents solving distinct task subsets never dominate each other even when one has a much lower total `solved_count`.

## 3. Compute Shader Dispatch Specification

All four shaders in [`../code/rust/src/shaders.rs`](../code/rust/src/shaders.rs) compile at `@workgroup_size(64)` with zero floating-point instructions:

- **`BELLMAN_ATOMIC_MIN_WGSL`**: dispatch `ceil((K * N) / 64)` workgroups per round. Reset `changed[0] = 0` before each pass and iterate until readback reports `changed[0] == 0` (at most graph diameter `D <= N - 1` rounds).
- **`TROPICAL_LINF_MONUS_WGSL`**: dispatch `ceil(Q / 64)` workgroups in a single pass. Early-exits the anchor loop immediately upon hitting `acc == INF`, certifying unreachability in `O(1)` when the separating anchor fires early.
- **`BELIEF_BITSET_STEP_WGSL`**: zero-clear `next_belief`, dispatch `ceil((B * N) / 64)` workgroups in a single pass, and read back exact filtered successor bitsets.
- **`PARETO_BITMASK_FRONTIER_WGSL`**: dispatch `ceil(M / 64)` workgroups in a single pass. Every thread compares candidate `i` against all rivals `j != i` and writes `non_dominated[i]`.

## 4. Hybrid Multi-Threaded CPU and WebGPU Pipeline

Each generation of `LinkAgent` splits cleanly across GPU data-parallel kernels and CPU symbolic reasoning so neither side idles or copies unnecessary state:

```text
+-------------------------------------------------------------------------+
|  WEBGPU DEVICE (Massively Parallel Integer Semilattice Kernels)         |
|  1. BELLMAN_ATOMIC_MIN_WGSL     -> exact [K][N] tropical potentials     |
|  2. TROPICAL_LINF_MONUS_WGSL    -> batched A* heuristics & INF gating   |
|  3. BELIEF_BITSET_STEP_WGSL     -> batched Pow(S) belief transitions    |
|  4. PARETO_BITMASK_FRONTIER_WGSL-> non-dominated frontier bitmask filter|
+------------------------------------+------------------------------------+
                                     | flat u32 staging transfer + 0-diff parity check
                                     v
+-------------------------------------------------------------------------+
|  MULTI-THREADED RUST CPU (Symbolic Structure & Immutable Verification)  |
|  1. CEGAR Splitter       : locate earliest V-counterexample, split leaf |
|  2. Bisimulation Merge   : Hopcroft coarsening back to minimal quotient |
|  3. E-Graph Equate       : union-find hash-consing for lower exec_cost  |
|  4. Macro Composition    : exact integer break-even amortization check  |
|  5. Meta-Morphism Engine : deterministic transferPredicate/Morphism     |
|  6. ProtectedKernel      : ground-truth primitive replay & rollback     |
+-------------------------------------------------------------------------+
```

### Parity Verification and Fallback Discipline

Because `engine.rs` implements the exact same integer semilattice operations over `std::thread::scope` and `AtomicU32`, the CPU engine serves simultaneously as:

1. A zero-dependency standalone production engine on headless servers and build hosts without GPUs.
2. A bit-exact differential oracle for WebGPU drivers (`0` `u32` mismatches across every potential, belief word, and Pareto decision).

## 5. Scaling Projections (`10^4` to `10^7` Discrete States)

Every buffer scales strictly linearly in `N`, `E`, and `K` with exact 32-bit integer precision up to path cost `4,294,967,294` (`INF - 1`) and zero `f32`/`f16` quantization loss.

Assume sparse directed problem graphs with average out-degree `8` (`E = 8 * N`) and `K = 16` Yoneda anchor channels:

- **Scale `N = 10^4` states (`E = 8 * 10^4` edges)**
  - `EdgeCSR`: `0.68 MB` (`row_offsets` 40 KB + `col_indices` 320 KB + `weights` 320 KB)
  - `TropicalPotentials[16][10^4]`: `0.64 MB`
  - Total GPU resident working set: `1.32 MB` (fits entirely inside GPU L2 cache)
  - Expected single Bellman round at `400 GB/s` memory bandwidth: `< 0.05 ms`

- **Scale `N = 10^5` states (`E = 8 * 10^5` edges)**
  - `EdgeCSR`: `6.8 MB`
  - `TropicalPotentials[16][10^5]`: `6.4 MB`
  - Total GPU resident working set: `13.2 MB` (fits inside high-end GPU L2/SLC)
  - Expected single Bellman round at `400 GB/s`: `< 0.4 ms`

- **Scale `N = 10^6` states (`E = 8 * 10^6` edges)**
  - `EdgeCSR`: `68 MB`
  - `TropicalPotentials[16][10^6]`: `64 MB`
  - Total GPU resident working set: `132 MB`
  - Expected single Bellman round at `400 GB/s`: `~4 ms` (full convergence across diameter `30` in `~120 ms`)

- **Scale `N = 10^7` states (`E = 8 * 10^7` edges)**
  - `EdgeCSR`: `680 MB`
  - `TropicalPotentials[16][10^7]`: `640 MB`
  - Total GPU resident working set: `1.32 GB` (fits comfortably in a single 8 GB to 16 GB consumer GPU)
  - Expected single Bellman round at `400 GB/s`: `~40 ms`

### Beyond `10^7` Concrete States via Quotient Compression

For concrete problem spaces exceeding `10^7` states, `LinkAgent` never materializes the full concrete state graph in GPU memory. Instead, CEGAR splitting and bisimulation merging maintain a quotient graph `Z = q(S)` of size `|Z| <= 10^6`, keeping `EdgeCSR` and `TropicalPotentials` permanently GPU-resident while expanding only frontier-relevant concrete witnesses on CPU.

### Zero Quantization Loss

In `f16` (10-bit mantissa) or `bf16` (7-bit mantissa), integer costs lose exact unit resolution above `2,048` and `128`, silently corrupting shortest-path tie-breaking and breaking `1`-Lipschitz admissibility (`f(y) <= f(x) + c`). Even `f32` loses exact integer representation above `2^24 = 16,777,216`. Operating natively on `u32` preserves exact unit resolution across `[0, 4,294,967,294]` with dedicated sentinel `0xFFFFFFFFu` for `INF`, guaranteeing mathematically sound A* admissibility and certified unreachability at every scale.
