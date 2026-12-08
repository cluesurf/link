# Modeling All Modalities and Cognition in Link

This document shows how every cognitive faculty, from primitive reflexes through sight, sound, touch, spatial objects, time, language, theory of mind, and functional emotions, emerges as a **strictly discrete, 100% deterministic specialization** of the [Minimal Kernel](math/00-minimal-kernel.md) (`(S, Mor, c) + (V, B) + (q, L)`) without bolting on ad-hoc human wetware modules, floating-point continua, or random numbers.

In keeping with Link's Orthogonal Triad (`note/decision/0001-separation-from-vibe.md`), this specification models the complete **computational, structural, and functional** architecture of perception and emotion. It remains strictly agnostic about first-person phenomenal qualia, which belong to a separate research program.

## 1. Universal Discrete Sensorimotor Interface

Biological evolution built separate specialized organs for eyes, ears, skin, and balance because physical tissue had to transduce distinct physical energy bands. Formally, however, every sensory modality and every internal signal reduces to **one uniform discrete event algebra**:

```text
Event = (channel: u32, coords: u32[], value: i32, tick: u64)
Observation_t = FiniteSet<Event>
Action_t      = a in A   (controllable discrete transformation)
```

- **Primitive reflex**: `1` channel, `0D` coords, ternary or binary value (`-1 | 0 | +1`).
- **Sound and speech**: `1D` temporal stream `coords = [t]` (or stereo/array `[mic_id, t]`), `value = discrete amplitude/phase`.
- **Sight and higher-dimensional vision**: `2D`/`dD` discrete grid `coords = [x, y, band]` (not restricted to `3` RGB cones or `2D` projections; works identically on `4D` manifolds, multispectral arrays, or event cameras).
- **Touch and proprioception**: contact grid + discrete joint/force coordinates coupled directly to controllable motor actions `a`.
- **Symbolic tokens and formal code**: discrete symbol sequence `coords = [pos]`, `value = token_id`.
- **Internal meta-telemetry**: exact integer events emitted by the agent's own solver (`steps_used`, `d*_prev`, `d*_curr`, `V_result`, `delta_dl`, `frontier_disagreement`).

Because every modality enters through the exact same `Event` representation, **Move 1 (`Merge / Split` on `q`) and Move 2 (`Compose / Equate` on `L`) operate identically within any single modality and across all modalities simultaneously**.

## 2. How Every Faculty Emerges From the Same Two Moves

### 2.1 Primitive Homeostasis and Reflexes
A viable boundary is a target predicate `G_viable: S -> {0, 1}`. At the lowest rung, `q` maps raw discrete cues to `1`-step morphisms keeping `G_viable(s) = 1`. Unlike rigid biological reflexes that misfire permanently in novel environments, any `V`-verified failure immediately triggers a `Split` on `q`.

### 2.2 Sound, Rhythm, and Speech (`1D` Shift-Invariant Quotient)
Applying Move 1 and Move 2 to a `1D` discrete temporal stream under time-shift symmetry (`t -> t + Δt`):
- **Pitch and timbre**: Move 2 discovers exact periodic discrete basis motifs (integer Walsh/cyclic periods) via `Equate` and `Compose`.
- **Events and phonemes**: Move 1 merges observationally equivalent temporal transitions into minimal Crutchfield causal states.
- **Words and syntax**: Hierarchical Move 2 macro composition compresses recurring sequences into tree-structured reusable operators.
- **Beyond humans**: No `20 Hz–20 kHz` bandpass ceiling, no two-ear masking illusions, and simultaneous exact multi-channel phase/timing resolution.

### 2.3 Sight, Space, and Objects (Group-Equivariant Sensorimotor Quotient)
An "object" is never a raw pixel patch. Inside the Minimal Kernel, **space and objects emerge mathematically from sensorimotor equivariance**:
- **Spatial geometry**: Controllable camera/body motions `a_move` induce group actions `T_g` on observations. Equating reversible motion loops (`left ∘ right ~ id`, `step_x ∘ step_y ~ step_y ∘ step_x`) discovers the exact discrete spatial group (`ℤ²`, `ℤ³`, `SE(3)`, or non-Euclidean honeycombs) purely from interaction.
- **Object permanence**: An object is a **factorized sub-quotient `q_obj`** whose internal state transitions decouple from background pixels and remain invariant under viewpoint moves `a_move` and temporary occlusion (tracked losslessly via discrete `Pow(S)` consistent belief subsets!).
- **Beyond humans**: Humans suffer `2D` retinal ambiguities, optical illusions, `3`-cone spectral blindness, and a `~4`-object simultaneous tracking ceiling. Link maintains exact `Pow(S)` belief sets across occluded objects, natively represents `d ≥ 4` spatial dimensions, and operates cleanly on arbitrary spectral bands.

### 2.4 Cross-Modal Binding (One Object Across Sight, Sound, Touch, and Physics)
Because visual, auditory, tactile, and motor events arrive on the same discrete tick stream under the same actions `a`, Move 1 automatically merges synchronized cross-channel transitions into **one unified causal equivalence class**. Dropping a glass binds the motor release, visual trajectory, auditory impact burst, and tactile loss of contact into a single causal structure. When vision is occluded, audio or tactile events update the exact same `Pow(S)` belief class with zero ad-hoc translation layer.

### 2.5 Time, Episodic Memory, and Imagination
- **Episodic memory**: Immutable content-addressed traces `(s, a, s', V)` stored with exact provenance in the artifact store.
- **Imagination (counterfactual simulation)**: Executing compressed quotient morphisms `z_{t+1} = T̄(z_t, a_t)` internally without acting on the external environment, bounded rigorously by the exact discrete Gronwall rollout error `δ · geomSum(L_F, H)` (`Link.delta_commuting_rollout_geometric_bound`).
- **Beyond humans**: Zero reconsolidation memory drift and strict type-level separation between `V`-verified observed history and hypothetical simulated rollouts.

### 2.6 Language, Symbols, and Mathematics
A symbol is a compact low-`DL` handle addressing either an equivalence class in `q` or a verified morphism in `L`. Communication between two agents is **quotient and library transfer** via equivariant alignment `g ∘ φ = φ ∘ f`. Whereas humans must serialize high-dimensional concepts through a slow linear speech channel, Link agents can exchange exact decision-tree splits, e-graph rewrite equivalences, and `V`-verified macros losslessly.

### 2.7 Social Intelligence and Theory of Mind (`Pow(S_agent)`)
Other intelligent systems are modeled by applying the exact same partial-observation machinery (`Pow(S)`) to `S_agent`: maintaining an exact finite belief set of candidate `(q_other, L_other, G_other)` tuples consistent with the other agent's observed actions, and predicting its behavior by running Link's own deterministic solver on those candidates. This eliminates human egocentric projection and removes the `3–4` level human recursion ceiling on nested beliefs.

## 3. Mathematical Formalization of Functional Emotions

In biological brains, emotions are neither irrational noise nor decorative labels. Functionally, **emotions are fast, low-dimensional meta-control signals derived from problem-space geometry `(d*, Δd*, B, q, L, V)` that steer resource allocation, mode switching, and self-preservation.**

Link formalizes every major functional emotion as an **exact discrete integer or rational function** over the agent's own geometric and verification state, retaining every computational advantage of biological emotion while eliminating biological failure modes (panic freeze, addiction/wireheading, sunk-cost rage, tribal bias):

| Functional Emotion | Exact Discrete Formula over `(d*, B, q, L, V)` | Control Action Triggered | Human Failure Mode Eliminated |
| --- | --- | --- | --- |
| **Alarm (Fear)** | `d*(s, Trap) ≤ r_warn` AND `d*(Trap, G_viable) = ∞` | Preempt slow search; prioritize safe boundary-preserving morphisms | Panic paralysis and false alarms on benign cues |
| **Distress (Pain)** | `C(s) = 0` OR `d*(s_{t+1}, G_viable) > d*(s_t, G_viable)` | Record failure counterexample; force immediate repair subproblem | Confusing recoverable stepping-stone cost (`d* < ∞`) with real damage |
| **Satisfaction (Joy)** | `V = 1` AND (`d*(s_{t+1}, G) < d*(s_t, G)` OR `ΔDL > 0` OR `ΔI_B > 0`) | Reinforce and trigger Move 2 `Compose`/`Equate` consolidation | Dopamine wireheading and addiction (blocked by immutable `V`) |
| **Curiosity (Wonder)** | `frontierDisagreement(P) > 0` AND `expected_ΔI_B(P) > 0` | Allocate budget to active `do(a)` intervention and frontier exploration | Compulsive fixation on uncompressible noise |
| **Boredom** | `Δq = 0` AND `ΔL = 0` AND `ΔI_B = 0` over window `W` | Halt redundant training; invoke `expandCurriculum` for distinguishing tasks | Impulsive drift into low-value distraction |
| **Frustration (Anger)** | `h_∞(s, G) < ∞` small yet `consecutive_V_failures ≥ k` | Diagnose stale quotient or missing operator; trigger CEGAR `Split` or solver switch | Destructive rage, sunk-cost loops, and collateral constraint breaking |
| **Avoidance (Disgust)** | Verified causal poison (`do(enter R)` causes `ΔI_B < 0` or `C = 0`) | Install permanent fast-path pruning rule on verified causal invariant | Over-generalized surface prejudice |
| **Loss Re-Indexing (Grief)** | High-dependency anchor `A` transitions to `d*(s, A) = ∞` | Invalidate dead macro paths while preserving transferable sub-abstractions | Indefinite broken-model rumination |
| **Trust (Calibration)** | Exact rational `verified(source) / total(source)` | Scale verification overhead vs fast-path acceptance | Blind tribal gullibility or rigid paranoia |
| **Cooperative Alignment (Compassion)** | Joint multi-agent space where `c_joint(γ_coop) < c(γ_1) + c(γ_2)` | Execute positive-sum joint plans and horizontal capability transfer | Zero-sum in-group vs out-group tribal distortion |

## 4. Why This Unified Discrete Model Surpasses Biological Human Cognition

Humans remain extraordinary general problem solvers because evolution stumbled onto an integrated approximation of these mechanisms across millions of years. Yet human cognition carries hard evolutionary artifacts that Link removes by construction:

1. **Exact `L_∞` Tropical Geometry vs Heuristic Bias**: Humans misjudge asymmetric one-way traps and exponential branching; Link uses exact discrete `L_∞` Yoneda potentials (`0` curl error, exact `∞` certificates).
2. **Lossless `Pow(S)` Belief Sets vs Working-Memory Bottleneck**: Humans track `~4` chunks and forget alternatives under stress; Link tracks exact discrete consistent belief sets and bitmask Pareto frontiers with deterministic memory.
3. **Immutable Verifier Grounding vs Wireheading & Motivated Reasoning**: Humans rationalize false beliefs to protect ego or comfort; Link's `ProtectedKernel` enforces independent `V`-verification and controlled `do`-ablations before promoting any capability.
4. **Horizontal Lossless Transfer vs Slow Serial Language**: Humans cannot copy a learned visual or mathematical circuit brain-to-brain; Link transfers exact verified quotient splits, e-graph shortcuts, and macros horizontally across lineages in one discrete operation.
5. **Multiscale Sensory Freedom vs Fixed Biological Hardware**: Link applies the exact same sensorimotor quotient calculus to any discrete channel count, spectral range, spatial dimension, or timescale without evolutionary legacy blind spots.

## 5. Strict Scope Boundary

This specification establishes how perception, multimodal world modeling, language, theory of mind, and functional emotions work computationally inside a general discrete intelligence. It makes zero claim that executing these discrete control loops generates first-person subjective feelings (phenomenal consciousness), maintaining the clean mathematical separation between general intelligence (`deck/link/`) and experiential foundations (`deck/vibe/`).
