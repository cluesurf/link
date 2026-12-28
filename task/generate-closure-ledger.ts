/**
 * Deterministic Closure Ledger Generator for @cluesurf/link.
 *
 * Reads live repository ground truth directly from:
 *   - task/model-table.json
 *   - code/proof/lean-toolchain, code/proof/Link/*.lean, code/proof/Statements.lean, code/proof/Axioms.lean (if present)
 *   - code/index.ts
 *   - code/rust/src/{lib.rs,engine.rs,shaders.rs}
 *   - task/check-verify.ts and test/verify/*.ts
 *   - note/math/05-open-mathematical-problems.md
 *
 * Produces a deterministic, drift-free note/master-closure-ledger.md organized into four
 * explicit epistemic tiers:
 *   1. Proved in Lean 4.35.0
 *   2. Verified in Code
 *   3. Controlled Experiments and Ablation Benchmarks
 *   4. Planned Extensions and Open Obligations
 *
 * Strictly discrete and 100% deterministic: zero timestamps, zero floating-point math, zero randomness.
 * Pass `--check` to verify note/master-closure-ledger.md matches generated output without writing.
 */

import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

interface ModelEntry {
  readonly id: string
  readonly name: string
  readonly group: string
  readonly verdict: 'proved' | 'demonstrated' | 'open'
  readonly lean_module: string
  readonly lean_theorems: readonly string[]
  readonly ts_module: string
  readonly verify_suite: string
  readonly rust_module: string
}

interface ModelTable {
  readonly schema_version: number
  readonly package_name: string
  readonly models: readonly ModelEntry[]
}

interface SuiteSpec {
  readonly group: string
  readonly relPath: string
}

interface LeanModuleAudit {
  readonly moduleName: string
  readonly relPath: string
  readonly modelIds: readonly string[]
  readonly modelNames: readonly string[]
  readonly headlineTheorems: readonly string[]
  readonly declaredTheoremCount: number
  readonly inStatementsCount: number
  readonly inAxiomsCount: number
  readonly sorryCount: number
  readonly nativeDecideCount: number
  readonly customAxiomCount: number
}

interface TsModuleSummary {
  readonly relPath: string
  readonly exportKind: 'canonical-root' | 'namespaced'
  readonly exportAlias: string | null
  readonly summary: string
}

interface RustModuleSummary {
  readonly relPath: string
  readonly summary: string
  readonly highlights: readonly string[]
}

const TS_MODULE_DESCRIPTIONS: Readonly<Record<string, string>> = Object.freeze({
  'code/base/minimal-kernel.ts':
    'Single canonical discrete base (`DiscreteCost`, `ExactRatio`, viability-collapsed `LexParetoCost` with absorbing top `T`, `paretoAntichainMin`, `paretoAntichainUnion`, and `paretoAntichainMinkowskiAdd`, guarded `RankedBelief<S>`, `ContingentPolicyTree`, `DiscretePredicateAst` `P_DSL` synthesis, top-down coinductive Moore `StateQuotient` refinement, Kraft-valid `MorphismLibrary` with 2-competitive `OnlineSkiRentalAmortizer` and Stratified `Equate`, `[N][K]` `TropicalLandmarkQuasimetric` + `CyclicCoordQuasimetric`, and `ImmutableBoundary` with kernel-owned IR execution and 1-bit Blum-Hardt Ladder).',
  'code/base/intelligence-foundation.ts':
    'Canonical formal ontology of `Problem` (current-to-desired state gap on a directed action graph), `Solution` (verified admissible path), `ResourceBudget` `B = (B_steps, B_mem, B_dl)`, `BoundedSolver`, and `evaluateSolverCapability` `I_B(Ag, F)` mirroring all 9 foundation theorems in `Link.IntelligenceFoundation`: substrate-independence isomorphism invariance, anti-lookup-table `B_dl` obstruction, exponential blind traversal vs quotient-compressed linear search, autonomous coherence ascent vs external problem solving, dynamic problem-space reconstruction after shift, sound space-compression lifting, closed-loop feedback policies, directed cycles/undirected embedding/traps, and state-delta skill generalization.',
  'code/base/adaptive-intelligence.ts':
    'Pure-discrete mirror of all 6 realizability theorems in `Link.AdaptiveRealizability` plus the `AdaptiveGeneralAgent` runtime: unbypassable fuel-metered `SolverProgram` VM (`runMeteredVm`, `programBits`), joint cumulative learning-plus-solving budget capability, observation-gated `alias_split` vs `shift_reset` diagnosis with exact quotient edge re-projection and `(R + 1) * n * a` mistake bound, hierarchical subgoal chaining (`solveViaSubgoalChain`), oracle-free library scanning with deduplicating fixed-`B_dl` LRU skill distillation and consecutive dwell hysteresis, anytime monotone incumbent tracking, and viability-guarded safe exploration.',
  'code/base/concept-universe.ts':
    'Decoupled pure-discrete factored concept-universe simulator (`ConceptSlots`, `ConceptOperator`, `createConceptUniverseEnvironment`, `createCraftBeaconConceptUniverse`) modeling world state purely as discrete concept slots independent of physical spacetime for live `AdaptiveGeneralAgent` benchmarks.',
  'code/base/autonomous-subgoal.ts':
    'Autonomous causal-unlock subgoal discovery (`discoverSlotUnlockSubgoals`, `detectUnlockCycle`, `runAutonomousHierarchicalTreeSearch`) mirroring Theorems 16–17: extracts non-clobbering milestone chains directly from observed factored slot transitions via Kahn topological sorting, Hasse transitive reduction, contradictory-slot fail-closure, and exact Tarjan SCC cycle isolation.',
  'code/base/pure-observation-splitting.ts':
    'Pure-observation active distinguishing probe engine (`runObservationProbe`, `computeProbeSignature`, `synthesizeDistinguishingProbe`, `PureObservationSplitter`, `wrapEnvironmentWithPureObservationIdentity`) mirroring Theorems 18–19: splits aliased states with zero `encodeState` oracle access using injective JSON probe signatures, metered counterfactual simulator queries, stale-signature shift flushing, and explicit probe-capacity separation.',
  'code/base/parametric-concept-worlds.ts':
    'Parametric discrete concept-world suite and isomorphic schema transfer engine (`createParametricCraftingChainWorld`, `createLatentLockChamberWorld`, `createShiftingProtocolRelayWorld`, `createIsomorphicTwinWorld`, `createCyclicLockNegativeControlWorld`, `verifyConceptWorldIsomorphism`, `transferSkillActions`) mirroring Theorem 20.',
  'code/base/noisy-sensor-recovery.ts':
    'Pure-discrete bounded-glitch Hamming sensor recovery (`exactHammingDistance`, `verifyCodebookSeparation`, `decodeBoundedGlitchObservation`, `buildNoisyRecoveryProblem`), stateful Spohn glitch-versus-shift shield (`SpohnGlitchShield`), and live `AdaptiveGeneralAgent` noisy wrapper (`createRedundantNoisyConceptWrapper`) mirroring Theorem 21.',
  'code/base/reset-free-homing.ts':
    'Reset-free viable homing probe synthesis and strictly non-rewindable live runner (`LiveResetFreeRunner`, `buildResetFreeHomingProblem`, `buildViableGoalProblem`, `synthesizeViableHomingSequence`, `executeLiveResetFreeHomingAndPlan`, irreversible consumable vial witness, and destructive-probe negative control) mirroring Theorem 22.',
  'code/base/raw-stream-discovery.ts':
    'Autonomous raw-stream fact and channel discovery (`buildFeatureDiscoveryProblem`, `discoverRelevantChannels`, `projectRawToConceptSlots`, `createRawDistractorStreamWorld`) collapsing distractor-heavy raw integer vectors into minimal sound `SpaceCompression` quotients and feeding anonymous projected slots straight into autonomous subgoal discovery, mirroring Theorem 23.',
  'code/base/autonomous-isomorphism.ts':
    'Sound and complete zero-hint concept-world isomorphism discovery (`buildIsomorphismDiscoveryProblem`, `discoverWorldIsomorphism`, `discoverConceptWorldIsomorphism`, `discoverAndTransferConceptSkill`) discovering exact hidden state and action bijections across renamed worlds and failing closed on broken or cyclic controls, mirroring Theorem 24.',
  'code/base/universal-solver.ts':
    'Scale-invariant universal deterministic solver (`solveUniversalProblem` exact Dijkstra with fail-closed `minDroppedMemoryCost` optimality enforcement and `actionsFor` admissibility checking via `verifyPlanOnProblem`), meta-level specialization (`buildSpecializationMetaProblem`), and `SelfSpecializingUniversalSolver` with bounded LRU specialist caching and live soundness verification mirroring Theorem 25.',
  'code/base/recursive-self-specialization.ts':
    'Autonomous compositional specialist synthesizer and unbounded curriculum scaling engine (`SpecialistAst`, Kraft-McMillan prefix-free Elias-gamma `eliasGammaBits` and `computeLibraryBits`, two-part unconditional MDL gate `passesSkillPromotionMdlGate`, bottom-up `synthesizeComposedSpecialist`, procedural block and two-skill composite curriculum worlds, and `AutonomousCurriculumSpecializer` with bounded LRU caching and live shift eviction) mirroring Theorem 26.',
  'code/base/branching-parameterized-skills.ts':
    'Fuel- and depth-bounded branching/parameterized skill runtime (`BranchSkillExpr`, Kraft-McMillan prefix-free tags `2, 2, 3, 3, 3, 3`, iterative `computeBranchSkillBits` and `formatBranchSkillExpr`, explicit-stack `executeBranchSkill` with pre-admissibility `isActionSafe`, non-progressing `while_fuel` guard, and `maxControlSteps` DoS cap, collision-free `canonicalValueKey`, automatic structural anti-unification `antiUnifyTracesToParameterizedSkill`, and observation-conditioned `synthesizeBranchingGateSkill`) mirroring Theorem 27.',
  'code/base/untrusted-proposer-firewall.ts':
    'Vendor-agnostic untrusted-proposer firewall and persistent skill store (`UntrustedModelProposer`, `AsyncUntrustedModelProposer`, `VerifiedTaskEnvironment`, `ObservationPredicateSpec` alias refinement, exact `JointOracleBudget`, pure-integer FIPS-180-4 UTF-8 `sha256HexUtf8` content-addressed `ContentAddressedSkillStore` with fail-closed tamper and schema rejection, Blum-Hardt holdout safety gating `verifyMonotoneSuiteLift`, cascade-safe `call(skillIndex)` eviction remapping, and `ProposerFirewallAgent`) mirroring Theorem 28.',
  'code/base/parametric-codec-synthesis.ts':
    'Executable prefix-free bitstream codec (`encodeNatFixed`/`decodeNatFixed`, `encodeEliasGamma`/`decodeEliasGamma`, `encodeParamSkillBits`/`decodeParamSkillBits`, `encodeParamLibraryBits`/`decodeParamLibraryBits`), call-site argument passing (`call(idx, argActions)`) with 2-level hierarchical nesting, and structural anti-unification (`antiUnifyActionTraces`, `computeEncodedFamilyMdl`) mirroring Theorem 29.',
  'code/base/approximate-morphism-transfer.ts':
    'Partial world morphism transfer with bounded local repair (`transferPlanWithLocalRepair`, `discoverPartialMorphismAndTransfer`, `createDriftedDetourRelayWorld`, `createUnbridgeableCutWorld`, `createNonViableDetourWorld`) honoring symmetric cost slack, action admissibility, repair radius/cost/defect budgets, and fail-closed unbridgeable cut rejection mirroring Theorem 30.',
  'code/base/autonomous-skill-indexing.ts':
    'Zero-`familyId` structural problem signature derivation (`extractStructuralProblemSignature`), balanced AVL `BalancedSkillIndex` (`O(log K)` lookup), honest multi-skill batch cost accounting (`computeHonestIndexedBatchCost`), iterative multi-slot template parameter binding (`bindMultiSlotTemplateArguments`), and minimal sub-skill blame localization (`localizeTwoStageCompositeBlame`, `localizeCompositeSkillBlame`) mirroring Theorem 31.',
  'code/base/exact-rational-stochastic.ts':
    'Exact rational (`Q_>=0`, zero floats) majority reliability amplification (`exactMajority3FailureRate`, `exactMajorityKFailureRate`, `computeExactExpectation`), costly verifier screening (`computeCostlyVerifierPlan`, `ScreenThenVerifyEvaluator`), monotone zero-recall-loss proxy verifier refinement (`ProxyVerifierRefiner`), and certified reversible-basin safe online exploration (`certifyCommonReversibleBasin`, `ReversibleBasinExplorer`, `createCliffAndVaultWorld`) mirroring Theorem 32.',
  'code/base/unified-closed-loop.ts':
    'End-to-end closed-loop intelligence pipeline (`runUnifiedClosedLoopPipeline`) chaining noisy sensor decoding, exact rational amplification, Layer L2 raw-stream distractor collapse, safe reversible-basin probing, anti-unification + prefix-free bitstream round-trip, balanced AVL structural indexing, approximate morphism local-repair transfer, hazard-guarded firewall verification, and post-shift minimal blame recovery, plus constructive non-stagnating `CoupledCurriculumEscalator` mirroring Theorem 33.',
  'code/base/operational-sufficiency.ts':
    'Non-circular necessary-and-sufficient operational intelligence evaluator (`evaluateOperationalIntelligenceCriterion`), strict 4-pillar drop-one counterfeit minimality matrix (`evaluateFourPillarMinimalityMatrix`, `evaluateCoherenceAndGoodhartTampering`), constructive novelty verification beyond prior-library chaining `L0*` (`isChainedFromLibrary`, `verifyNoveltyBeyondLibraryChaining`), and executable 8-cell orthogonal triad verification (`constructOrthogonalTriadSystem`, `verifyAllEightOrthogonalTriadCells`) mirroring Theorem 34.',
  'code/base/higher-order-anti-unification.ts':
    'Higher-order branching/looping AST (`HoSkillExpr`) prefix-free codec (`encodeHoSkillBits`/`decodeHoSkillBits`, `encodeHoLibraryBits`/`decodeHoLibraryBits`), stack-safe `executeHoSkill` with pre-admissibility and non-progressing loop guards, structural anti-unification across `ifObs`/`whileFuel` (`antiUnifyHoExprs`), valley-crossing certified `Equate` search (`runBoundedPeakValleySearch`) vs greedy monotone trap, and exact compute-split break-even (`evaluateComputeSplitTradeoff`) mirroring Theorem 35.',
  'code/base/directed-gromov-hausdorff.ts':
    'Exact integer directed Lawvere correspondence distortion (`computeDirectedCorrespondenceDistortion`), `Map`-indexed composition (`composeDirectedCorrespondences`), deflated admissible heuristic transport (`transportDeflatedHeuristic`), binary-min-heap closed-set-reopening A* (`solveWithGhTransferredHeuristic`), graceful positive-gain drift pair, sharp unit-distortion cliff + local repair (`evaluateUnitDistortionCliff`), and infinite-distortion unreachability separation mirroring Theorem 36.',
  'code/base/curriculum-and-dynamic-paging.ts':
    'Coupled curriculum DAG topological scheduling separation and exact Karp-style `SetCover` reduction (`reduceSetCoverToCurriculum`), genuinely unguided `O(k^2)` prefix-free enumerator (`unguidedFindStageSolver`, `UnguidedCurriculumEscalator`) with universal percolation plateau verification, and non-stationary dynamic library paging (`LruSkillCache`, `beladyOptimalPaging`, `generateCruelAdversarialStream`, strict trace validator `runOnlinePagingPolicy`) mirroring Theorem 37.',
  'code/base/noisy-joint-representation.ts':
    'Non-axis-aligned `GF(2)` linear-parity relational concept discovery (`discoverRelationalParityQuotient`), concrete `1`-Lipschitz admissible Lawvere potential induction (`induceQuotientLawverePotential`), exact `spohnShieldStep`-aligned `NoisyShieldedQuotientLearner` surviving bounded `<= e` adversarial bit flips (`0` false splits, `|Z| <= M`), exact Dijkstra `evaluateMinimaxPlanningGap`, and `e + 1` breakdown converse mirroring Theorem 38.',
  'code/base/bounded-adversary-and-holdout.ts':
    'Deterministic binary de Bruijn sequence generator and verifier (`generateBinaryDeBruijnCycle`, `verifyBinaryDeBruijnCycle`) escaping bounded-history adversaries (exact `0` per-period payoff, `50%` Nash win rate), capacity-asymmetry exploit converse, finite-state pigeonhole collision detector, observation-only `createCoAdaptiveMetaAgent` linear win surplus, and exact integer Blum-Hardt Ladder procedural holdout generator-inversion resistance (`evaluateGeneratorInversionSecurityBound`, `verifyInversionResistanceExhaustively`) plus small-seed inversion overfitting attack mirroring Theorem 39.',
  'code/base/problem-space.ts':
    'Pure-discrete transition graphs (`ProblemGraph`), BFS, Dijkstra, A*, bidirectional search with missing-gap extraction, three-distance separation (`d_S < d_T < d_C`), and bi-cost-honest macro-edge crystallization.',
  'code/base/associative-memory.ts':
    'Exact clean-ancilla order-3 reversible ternary embedding (`U_f^3 = I`), fixed-law tripartite system, and exact integer Lyapunov associative recall.',
  'code/base/autonomous-representation.ts':
    'Opaque hidden-ontology, latent-latch, and bitwise XOR-lock worlds with zero-catalog ascending-`DL` `P_DSL` CEGAR refinement and equivariant analogy transfer.',
  'code/metric/quasimetric.ts':
    'Pure-discrete integer/`BigInt` asymmetric quasimetrics (`ExactDiscreteQuasimetric`, `[N][K]` Bellman-relaxed `TropicalPotentialQuasimetric`, `L_1` zero-curl witness, and `ExactRatio` Gauss-Jordan `DiscreteSuccessorMatrix`).',
  'code/search/portfolio.ts':
    'Pure-discrete step-metered 7-solver search portfolio (BFS, Dijkstra, A*, Bidirectional, Beam, AND-OR, and phase-resumed `LevinProgramAst` universal search) with exact admissibility auditing and `ExactRatio` scheduling.',
  'code/model/world-model.ts':
    'Pure-discrete factored causal world model, exact integer MDL + `ExactRatio` causal-state reconstruction (CSSR), and coinductive bisimulation reduction.',
  'code/memory/nine-system.ts':
    'Pure-`BigInt` balanced ternary VSA (`{-1, 0, 1}^D`), exact-integer associative memory, and nine-system witness memory architecture.',
  'code/abstract/egraph-and-library.ts':
    'Pure exact-integer executable IR (`Expr`), bounded DAG-aware E-Graph congruence closure (`extractBestDag`), genuine Plotkin structural anti-unification, and Kraft-checked Ski-Rental library compression.',
  'code/recurse/protected-kernel.ts':
    'Content-addressed `ArtifactStore`, `deepImmutableSnapshot` cloning, problem-generator detectors and POET transforms, `ExactRatio` `I_B` metering, and write/readout-isolated `ProtectedKernel` with 1-bit Blum-Hardt Ladder (`proposeLadderPromotion`).',
  'code/recurse/benchmarks.ts':
    'Domain-agnostic unified discrete benchmark harness (`UnifiedDiscreteSolver`), opaque discrete environments, and controlled ablation runners.',
  'code/ecology/capability-ecology.ts':
    'Exact `BigInt`/`ExactRatio` break-even economics, 2-competitive deterministic Ski-Rental with corpus bloat tax, Bitmask Pareto stepping-stone frontiers, executable `G(theta)` co-evolution, and surgical integer `do`-ablation science.',
  'code/agent/link-agent.ts':
    'Domain-agnostic `LinkAgent` solver built directly on `code/base/minimal-kernel.ts` with zero hardcoded solution tables, zero predicate catalogs, fuel-metered probes, and stratified refutable `Equate`.',
  'code/agent/simulation.ts':
    'Equal-budget experimental simulator comparing `LinkAgent` against `GreedySurfaceBaseline`, `SymmetricL1Baseline`, and `GreedyWidth1Link` across withheld domains.',
  'code/agent/multimodal-and-emotion.ts':
    'Factored equivariant `64 x 64` multi-object occlusion tracking, non-Abelian `SE(2)` sensorimotor discovery, Two-Curtain active sensing, Two Kernel Control Laws (`Win(G_viable)` and marginal return `k = 1` split), calibrated stake-weighted trust, strict bilateral Individual Rationality (`evaluateCooperation`), `DiscreteTwoPlayerGame` pure-minimax saddle separation, `BoundedRankedToM` Level-`0..2` cyclic-duel opponent modeling, and static-world Tropical/Spohn `DiscretePragmaticSignaler` Lewis-RSA signaling.',
  'code/graph/dpo-and-partial-order.ts':
    'Adhesive double-pushout (DPO) typed attributed graph rewriting with dangling-edge gluing guard, read-tracked parallel independence and Local Church-Rosser commutation, Godefroid sleep-set `(W, D)` partial-order planner with fresh-ID incarnation safety and iso-transported sleep keys, structured graph cospan pushouts with Edmonds-Karp automatic separator discovery, and provenance quantale residuation.',
  'code/model/ranked-psr-and-atlas.ts':
    'Sparse change-event `SE(2)` persistent object tracking with Kuhn-Munkres matching and `wait != id` refutation, Active Minimax Spohn Ranked PSR surviving sensor glitches with margin `M >= 2`, dynamic 4-Chart Representational Atlas (`grid_factored`, `symmetry_orbit`, `relational_graph`, ground-derived `algebraic_rewrite`), and label-blind cross-domain structural analogy transfer.',
  'code/guide/tropical-rrtn-and-repair.ts':
    'Exact integer order-preserving `1`-Lipschitz Tropical Max-Plus, Min-Plus, and Coupled Recurrent Relational Transformation Networks (`TropicalRrtn`) with adaptive fixed-point depth, constant graph-size-independent `B_dl`, residue-class admissible A* guidance, hindsight scale transfer, and iterative `ProgramGraphRepairer` with online RRTN learning.',
  'code/evolve/self-improving-engine.ts':
    'Multi-domain recursive self-improvement engine uniting bounded E-Graph congruence closure, Stitch lexical `let_bind` abstraction mining, `.link` Kraft-preserving library merging, disjunctive `CapabilityHypergraph` reverse-curriculum rescue, deterministic empowerment, compositional Open Games, and sealed 1-bit Blum-Hardt Ladder `G0 -> G3` compounding with equal-budget `do`-ablations.',
  'code/vm/self-hosting-vm.ts':
    'Pure-data 19-opcode register + linear-heap deterministic bytecode VM (`i128` overflow trapping, memory-metered syscalls, dynamic `QUEUE_BASE`), 5 genuine CFG-preserving reflective bytecode rewriting passes (dead code, peephole, loop-invariant hoisting, BFS frontier splice, heuristic priority synthesis), and sealed `F_val` Blum-Hardt Ladder certification.',
  'code/science/ontology-and-skill-index.ts':
    'From-scratch untyped raw-stream ontology and symmetry-group induction, closed-loop scientific invariant conjecture/refutation/conditional `k = 1` refinement (`GF(2)` and Smith Normal Form `mod p`) with sound exhaustive `O(1)` unreachability pruner, asymmetric directed Lawvere `TropicalSkillIndex` (`100%` exact recall), global parametric refactoring, and bounded-shadow regime-shift eviction.',
  'code/discover/multiscale-renormalization.ts':
    'Multi-scale renormalization discovery-speed engine implementing exact Levin-MDL bi-cost free energy `F_B`, yield-weighted dovetailed `AdaptiveBiasLadder` (7 structural families), `SpohnContradictionGuard` lazy `k = 1` unpack with cross-module bit recovery, recursive `RenormalizationTower`, exact `F_2` Gaussian elimination vs nonlinear hard-wall controls, and `40 -> 3` anti-swamping refactoring.',
  'code/sense/signal-and-lifting.ts':
    'Modality-agnostic pure-discrete signal front-end: strictly memory-bounded asynchronous `CausalStreamBus`, `discoverCausalChannelDelays` transport-delay identification via exact `BigInt` contradiction and MDL gain scoring, lossless `d`-D separable CDF 5/3 integer lifting (`lifting53ForwardND`/`lifting53InverseND`), strictly monotone-invariant `d`-D `computeCensusTransformND`, sparse temporal change differencing, pure-integer AMDF period estimation, and cross-channel lag/level estimation.',
  'code/sense/discrete-tropical-jepa.ts':
    'Pure-discrete `DiscreteTropicalJepa` unifying latent-space invariance (`DiscreteLatentEncoder` with exact anti-collapse `verifyCodebookAntiCollapse`), directed `1`-Lipschitz Lawvere quasimetric energy separating irreversible forward vs reverse transitions, Spohn-ranked multi-modal cause branching (`predictRankedLatents`) eliminating blurry mean-latent regression, anonymous `CrossModalPredictiveBinder`, and `JepaLazyUnpackBridge` isolating a 1-site causal lever inside 99% texture noise in `O(log |coords|)` dyadic steps.',
  'code/sense/world-map-and-physics.ts':
    'Modality-agnostic multi-scale `GenericWorldMapEngine` (`Σ₀` group-equivariant egomotion consensus and static map, `Σ₁` Spohn-ranked dynamic persistence with occlusion re-identification, `Σ₂` `TropicalSkillIndex` place-portal loop closure snapping drift to `0n`, cross-channel active-sensing probes), `HybridPhysicsDiscoverer` exact smooth + boundary switching discovery, and `ThreeTierAnytimeController` `O(1)` viability barrier validated identically on `Physical3DAudiovisualWorld` and `AsynchronousTelemetryWorld`.',
  'code/runtime/proposer-adapters.ts':
    'Model- and system-agnostic proposer adapters (`createFunctionProposer`, `formatProposerPrompt`, `parseProposerResponseText`, `createTextCompletionProposer`, zero-dependency `createOpenAiCompatibleProposer`, `createAnthropicProposer`, `createGeminiProposer`, and `createFallbackProposerChain`) over built-in `fetch` with strict structured JSON parsing, exact `bigint` token billing, bounded response/BigInt parsing, and fail-closed error handling.',
  'code/runtime/skill-persistence.ts':
    'Storage-agnostic `SkillStorePersistence` interface with pure in-memory (`createMemorySkillStore`) and atomic symlink-safe Node file (`loadSkillStoreFromFile`, `saveSkillStoreToFile`, `createFileBackedSkillStore`) persistence backed by pure-integer FIPS-180-4 SHA-256 verification, `O_NOFOLLOW` + `fsyncSync` staging, and fail-closed tamper rejection.',
  'code/runtime/system-adapters.ts':
    'System-agnostic environment adapters connecting standard AI toolsets and external systems into `VerifiedTaskEnvironment`: declarative `createToolEnvironment`, recursive JSON-Schema-validated `createMcpToolEnvironment`, deep-frozen TOCTOU-immune `createSandboxCommitBridge`, and hardened `createWorkspaceCommandEnvironment` (`shell: false`, segment-wise symlink confinement, fail-closed flag/interpreter guards, and sanitized child environment).',
  'code/runtime/self-improving-intelligence.ts':
    'Flagship unified `SelfImprovingIntelligence` runtime (`createSelfImprovingIntelligence`) combining FIFO-serialized Tier 0 cached branching/parameterized skills (`0` oracle calls), Tier 1 optional bounded exact local search (`solveUniversalProblem`, `0` oracle calls), and Tier 2 untrusted-proposer firewall with holdout safety gating, async alias predicate refinement, and automatic anti-unification, backed by cross-session SHA-256 persistence and exact `bigint` self-improvement telemetry.',
  'code/runtime/rust-engine-bridge.ts':
    'Zero-dependency Node stdio NDJSON bridge (`createRustEngineBridge`, `createRustAcceleratedUniversalAdapter`, `RustEngineBridge.solveUniversalProblemAccelerated`) connecting TypeScript `SelfImprovingIntelligence` directly to the compiled pure-integer Rust `link-bridge` binary for exact budget-enforcing Dijkstra, E-Graph congruence extraction, and parallel specialist MDL scoring with fail-closed validation and bit-identical pure-TS fallback.',
  'code/runtime/real-code-sandbox.ts':
    'Out-of-process macOS Seatbelt (`sandbox-exec`, read-only no-network no-fork) + isolated `node:vm` null-prototype code-patch verification sandbox (`executeCandidateInOsSandbox`, `createIsolatedCodeSandboxEnvironment`, `probeOsSandboxFileWriteDenied`) paired with zero-prior-hypothesis `OnlineSafeBasinDiscoverer` for live reversible-basin exploration and shift contraction.',
  'code/runtime/grounded-perception-runtime.ts':
    'Modality-agnostic lossless raw-pixel (2D CDF 5/3 integer lifting + monotone-invariant Census) and multi-channel asynchronous telemetry (`CausalStreamBus` + `discoverCausalChannelDelays`) perception runtime (`createRawPixelNavigationEnvironment`, `createRawTelemetryControlEnvironment`) feeding observation-conditioned `branch_skill` workflows directly into `SelfImprovingIntelligence`.',
  'code/runtime/self-improvement-benchmark.ts':
    'Reproducible 3-domain (`code_debugging`, `arc_grid_reasoning`, `symbolic_workflow`) x 3-arm (`raw_proposer`, `static_retrieval`, `link_self_improving`) sealed-holdout benchmark (`runSelfImprovementBenchmark`) measuring holdout pass rate, oracle/token collapse, exact description bits, and safety blocks under symmetric integer budgets using an offline calibrated deterministic proposer (with optional live provider adapters via `LINK_LLM_PROVIDER`).',
})

const SUITE_DESCRIPTIONS: Readonly<Record<string, string>> = Object.freeze({
  'test/verify/discrete-minimal-kernel.ts':
    'Verifies `code/base/minimal-kernel.ts` over pure `BigInt`: `DiscreteCost` + `costMonus` adjunction, viability-collapsed `LexParetoCost` and Pareto antichain Minkowski quantale, `CyclicCoordQuasimetric` + `[N][K]` landmarks, guarded Spohn `RankedBelief` bit-flip recovery, Two-Curtain `ContingentPolicyTree`, coinductive Moore 4-state 2-cycle collapse, zero-catalog XOR `P_DSL` synthesis, 15-state Stratified `Equate`, Kraft checks, signed two-part MDL boundary wiring, and `T = 250` data-independent 1-bit Blum-Hardt Ladder resistance.',
  'test/verify/intelligence-foundation.ts':
    'Verifies `code/base/intelligence-foundation.ts` across all 9 foundation theorems (substrate-independence isomorphism, anti-lookup-table `B_dl` obstruction, exponential blind BFS vs quotient-compressed linear search, coupled-clock coherence ascent vs goal solving, dynamic problem-space reconstruction after regime shift, sound space-compression lifting + budget monotonicity, interactive feedback policies, directed loops/cycles/undirected embedding, and state-delta generalization) with fail-closed negative-control mutants.',
  'test/verify/adaptive-intelligence.ts':
    'Verifies `code/base/adaptive-intelligence.ts` and `code/base/concept-universe.ts` across all 6 realizability theorems (fuel-metered `SolverProgram` VM, joint learning-plus-solving budget, online `alias_split` vs `shift_reset` finite mistake bound, hierarchical subgoal exponential horizon escape, fixed-`B_dl` LRU skill eviction and dwell hysteresis, anytime monotone incumbent and viability-guarded safe exploration) plus an end-to-end live `ConceptUniverse` `AdaptiveGeneralAgent` multi-challenge benchmark, targeted systems negative controls, and input-validation guards.',
  'test/verify/autonomous-subgoal.ts':
    'Verifies `code/base/autonomous-subgoal.ts` across Theorems 16–17: autonomous milestone chain discovery on `"Forge & Beacon"` with zero hand-supplied subgoals, executing predicate-driven hierarchical tree BFS (`k * (2^d - 1) < 2^(k * d) - 1`), multi-parent diamond DAG Hasse reduction, Tarjan SCC bridged-cycle isolation, contradictory-slot fail-closure, and bit-identical determinism.',
  'test/verify/pure-observation-splitting.ts':
    'Verifies `code/base/pure-observation-splitting.ts` across Theorems 18–19: depth-1 and depth-2 active probe synthesis and full `"Forge & Beacon"` solving under a poisoned `encodeState` trap (0 hidden state oracle calls), metered counterfactual query counting, probe-action shift flush, probe-capacity saturation separation, injective JSON delimiter-collision immunity, and bisimilar-twin inseparability.',
  'test/verify/parametric-concept-worlds.ts':
    'Verifies `code/base/parametric-concept-worlds.ts` across Theorem 20: parametric crafting chains (`depth=2..5`), latent lock chambers (`probeDepth=1..3`), live shifting protocol relay, exhaustive 10-state / 50-transition isomorphism verification and 0-exploration transfer to unseen `"Orbital Relay"`, broken-isomorphism and cyclic-lock negative controls, and fail-closed bijection/slot guards.',
  'test/verify/noisy-sensor-recovery.ts':
    'Verifies `code/base/noisy-sensor-recovery.ts` across Theorem 21: exact Hamming metric laws, exhaustive `rep3` and `rep5` (`e = 2`, all 48 patterns including all 30 two-fault patterns) decoder and generic `DetProblem` BFS parity, `e + 1` misdecoding and under-separated codebook negative controls, `SpohnGlitchShield` transient absorption vs. persistent shift, live `CraftBeacon` integration (`339/339` vs. `59` unshielded resets), and bit-identical determinism.',
  'test/verify/reset-free-homing.ts':
    'Verifies `code/base/reset-free-homing.ts` across Theorem 22: strictly non-rewindable `LiveResetFreeRunner`, belief-space `DetProblem` homing synthesis and viable post-homing control on the irreversible consumable vial world and a depth-2 irreversible latch world, open-loop failure separation, destructive-probe impossibility boundary, input validation guards, and bit-identical determinism.',
  'test/verify/raw-stream-discovery.ts':
    'Verifies `code/base/raw-stream-discovery.ts` across Theorem 23: meta-level `DetProblem` channel-mask discovery recovering `[3, 5, 10]` out of 12 raw integer channels (`512x` state collapse), balanced 50/50 3-channel XOR parity discovery, end-to-end anonymous projected-slot handoff into `discoverSlotUnlockSubgoals`, out-of-range mask and single-channel drop negative controls, and bit-identical determinism.',
  'test/verify/autonomous-isomorphism.ts':
    'Verifies `code/base/autonomous-isomorphism.ts` across Theorem 24: zero-hint `DetProblem` and backtracking isomorphism discovery on renamed 4-stage crafting chains to `"Orbital Relay"` (`10` states, `50` transitions, `0` target exploration steps after transfer), broken-world and cyclic-lock fail-closed rejection, permutation/invariant edge cases, and bit-identical determinism.',
  'test/verify/universal-solver.ts':
    'Verifies `code/base/universal-solver.ts` across Theorem 25: ONE single `solveUniversalProblem` conquering all five scales (object, noisy sensor, reset-free belief homing, raw-stream feature discovery, zero-hint analogy) plus meta-level recursive self-specialization, fail-closed `minDroppedMemoryCost` optimality truncation witnesses, `actionsFor` cheat-action rejection, bounded LRU specialist cache eviction, live dispatch guards, and bit-identical determinism.',
  'test/verify/recursive-self-specialization.ts':
    'Verifies `code/base/recursive-self-specialization.ts` across Theorem 26: Kraft-McMillan prefix-free Elias-gamma call-site and two-part library-plus-call-site MDL bit accounting, oracle-free and certified procedural curriculum ladder scaling (`k = 1..16`, `0` object-level search expansions after Stage 1 promotion), autonomous two-skill sequential composition (`seq(repeat(a, call(0)), repeat(b, call(1)))`), non-trivial `d = 2, k = 2` vs `k = 3` MDL break-even controls, out-of-bounds call, empty-skill repeat spin guard, genuine LRU recency touch, live shift eviction, and bit-identical dual-pass replay.',
  'test/verify/branching-parameterized-skills.ts':
    'Verifies `code/base/branching-parameterized-skills.ts` across Theorem 27: exact Kraft-McMillan prefix-free bit-accounting parity (`57 < 60` at `m = 3, b = 2`), strict `if_obs` branching vs exhaustive straight-line separation, `while_fuel` early exit and non-progressing loop guard, exponential `seq(call, call)` DAG `maxControlSteps` cap, pre-admissibility `isActionSafe` interception, collision-free and non-plain-object-rejecting `canonicalValueKey`, structural anti-unification across `m = 3, 4, 8, 16`, depth-2000 iterative AST traversal, negative controls, and bit-identical dual-pass replay.',
  'test/verify/untrusted-proposer-firewall.ts':
    'Verifies `code/base/untrusted-proposer-firewall.ts` across Theorem 28: pure-integer FIPS-180-4 SHA-256 NIST and boundary UTF-8 vectors, adversarial 10-round hallucination and destructive-action immunity, noisy `m = 6` oracle collapse (`[1, 1, 0, 0, 0, 0]`) with honest measured vs closed-form budgets, automatic anti-unification and holdout safety gating, alias-contradiction predicate splitting, tamper-evident cross-session reload and snapshot immutability, cascade-safe `call(skillIndex)` eviction remapping, live world-shift eviction, async proposer wrapper, and bit-identical dual-pass replay.',
  'test/verify/parametric-codec-synthesis.ts':
    'Verifies `code/base/parametric-codec-synthesis.ts` across Theorem 29: exhaustive fixed-width and Elias-gamma bit-pattern parity with Lean, concatenated self-delimiting multi-object stream round-trips, 2-level nested call-site argument passing under poisoned ambient frames, zero-hint anti-unification synthesis and zero-shot generalization (`m = 3, 4, 8, 16`) with actual encoded bitstream MDL compression, co-varying slot reuse, `isActionSafe` pre-step interception, DoS/forged-header/cyclic-AST negative controls, and bit-identical dual-pass replay.',
  'test/verify/approximate-morphism-transfer.ts':
    'Verifies `code/base/approximate-morphism-transfer.ts` across Theorem 30: drifted-detour transfer across depths `3..8` and mid-chain detours where exact isomorphism fails (`not_isomorphic`), symmetric cost-drift slack and zero-slack rejection, exact zero-defect isomorphism parity, autonomous prefix/suffix partial alignment (`alignedSuffixSteps > 0`), unbridgeable-cut/radius/cost/defect/non-viable/cheat-action negative controls, and bit-identical dual-pass replay.',
  'test/verify/autonomous-skill-indexing.ts':
    'Verifies `code/base/autonomous-skill-indexing.ts` across Theorem 31: zero-`familyId` structural signature extraction (gated on viable start states), balanced AVL `O(log K)` lookup parity and 180-op interleaved insert/update/remove invariant stress test, honest indexed vs raw vs linear-scan cost separation (`K = 63, 255`), zero-hint 2-slot and 3-slot template binding with admissibility/budget/non-progressing-loop enforcement, 2-stage and 4-stage minimal sub-skill blame localization, malformed/deep AST guards, and bit-identical dual-pass replay.',
  'test/verify/exact-rational-stochastic.ts':
    'Verifies `code/base/exact-rational-stochastic.ts` across Theorem 32: exhaustive exact rational `Q_>=0` majority trichotomy grid (`D = 2..12`, `k = 1, 3, 5, 7, 101`) with `7/250`, `1/2`, and `81/125` witnesses, `FiniteDiscreteDistribution` expectation monotonicity and malformed-distribution rejection, costly verifier break-even iff and fail-closed `ScreenThenVerifyEvaluator`, `O(N)` zero-recall-loss `ProxyVerifierRefiner` with confirmed-TP and domain guards, certified reversible-basin online exploration vs diverging-in-basin/unsafe-edge/cliff-trap/open-loop negative controls, and bit-identical dual-pass replay.',
  'test/verify/unified-closed-loop.ts':
    'Verifies `code/base/unified-closed-loop.ts` across Theorem 33: live 5-layer closed-loop pipeline (`L1` glitch decoding + rational amplification -> `L2` raw-stream distractor collapse -> `L3` reversible-basin probing -> `L4` anti-unification + codec + AVL index + drifted-detour repair -> `L5` hazard decoy interception + post-shift blame recovery) across both lock regimes, `k = 1..10` constructive coupled curriculum escalation (horizon up to `1,536`, cumulative `O(k log k)` bits vs exponential flat bits), anti-amplification and monotonic-stage negative controls, and bit-identical dual-pass replay.',
  'test/verify/operational-sufficiency.ts':
    'Verifies `code/base/operational-sufficiency.ts` across Theorem 34: exact non-circular `<->` operational intelligence criterion with budget-forwarding symmetry, exact `4 x 4` diagonal drop-one counterfeit minimality matrix (`unseenOnly`, `lookupTable`, `blindBfs`, `frozenStatic`) plus coherence-clock/Goodhart collapse and real polarity-flip tree shift, constructive novelty beyond arbitrary finite chaining `L0*` (algebraic parity invariant + exhaustive bounded check), all 8 executable orthogonal `(cap, val, ext)` triad cells with consulted-oracle and `L0*`-reachability negative controls, and bit-identical dual-pass replay.',
  'test/verify/higher-order-anti-unification.ts':
    'Verifies `code/base/higher-order-anti-unification.ts` across Theorem 35: bit-for-bit Lean-vs-TS prefix-free `HoSkillExpr` codec parity and self-delimiting multi-object stream decode, deep AST stack safety, structural anti-unification across `ifObs`/`whileFuel` (`m = 3..16` compression vs `m = 1` boundary), valley-crossing `Equate` vs greedy monotone trap (`peakBound < 10` blocked vs `>= 10` shortcut), compute-split break-even iff, forged-header DoS and `non_progressing_loop` negative controls, and bit-identical dual-pass replay.',
  'test/verify/directed-gromov-hausdorff.ts':
    'Verifies `code/base/directed-gromov-hausdorff.ts` across Theorem 36: exact Lawvere correspondence distortion algebra and composition triangle inequality, cell-by-cell Floyd-Warshall vs Lean closed-form formula parity (`depth = 2..9`), graceful deflated-heuristic A* positive transfer gain, `eps = 2` admissible-but-inconsistent closed-set re-opening optimality (`13` vs `14`), sharp unit-distortion cliff (`0/8` naive vs `8/8` repaired), multi-valued correspondence transport, infinite-distortion unreachability rejection, `RangeError` guards, and bit-identical dual-pass replay.',
  'test/verify/curriculum-and-dynamic-paging.ts':
    'Verifies `code/base/curriculum-and-dynamic-paging.ts` across Theorem 37: coupled DAG topological unlock separation (`m` vs `2^(m+1) - 3`), exact `SetCover` reduction (`u = 4, 6`, optimal vs greedy), unguided `O(k^2)` bootstrapping up to horizon `1,536` with sharp sub-threshold plateau vs exact-threshold unlock, Sleator-Tarjan `K`-competitive LRU upper and adversarial `K+1` lower bounds across capacities `1..6` and resurfacing distribution shifts, strict hit-time/duplicate trace validator negative controls, and bit-identical dual-pass replay.',
  'test/verify/noisy-joint-representation.ts':
    'Verifies `code/base/noisy-joint-representation.ts` across Theorem 38: `GF(2)` relational parity concept discovery (`m = 3..12`, up to `2048x` collapse including Rank-2 conjunctive `m = 12` `1024x` span verification) vs axis-aligned impossibility, concrete `1`-Lipschitz Lawvere potential induction, adversarial `<= e` bit-flip survival (`0` false splits, `|Z| <= M`, `0` Dijkstra minimax optimality gap) with missing-shortcut positive-gap control, exact post-shift Spohn shield parity (including `e = 0`), `e + 1` breakdown converse, and bit-identical dual-pass replay.',
  'test/verify/bounded-adversary-and-holdout.ts':
    'Verifies `code/base/bounded-adversary-and-holdout.ts` across Theorem 39: binary de Bruijn cycles (`orders 1..6`) achieving exact `0` per-period payoff (`50%` Nash win rate) and tight `-windowSize` warmup bounds against all `w = 1, 2, 3` opponents, capacity-asymmetry exploit converse (`0/64`), non-degenerate autonomous and reactive FSM pigeonhole collisions, observation-only co-adaptive linear win surplus, non-degenerate multi-transcript Blum-Hardt Ladder generator-inversion resistance fibers (`k = 6, 8, 10`), small-seed inversion overfitting converse (`992/992` vs `0/992`), and bit-identical dual-pass replay.',
  'test/verify/base-math-theorems.ts':
    'Tests canonical production exports from `code/base/minimal-kernel.ts` over exact `BigInt` and `ExactRatio`: Lawvere-Yoneda `costMonus`, `L_1` zero-curl, `C_n` `k * floor(D) >= n` vs `k = 1` modular escape, discrete Gronwall + rational cross-multiplication, 2-competitive Ski-Rental, and adaptive holdout bounds.',
  'test/verify/problem-space-three-distances.ts':
    'Verifies weighted shortest paths, strict `d_S < d_T < d_C` separation, admissible heuristics, cycle-safe bi-cost-honest macro-edge crystallization, and negative-control mutants.',
  'test/verify/reversible-ternary-associative.ts':
    'Verifies clean-ancilla `U_f^3 = I` bijections over non-injective maps, exact integer Lyapunov associative recall, fixed-law tripartite learning, coarse-observation local branching, and negative-control mutants.',
  'test/verify/cegar-autonomous-solver.ts':
    'Verifies zero-catalog ascending-`DL` `P_DSL` CEGAR splitting (including latent temporal latches and bitwise XOR locks), coinductive weighted bisimulation merging, macro composition, equivariant transfer, and fail-closed ablation mutants.',
  'test/verify/quasimetric-and-portfolio.ts':
    'Verifies `ExactDiscreteQuasimetric`, `L_1` zero-curl vs `k = 1` `CyclicCoordQuasimetric`, Bellman-relaxed `TropicalPotentialQuasimetric`, exact `BigInt` Gauss-Jordan `DiscreteSuccessorMatrix`, and all 7 step-metered solvers including phase-resumed `LevinProgramAst` search.',
  'test/verify/world-model-and-memory.ts':
    'Verifies `DiscreteFactoredWorldModel` (anti-collapse gate, white-box vs black-box closure, `RankedBelief` anomaly revision), exact-integer MDL CSSR causal reconstruction, `CoinductiveBisimulationReducer`, balanced `TernaryVsa`, `DiscreteAssociativeMemory`, and `NineSystemMemory`.',
  'test/verify/abstraction-and-recursion.ts':
    'Verifies exact-integer `Expr` bounded interpreter, bounded DAG-aware `EGraph` congruence closure (`extractBestDag`), Plotkin AST anti-unification, Kraft-checked Ski-Rental library compression, write/readout-isolated `ProtectedKernel` promotion/rollback with 1-bit Blum-Hardt Ladder, and `UnifiedDiscreteSolver`.',
  'test/verify/protected-kernel.ts':
    'Verifies sealed-ladder `ProtectedKernel` (default `mode: ladder`, disabled score-leaking methods, score-stripped snapshots, zero `marginOverride`, strict `ratioGt`, enforced `B_dl` `maxDescriptionBits`, negative-meter tamper rejection, and exact `claimedOperations === ops`), pre-snapshot `ArtifactStore.put` content hashing on `Map`/`Set`/`TypedArray` payloads, and stop-token `⊥` plus full active primitive alphabet Kraft verification (`verifyLibraryKraft`, `rebalanceCodeLengthsHuffman`, `compressOperatorLibrary`).',
  'test/verify/capability-ecology.ts':
    'Verifies exact `BigInt`/`ExactRatio` break-even economics with corpus bloat tax, 2-competitive deterministic Online Ski-Rental, Bitmask Pareto stepping-stone escape, executable `Expr`-backed `G(theta)` co-evolution, surgical integer `do`-ablation causal identification, and fixed-resource saturation.',
  'test/verify/link-agent-simulation.ts':
    'Verifies domain-agnostic `LinkAgent` against equal-budget `GreedySurfaceBaseline` and `SymmetricL1Baseline` across withheld unseen domains under strict fuel metering, zero-catalog `P_DSL` XOR synthesis, and 15-state probe-collision Stratified `Equate`.',
  'test/verify/multimodal-and-emotion.ts':
    'Verifies `64 x 64` noisy occluded multi-object tracking, non-Abelian `SE(2)` sensorimotor discovery, Two-Curtain active sensing, Two Kernel Control Laws (cliff-edge bridge, consumable key, burning room, immediate `k = 1` `P_DSL` split), stake-weighted trust, strict bilateral Individual Rationality (`evaluateCooperation`), Matching Pennies adversarial determinism, `DiscreteTwoPlayerGame` saddle separation, `BoundedRankedToM` Level-`0..2` cyclic-duel inference, and static-world `DiscretePragmaticSignaler` Lewis-RSA implicatures.',
  'test/verify/dpo-and-partial-order.ts':
    'Verifies adhesive DPO gluing guard, read-tracked parallel independence and Local Church-Rosser commutation, Godefroid sleep-set `(W, D)` reduction with protected nodes and fresh-ID incarnation safety, structured cospan pushouts and Edmonds-Karp separator discovery, provenance quantale residuation, and 4 negative-control mutants.',
  'test/verify/ranked-psr-and-atlas.ts':
    'Verifies sparse `SE(2)` persistent tracking with Hungarian matching, glitch-surviving Active Minimax Ranked PSR (`M >= 2`, exact Hamming Spohn rank, online continuous BFS fallback), all 4 dynamic Atlas charts with ground-derived algebraic conservation, label-blind multigraph analogy, and 4 negative-control mutants.',
  'test/verify/tropical-rrtn-and-repair.ts':
    'Verifies exact symmetric `L_inf` and directed Lawvere `1`-Lipschitzness across `MaxPlus`/`MinPlus`/`Coupled` Tropical RRTNs, residue-class `den > 1` admissibility and online edge-consistency guard, recurrent Portal-RRTN U-trap maze escape, zero-shot `24 x 24` scale transfer, `ProgramGraphRepairer` online RRTN learning, and 4 negative-control mutants.',
  'test/verify/self-improving-engine.ts':
    'Verifies E-Graph `rebuild()` leaf preservation and universal-only laws, Stitch lexical `let_bind` mining, `.link` Kraft-preserving library merges, disjunctive `CapabilityHypergraph` reverse-curriculum rescue, sealed 1-bit Blum-Hardt Ladder `G0 -> G3` compounding with `0` `F_eval` training leaks, equal-budget `do`-ablations, and 4 negative-control mutants.',
  'test/verify/self-hosting-vm.ts':
    'Verifies 19-opcode VM `i128` squaring-bomb overflow trap, memory-metered `SYS_EMIT_ACTION`, dynamic `QUEUE_BASE` on `33 x 33` grids, all 5 semantics-preserving reflective CFG passes (including genuine BFS splice and dummy rejection), sealed `F_val` non-regression, held-out `F_eval` lift, and 4 negative-control mutants.',
  'test/verify/ontology-and-skill-index.ts':
    'Verifies raw-stream ontology induction and symmetry witnesses, closed-loop scientific invariant discovery (`GF(2)` and Smith Normal Form `mod p`) with exhaustive-only `O(1)` unreachability pruning, `1,024`-skill directed Lawvere `TropicalSkillIndex` `100%` exact recall, global MDL refactoring, bounded-shadow `L_cold` regime eviction, and 4 negative-control mutants.',
  'test/verify/multiscale-renormalization.ts':
    'Verifies exact Levin-MDL `F_B` corpus-product free energy, `0/12` frog-boiling decoy rejection, `40 -> 3` anti-swamping refactoring, `SpohnContradictionGuard` transient glitch absorption and lazy `k = 1` cross-module unpack, recursive `RenormalizationTower`, metered 7-family `AdaptiveBiasLadder`, `F_2` Gaussian elimination vs nonlinear hard-wall and 3-regular expander refusal, and 4 negative-control mutants.',
  'test/verify/signal-and-lifting.ts':
    'Verifies memory-bounded asynchronous `CausalStreamBus` window slicing and eviction, exact `discoverCausalChannelDelays` transport-delay identification across multi-rate channels, bit-exact 1D/2D/`d`-D CDF 5/3 integer lifting invertibility and linear-ramp vanishing detail, strictly monotone gain/cubic invariance of `computeCensusTransformND`, sparse temporal change round-trip, AMDF fundamental period recovery, cross-channel lag/level estimation, and negative-control mutants.',
  'test/verify/discrete-tropical-jepa.ts':
    'Verifies `DiscreteLatentEncoder` exact anti-collapse dispersion certificates (rejecting constant collapse and memorization), directed Lawvere `DiscreteTropicalJepa` irreversible arrow-of-time separation vs symmetric `L_1` zero-curl blindness, Spohn-ranked multi-modal branching vs naive mean-latent blur, anonymous `CrossModalPredictiveBinder`, `JepaLazyUnpackBridge` `k = 1` isolation of a 1-site causal lever inside 99% texture noise, and negative-control mutants.',
  'test/verify/world-map-and-physics.ts':
    'Verifies modality-agnostic `GenericWorldMapEngine` (`Σ₀` static/dynamic consensus separation, `Σ₁` occlusion re-identification, cross-channel active-sensing probe, `Σ₂` `TropicalSkillIndex` 3-place loop closure snapping drift to `0n`), `HybridPhysicsDiscoverer` exact zero-error held-out replay, `ThreeTierAnytimeController` `O(1)` Tier-1 safety overrides across both `Physical3DAudiovisualWorld` and `AsynchronousTelemetryWorld`, and negative-control mutants.',
  'test/verify/self-improving-runtime.ts':
    'Verifies the usable model- and system-agnostic recursive self-improving runtime (`code/runtime/`): all proposer adapters (`Function`, `TextCompletion`, `OpenAI`-compatible, `Anthropic`, `Gemini`, `FallbackChain`), atomic SHA-256 disk and memory persistence with tamper refusal, `ToolEnvironment`, `McpToolEnvironment`, deep-frozen `SandboxCommitBridge`, hardened `WorkspaceCommandEnvironment` (confinement, shells/interpreters, flags), and `SelfImprovingIntelligence` (concurrency FIFO lock, Tier 0->1->2 unified budget, cross-session 0-oracle-call reload, alias refinement, shift eviction, and dual-pass bit-identical replay).',
  'test/verify/real-world-runtime-closure.ts':
    'Verifies real-world runtime closures (`code/runtime/rust-engine-bridge.ts`, `real-code-sandbox.ts`, `grounded-perception-runtime.ts`, `code/rust/src/bin/link-bridge.rs`): live Rust NDJSON bridge parity (`5/5` Dijkstra, tight-budget exhaustion, E-Graph `11 -> 2`, `u64` MDL bounds), macOS Seatbelt + `node:vm` sandbox blocking live kernel writes and 3/3 realm-escape/poisoning exploits, zero-prior-hypothesis `OnlineSafeBasinDiscoverer` with live shift contraction, and observation-conditioned `branch_skill` raw-pixel & 3-channel telemetry transfer (`0` oracle calls under affine/cubic shifts, rejecting non-monotonic inversion).',
  'test/verify/self-improvement-benchmark.ts':
    'Verifies the 3-domain (`code_debugging`, `arc_grid_reasoning`, `symbolic_workflow`) x 3-arm (`raw_proposer`, `static_retrieval`, `link_self_improving`) sealed-holdout benchmark (`code/runtime/self-improvement-benchmark.ts`) under symmetric integer budgets with the offline calibrated deterministic proposer, confirming `24/24` holdout pass rate, `87%` oracle/token reduction (`24 -> 3` calls), `0` unsafe executions, anti-contamination invariance, live-LLM prompt forwarding, and bit-identical dual-pass replay.',
})

function sanitizeProse(text: string): string {
  return text
    .replace(/\s*—\s*/g, ', ')
    .replace(/;/g, ',')
    .replace(/\s+/g, ' ')
    .trim()
}

function parseLeanToolchain(pkgRoot: string): string {
  const raw = readFileSync(join(pkgRoot, 'code', 'proof', 'lean-toolchain'), 'utf8').trim()
  const idx = raw.lastIndexOf(':v')
  if (idx !== -1) {
    return raw.slice(idx + 2)
  }
  return raw
}

function parseStatementsManifest(pkgRoot: string): {
  readonly referencedTheorems: ReadonlySet<string>
  readonly pinnedCheckCount: number
} {
  const path = join(pkgRoot, 'code', 'proof', 'Statements.lean')
  const text = readFileSync(path, 'utf8')
  const referenced = new Set<string>()
  const refRegex = /checkHeadline\s*\(\s*@([A-Za-z0-9_.']+)\s*\)/g
  let m: RegExpExecArray | null
  while ((m = refRegex.exec(text)) !== null) {
    if (m[1]) {
      referenced.add(m[1])
    }
  }
  const pinnedBlockMatch = /private def pinnedTypeChecks[\s\S]*?:=\s*\[([\s\S]*?)\n\]/m.exec(text)
  let pinnedCheckCount = 0
  if (pinnedBlockMatch?.[1]) {
    const matches = pinnedBlockMatch[1].match(/checkHeadline\s*\(/g)
    pinnedCheckCount = matches ? matches.length : 0
  }
  return { referencedTheorems: referenced, pinnedCheckCount }
}

function parseAxiomsManifest(pkgRoot: string): {
  readonly present: boolean
  readonly auditedTheorems: ReadonlySet<string>
} {
  const path = join(pkgRoot, 'code', 'proof', 'Axioms.lean')
  if (!existsSync(path)) {
    return { present: false, auditedTheorems: new Set<string>() }
  }
  const text = readFileSync(path, 'utf8')
  const audited = new Set<string>()
  const regex = /#print\s+axioms\s+([A-Za-z0-9_.']+)/g
  let m: RegExpExecArray | null
  while ((m = regex.exec(text)) !== null) {
    if (m[1]) {
      audited.add(m[1])
    }
  }
  return { present: true, auditedTheorems: audited }
}

function auditLeanModules(
  pkgRoot: string,
  table: ModelTable,
  statementsTheorems: ReadonlySet<string>,
  axiomsTheorems: ReadonlySet<string>,
  strictModelTable: boolean,
): {
  readonly modules: readonly LeanModuleAudit[]
  readonly errors: readonly string[]
  readonly warnings: readonly string[]
} {
  const errors: string[] = []
  const warnings: string[] = []
  const byModule = new Map<
    string,
    {
      modelIds: string[]
      modelNames: string[]
      theorems: string[]
    }
  >()

  for (const model of table.models) {
    const existing = byModule.get(model.lean_module) ?? {
      modelIds: [],
      modelNames: [],
      theorems: [],
    }
    existing.modelIds.push(model.id)
    existing.modelNames.push(model.name)
    for (const thm of model.lean_theorems) {
      if (!existing.theorems.includes(thm)) {
        existing.theorems.push(thm)
      }
    }
    byModule.set(model.lean_module, existing)
  }

  const linkDir = join(pkgRoot, 'code', 'proof', 'Link')
  const diskLeanFiles = readdirSync(linkDir)
    .filter(f => f.endsWith('.lean'))
    .sort()

  for (const file of diskLeanFiles) {
    const modName = `Link.${file.slice(0, -'.lean'.length)}`
    if (!byModule.has(modName)) {
      byModule.set(modName, { modelIds: [], modelNames: [], theorems: [] })
    }
  }

  const audits: LeanModuleAudit[] = []
  const orderedModuleNames = [...byModule.keys()].sort()

  for (const moduleName of orderedModuleNames) {
    const meta = byModule.get(moduleName)!
    const relPath = `code/proof/${moduleName.replace(/\./g, '/')}.lean`
    const absPath = join(pkgRoot, relPath)
    if (!existsSync(absPath)) {
      errors.push(`Missing Lean module file on disk: ${relPath}`)
      continue
    }
    const text = readFileSync(absPath, 'utf8')
    const sorryMatches = text.match(/\bsorry\b/g)
    const nativeDecideMatches = text.match(/\bnative_decide\b/g)
    const customAxiomMatches = text.match(/^\s*axiom\s+/gm)
    const declaredMatches = text.match(/^\s*(?:private\s+)?theorem\s+[A-Za-z0-9_.']+/gm)

    const publicDeclared: string[] = []
    const pubRegex = /^theorem\s+([A-Za-z0-9_.']+)/gm
    let pm: RegExpExecArray | null
    while ((pm = pubRegex.exec(text)) !== null) {
      if (pm[1]) {
        publicDeclared.push(pm[1])
      }
    }
    const publicSet = new Set(publicDeclared)

    const sorryCount = sorryMatches ? sorryMatches.length : 0
    const nativeDecideCount = nativeDecideMatches ? nativeDecideMatches.length : 0
    const customAxiomCount = customAxiomMatches ? customAxiomMatches.length : 0
    const declaredTheoremCount = declaredMatches ? declaredMatches.length : 0

    if (sorryCount > 0) {
      errors.push(`Forbidden sorry (${sorryCount}) in ${relPath}`)
    }
    if (nativeDecideCount > 0) {
      errors.push(`Forbidden native_decide (${nativeDecideCount}) in ${relPath}`)
    }
    if (customAxiomCount > 0) {
      errors.push(`Forbidden custom axiom (${customAxiomCount}) in ${relPath}`)
    }

    const verifiedHeadlines: string[] = []
    const seenShort = new Set<string>()
    for (const fullThm of meta.theorems) {
      const shortName = fullThm.includes('.') ? (fullThm.split('.').pop() ?? fullThm) : fullThm
      if (publicSet.has(shortName)) {
        verifiedHeadlines.push(fullThm)
        seenShort.add(shortName)
      } else {
        const msg = `Model-table theorem ${fullThm} not declared in ${relPath} (sync task/model-table.json)`
        if (strictModelTable) {
          errors.push(msg)
        } else {
          warnings.push(msg)
        }
      }
    }

    // Include any live top-level public theorems on disk (excluding dotted algebra helpers and *_iff lemmas)
    // so renamed or newly proved Lean theorems are attributed accurately without stale drift.
    for (const shortName of publicDeclared) {
      if (seenShort.has(shortName)) {
        continue
      }
      if (shortName.includes('.') || shortName.endsWith('_iff')) {
        continue
      }
      verifiedHeadlines.push(`Link.${shortName}`)
      seenShort.add(shortName)
    }

    let inStatementsCount = 0
    let inAxiomsCount = 0
    for (const fullThm of verifiedHeadlines) {
      if (statementsTheorems.has(fullThm)) {
        inStatementsCount += 1
      }
      if (axiomsTheorems.has(fullThm)) {
        inAxiomsCount += 1
      }
    }

    audits.push({
      moduleName,
      relPath,
      modelIds: meta.modelIds,
      modelNames: meta.modelNames,
      headlineTheorems: verifiedHeadlines,
      declaredTheoremCount,
      inStatementsCount,
      inAxiomsCount,
      sorryCount,
      nativeDecideCount,
      customAxiomCount,
    })
  }

  return { modules: audits, errors, warnings }
}

function parseRegisteredSuites(pkgRoot: string): {
  readonly suites: readonly SuiteSpec[]
  readonly diskSuites: readonly string[]
  readonly errors: readonly string[]
} {
  const errors: string[] = []
  const checkVerifyPath = join(pkgRoot, 'task', 'check-verify.ts')
  const checkVerifyText = readFileSync(checkVerifyPath, 'utf8')

  const suites: SuiteSpec[] = []
  const entryRegex = /\{\s*group:\s*'([^']+)'\s*,\s*relPath:\s*'([^']+)'\s*\}/g
  let m: RegExpExecArray | null
  while ((m = entryRegex.exec(checkVerifyText)) !== null) {
    if (m[1] && m[2]) {
      suites.push({ group: m[1], relPath: m[2] })
    }
  }

  const verifyDir = join(pkgRoot, 'test', 'verify')
  const diskSuites = readdirSync(verifyDir)
    .filter(f => f.endsWith('.ts'))
    .map(f => `test/verify/${f}`)
    .sort()

  const registeredSet = new Set(suites.map(s => s.relPath))
  for (const ds of diskSuites) {
    if (!registeredSet.has(ds)) {
      errors.push(`Unregistered verification suite on disk: ${ds}`)
    }
  }
  for (const s of suites) {
    if (!existsSync(join(pkgRoot, s.relPath))) {
      errors.push(`Registered verification suite missing on disk: ${s.relPath}`)
    }
  }

  return { suites, diskSuites, errors }
}

function extractFirstDocSummary(absPath: string): string {
  const text = readFileSync(absPath, 'utf8')
  const docMatch = /^\/\*\*([\s\S]*?)\*\//.exec(text.trimStart())
  if (!docMatch?.[1]) {
    return 'Deterministic pure-discrete verification suite.'
  }
  const lines = docMatch[1]
    .split('\n')
    .map(l => l.replace(/^\s*\*\s?/, '').trim())
    .filter(l => l.length > 0)
  const first = lines.slice(0, 2).join(' ')
  return sanitizeProse(first)
}

function parseExportedTsModules(pkgRoot: string): {
  readonly modules: readonly TsModuleSummary[]
  readonly errors: readonly string[]
} {
  const errors: string[] = []
  const indexText = readFileSync(join(pkgRoot, 'code', 'index.ts'), 'utf8')
  const modules: TsModuleSummary[] = []
  const seen = new Set<string>()

  const exportRegex =
    /export\s+(?:(?:\*\s+as\s+([A-Za-z0-9_]+))|\*|\{[\s\S]*?\})\s+from\s+['"]\.\/([^'"]+)['"]/g
  let m: RegExpExecArray | null
  while ((m = exportRegex.exec(indexText)) !== null) {
    const alias = m[1] ?? null
    const relNoExt = m[2]
    if (!relNoExt) {
      continue
    }
    const relPath = `code/${relNoExt}.ts`
    if (seen.has(relPath)) {
      continue
    }
    seen.add(relPath)
    const absPath = join(pkgRoot, relPath)
    if (!existsSync(absPath)) {
      errors.push(`Exported TypeScript module missing on disk: ${relPath}`)
      continue
    }
    const summary = TS_MODULE_DESCRIPTIONS[relPath] ?? extractFirstDocSummary(absPath)
    modules.push({
      relPath,
      exportKind: alias === null ? 'canonical-root' : 'namespaced',
      exportAlias: alias,
      summary,
    })
  }

  return { modules, errors }
}

function inspectRustModules(pkgRoot: string): {
  readonly modules: readonly RustModuleSummary[]
  readonly errors: readonly string[]
} {
  const errors: string[] = []
  const rustFiles = [
    'code/rust/src/lib.rs',
    'code/rust/src/shaders.rs',
    'code/rust/src/engine.rs',
    'code/rust/src/vm.rs',
    'code/rust/src/tropical_rrtn.rs',
    'code/rust/src/sense.rs',
    'code/rust/src/specializer.rs',
    'code/rust/src/bin/link-bridge.rs',
  ]
  const summaries: RustModuleSummary[] = []

  for (const relPath of rustFiles) {
    const absPath = join(pkgRoot, relPath)
    if (!existsSync(absPath)) {
      errors.push(`Missing Rust source file: ${relPath}`)
      continue
    }
    const text = readFileSync(absPath, 'utf8')

    if (relPath === 'code/rust/src/lib.rs') {
      const structs = ['ProblemGraph', 'ReversibleTernaryEmbedding', 'CegarSplitter', 'QuotientNodeGpu']
        .filter(name => new RegExp(`\\bpub\\s+(?:struct|enum)\\s+${name}\\b`).test(text))
      summaries.push({
        relPath,
        summary:
          'Zero-dependency deterministic Rust core: `ProblemGraph` (re-opening A* and exact weighted bidirectional Dijkstra), `ReversibleTernaryEmbedding` (`U_R^3 = I`), and `CegarSplitter` with 16-byte GPU `QuotientNodeGpu` compilation.',
        highlights: structs,
      })
    } else if (relPath === 'code/rust/src/shaders.rs') {
      const wgslConsts: string[] = []
      const wgslRegex = /pub\s+const\s+([A-Z0-9_]+_WGSL)\s*:/g
      let m: RegExpExecArray | null
      while ((m = wgslRegex.exec(text)) !== null) {
        if (m[1]) {
          wgslConsts.push(m[1])
        }
      }
      summaries.push({
        relPath,
        summary:
          'Validated 2D-dispatched WebGPU WGSL 1.0 integer compute shaders (`<= 65,535` workgroups per axis, zero floats, `INF = 0xFFFFFFFFu`) covering `[N][K]` forward/reverse tropical landmarks + cyclic coordinates, guarded Bellman atomic relaxation, sparse per-action CSR Spohn ranked beliefs, quotient tree evaluation, arbitrary-width tiled `u32` Bitmask Pareto dominance, and parallel specialist candidate evaluation with linear MDL-weighted integer cost scoring (`SPECIALIST_EVAL_MDL_WGSL`).',
        highlights: wgslConsts,
      })
    } else if (relPath === 'code/rust/src/vm.rs') {
      const targetSymbols = [
        'VmSyscall',
        'VmInstruction',
        'VmProgram',
        'VmBudget',
        'VmHaltReason',
        'VmAssembler',
        'ReflectivePassKind',
        'GridMazeEnv',
      ]
      const highlights = targetSymbols.filter(name =>
        new RegExp(`\\bpub\\s+(?:struct|enum)\\s+${name}\\b`).test(text),
      )
      summaries.push({
        relPath,
        summary:
          'Pure-discrete checked `i128` 19-opcode register + linear-heap deterministic bytecode VM (`MAX_VM_WORD_BITS = 128`, memory-metered `SYS_EMIT_ACTION`, dynamic `QUEUE_BASE` solving `33 x 33` grids) with 5 CFG-preserving reflective bytecode passes.',
        highlights,
      })
    } else if (relPath === 'code/rust/src/tropical_rrtn.rs') {
      const targetSymbols = [
        'TropicalChannelMode',
        'TropicalRrtnConfig',
        'TropicalRrtnWeights',
        'TropicalRrtn',
        'RelationalWorkspaceGraph',
        'WeightedGraphProblem',
        'GuidedSearchOutcome',
        'AdmissibilityAudit',
      ]
      const highlights = targetSymbols.filter(name =>
        new RegExp(`\\bpub\\s+(?:struct|enum)\\s+${name}\\b`).test(text),
      )
      summaries.push({
        relPath,
        summary:
          'Pure-discrete checked `i128` order-preserving `1`-Lipschitz Tropical RRTN kernel (`MaxPlus`, `MinPlus`, `Coupled`) verifying exact symmetric `L_inf` and directed Lawvere non-expansiveness, adaptive fixed-point depth, constant `B_dl` across graph sizes, and admissible weighted A* search.',
        highlights,
      })
    } else if (relPath === 'code/rust/src/sense.rs') {
      const targetSymbols = [
        'Lifting53Level1D',
        'Lifting53Grid2D',
        'Lifting53TensorND',
        'ChangeEvent',
        'AmdfPeriodEstimate',
        'CrossChannelEstimate',
        'CausalDelayEstimate',
        'DispersionReport',
        'DiscreteTropicalJepa',
        'EgomotionConsensus3D',
        'SparseMetricPortalMap',
      ]
      const highlights = targetSymbols.filter(name =>
        new RegExp(`\\bpub\\s+(?:struct|enum)\\s+${name}\\b`).test(text),
      )
      summaries.push({
        relPath,
        summary:
          'Pure-discrete checked `i128` modality-agnostic sensory kernel: lossless 1D/2D/`d`-D CDF 5/3 lifting wavelets, strictly monotone-invariant ternary Census transform, sparse change events, exact rational AMDF period and cross-channel ITD/ILD lag estimation, contradiction-minimizing causal channel delay discovery, `1`-Lipschitz `DiscreteTropicalJepa` with Spohn cause energy and `k = 1` lazy unpack, `SE(3)`-discrete egomotion consensus, and `SparseMetricPortalMap` with exact Lawvere loop closure.',
        highlights,
      })
    } else if (relPath === 'code/rust/src/specializer.rs') {
      const targetSymbols = [
        'SpecialistAst',
        'SkillLibrary',
        'ProceduralBlockWorld',
        'CandidateMetaGpu',
        'CandidateEvalOutGpu',
        'SpecialistEvalParamsGpu',
        'SynthesisOutcome',
        'CurriculumStageReport',
      ]
      const highlights = targetSymbols.filter(name =>
        new RegExp(`\\bpub\\s+(?:struct|enum)\\s+${name}\\b`).test(text),
      )
      summaries.push({
        relPath,
        summary:
          'Pure-discrete zero-dependency Rust compositional specialist synthesizer and WGSL emulator: `SpecialistAst` with Kraft-McMillan prefix-free Elias-gamma two-part MDL (`library_bits` + `specialist_bits`), deterministic min-heap Dijkstra `ProceduralBlockWorld::solve_object_level`, live candidate-batch scoring through `emulate_specialist_eval_mdl_wgsl` mirroring `SPECIALIST_EVAL_MDL_WGSL` bit-for-bit with full overflow-safe bounds checks, and unbounded curriculum scaling benchmarks.',
        highlights,
      })
    } else if (relPath === 'code/rust/src/bin/link-bridge.rs') {
      summaries.push({
        relPath,
        summary:
          'Pure-discrete zero-dependency Rust stdio NDJSON bridge binary exposing exact `u128` budget-enforcing Dijkstra (`problem_graph` and `universal`), `IntEGraph` congruence extraction, and overflow-guarded `u64` specialist MDL scoring (`emulate_specialist_eval_mdl_wgsl`) directly to TypeScript `SelfImprovingIntelligence` with single-pass linear-time (`O(1)` per character) UTF-8 string decoding and zero external crates.',
        highlights: ['solve_universal_dijkstra_exact', 'handle_request_line'],
      })
    } else {
      const targetSymbols = [
        'CsrGraph',
        'PotentialTable',
        'SpohnBeliefFilter',
        'ContingentPolicy',
        'IntEGraph',
        'MinedMacro',
        'ProtectedKernel',
        'LinkEvolutionEngine',
        'LargeScaleBenchmark',
      ]
      const highlights = targetSymbols.filter(name =>
        new RegExp(`\\bpub\\s+(?:struct|enum)\\s+${name}\\b`).test(text),
      )
      summaries.push({
        relPath,
        summary:
          'Persistent multi-threaded integer CPU engine mirroring every WGSL kernel bit-for-bit: deterministic `CsrGraph` (overflow-guarded `(N - 1) * max_w < INF` and parallel-edge deduplication), `[N][K]` forward/reverse tropical ALT + cyclic coordinates (`PotentialTable`), sparse CSR Spohn ranked beliefs (`SpohnBeliefFilter`), contingent policy trees (`ContingentPolicy`), exact integer E-Graphs (`IntEGraph`), 2-competitive Ski-Rental macro mining (`MinedMacro`), arbitrary-width tiled Pareto frontiers, opaque `ProtectedKernel`, `LinkEvolutionEngine`, and `N = 10^5` `LargeScaleBenchmark` runs.',
        highlights,
      })
    }
  }

  return { modules: summaries, errors }
}

function parseOpenProblems(pkgRoot: string): readonly string[] {
  const path = join(pkgRoot, 'note', 'math', '05-open-mathematical-problems.md')
  if (!existsSync(path)) {
    return []
  }
  const text = readFileSync(path, 'utf8')
  const items: string[] = []
  const regex = /^##\s+(\d+\.\s+.+)$/gm
  let m: RegExpExecArray | null
  while ((m = regex.exec(text)) !== null) {
    if (m[1]) {
      items.push(sanitizeProse(m[1]))
    }
  }
  return items
}

function renderLedger(
  pkgRoot: string,
  strictModelTable: boolean,
): {
  readonly markdown: string
  readonly errors: readonly string[]
  readonly warnings: readonly string[]
} {
  const errors: string[] = []
  const tablePath = join(pkgRoot, 'task', 'model-table.json')
  const table = JSON.parse(readFileSync(tablePath, 'utf8')) as ModelTable
  const leanVersion = parseLeanToolchain(pkgRoot)
  const statements = parseStatementsManifest(pkgRoot)
  const axioms = parseAxiomsManifest(pkgRoot)

  const leanAudit = auditLeanModules(
    pkgRoot,
    table,
    statements.referencedTheorems,
    axioms.auditedTheorems,
    strictModelTable,
  )
  const suiteAudit = parseRegisteredSuites(pkgRoot)
  const tsAudit = parseExportedTsModules(pkgRoot)
  const rustAudit = inspectRustModules(pkgRoot)
  const openProblems = parseOpenProblems(pkgRoot)

  errors.push(...leanAudit.errors, ...suiteAudit.errors, ...tsAudit.errors, ...rustAudit.errors)

  for (const model of table.models) {
    if (!existsSync(join(pkgRoot, model.rust_module))) {
      errors.push(`Model ${model.id} references missing rust_module ${model.rust_module}`)
    }
    if (!existsSync(join(pkgRoot, model.ts_module))) {
      errors.push(`Model ${model.id} references missing ts_module ${model.ts_module}`)
    }
    if (!existsSync(join(pkgRoot, model.verify_suite))) {
      errors.push(`Model ${model.id} references missing verify_suite ${model.verify_suite}`)
    }
  }

  const totalHeadlines = leanAudit.modules.reduce((acc, m) => acc + m.headlineTheorems.length, 0)
  const totalDeclared = leanAudit.modules.reduce((acc, m) => acc + m.declaredTheoremCount, 0)
  const hasWebGpuHtml = existsSync(join(pkgRoot, 'view', 'link-webgpu-sim.html'))

  const lines: string[] = []
  lines.push('# Master Closure Ledger')
  lines.push('')
  lines.push(
    '> Auto-generated deterministically by `task/generate-closure-ledger.ts` from `task/model-table.json`, `code/proof/Link/*.lean`, `code/proof/Statements.lean`, `code/index.ts`, `code/rust/src/*.rs`, and `task/check-verify.ts`. Do not edit by hand.',
  )
  lines.push('')
  lines.push(
    'Canonical status ledger for `@cluesurf/link` under **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)). Every claim is separated into four strict epistemic tiers: **Proved in Lean**, **Verified in Code**, **Controlled Experiments**, and **Planned and Open Obligations**.',
  )
  lines.push('')

  // Tier 1: Proved in Lean
  lines.push(`## Tier 1: Proved in Lean \`${leanVersion}\` (\`code/proof/\`)`)
  lines.push('')
  const hasManifestCount = axioms.auditedTheorems.has('manifest_total_count')
  const auditedHeadlineCount = hasManifestCount
    ? axioms.auditedTheorems.size - 1
    : axioms.auditedTheorems.size
  const axiomNote = axioms.present
    ? hasManifestCount
      ? `Automated axiom audit manifest \`code/proof/Axioms.lean\` covers ${auditedHeadlineCount} headline theorems plus \`manifest_total_count\` (${axioms.auditedTheorems.size} entries total) alongside \`code/proof/Statements.lean\` (${statements.referencedTheorems.size} headline theorems, ${statements.pinnedCheckCount} pinned type checks).`
      : `Automated axiom audit manifest \`code/proof/Axioms.lean\` covers ${axioms.auditedTheorems.size} headline theorems alongside \`code/proof/Statements.lean\` (${statements.referencedTheorems.size} headline theorems, ${statements.pinnedCheckCount} pinned type checks).`
    : `Enforced automatically via \`code/proof/Statements.lean\` (${statements.referencedTheorems.size} headline theorems, ${statements.pinnedCheckCount} pinned type checks) and \`#print axioms\` inspection in \`pnpm check:lean\`.`
  lines.push(
    `Toolchain: \`leanprover/lean4:v${leanVersion}\` (pure Lean 4 standard library, \`0 sorry\`, \`0 Classical.choice\`, \`0 native_decide\`, \`0\` custom axioms across ${leanAudit.modules.length} modules, ${totalHeadlines} registered headline theorems, and ${totalDeclared} declared theorems). ${axiomNote}`,
  )
  lines.push('')
  lines.push('### Lean Proof Modules and Exact Headline Theorem Attribution')
  lines.push('')
  for (const mod of leanAudit.modules) {
    const scopeLabel =
      mod.modelNames.length > 0 ? sanitizeProse(mod.modelNames.join(' / ')) : 'Supporting Lean proof module'
    const thmList =
      mod.headlineTheorems.length > 0
        ? mod.headlineTheorems.map(t => `\`${t}\``).join(', ')
        : 'no registered headline theorems'
    lines.push(
      `- **\`${mod.moduleName}\`** (\`${mod.relPath}\`, ${mod.headlineTheorems.length} headline / ${mod.declaredTheoremCount} declared theorems): ${scopeLabel}. Verified headlines: ${thmList}.`,
    )
  }
  lines.push('')

  // Tier 2: Verified in Code
  lines.push('## Tier 2: Verified in Code')
  lines.push('')
  lines.push(
    'All TypeScript modules exported from `code/index.ts` and all Rust/WGSL modules under `code/rust/src/` are 100% pure-discrete integer/`BigInt` deterministic code (enforced fail-closed by `task/check-layers.ts`: zero random or pseudo-random generators, zero floating-point arrays or transcendentals, and zero wall-clock budget gating).',
  )
  lines.push('')
  lines.push('### Pure-Discrete TypeScript Modules (`code/index.ts`)')
  lines.push('')
  for (const mod of tsAudit.modules) {
    const exportTag =
      mod.exportKind === 'canonical-root'
        ? 'root export'
        : `namespaced export \`${mod.exportAlias}\``
    lines.push(`- **\`${mod.relPath}\`** (${exportTag}): ${mod.summary}`)
  }
  lines.push('')
  lines.push('### Isolation Boundary Scope')
  lines.push('')
  lines.push(
    '- **Formal VM Contract (Axiom L5):** pure data-encoded candidate IR (`DiscreteCandidateIr` / `Expr`) executed inside a fuel-metered and memory-metered interpreter with zero host write handles.',
  )
  lines.push(
    '- **Reference TypeScript Runtime (`ImmutableBoundary` and `ProtectedKernel`):** cooperative same-realm isolation using ECMAScript `#private` verifier fields, `deepImmutableSnapshot` cloning, `createFuelMeteredStep` transition metering, forbidden tamper-key rejection, and 1-bit Blum-Hardt Ladder readout (`proposeLadderPromotion`).',
  )
  lines.push(
    '- **Out-of-Process OS + `node:vm` Isolation (`code/runtime/real-code-sandbox.ts`):** executes untrusted candidate JavaScript patches as data literals inside a spawned child process confined by macOS Seatbelt (`sandbox-exec`, read-only, zero network, zero process-fork) and an isolated `node:vm` null-prototype context with pre-captured outer-realm intrinsics and per-call/process timeouts (full Linux seccomp/container or WASM isolation on non-macOS hosts remains deployment-layer configuration).',
  )
  lines.push('')
  lines.push('### Rust and WebGPU Systems Modules (`code/rust/src/` and `view/`)')
  lines.push('')
  for (const r of rustAudit.modules) {
    const hl =
      r.highlights.length > 0 ? ` Key symbols: ${r.highlights.map(h => `\`${h}\``).join(', ')}.` : ''
    lines.push(`- **\`${r.relPath}\`**: ${r.summary}${hl}`)
  }
  if (hasWebGpuHtml) {
    lines.push(
      '- **`view/link-webgpu-sim.html`**: live WebGPU browser execution (zero canned playback arrays), awaited shader compilation info and error-scope validation, batched GPU command passes, and live CPU/GPU parity telemetry.',
    )
  }
  lines.push('')
  lines.push(
    `### Registered Deterministic Verification Suites (\`${suiteAudit.suites.length}/${suiteAudit.diskSuites.length}\` on disk in \`task/check-verify.ts\`)`,
  )
  lines.push('')
  lines.push(
    'Every `test/verify/*.ts` suite on disk is registered and enforced fail-closed by `task/check-verify.ts`, and every model entry in `task/model-table.json` is cross-checked for real production imports by `task/check-model-table.ts`:',
  )
  lines.push('')
  for (const suite of suiteAudit.suites) {
    const desc =
      SUITE_DESCRIPTIONS[suite.relPath] ?? extractFirstDocSummary(join(pkgRoot, suite.relPath))
    const linkedModels = table.models
      .filter(m => m.verify_suite === suite.relPath)
      .map(m => `\`${m.lean_module}\``)
    const linkSuffix =
      linkedModels.length > 0 ? ` Linked formal modules: ${linkedModels.join(', ')}.` : ''
    lines.push(`- **\`${suite.relPath}\`** (group \`${suite.group}\`): ${desc}${linkSuffix}`)
  }
  lines.push('')

  // Tier 3: Controlled Experiments
  lines.push('## Tier 3: Controlled Experiments and Ablation Benchmarks')
  lines.push('')
  lines.push(
    'Empirical claims sit strictly below formal proof and unit verification and are tested deterministically under identical integer fuel meters:',
  )
  lines.push('')
  lines.push(
    '- **Equal-Budget Domain-Agnostic Comparisons (`code/agent/simulation.ts`, `test/verify/link-agent-simulation.ts`):** evaluates `LinkAgent` against `GreedySurfaceBaseline`, `SymmetricL1Baseline`, and `GreedyWidth1Link` on withheld domains under matched per-task fuel budget and `F_train` access.',
  )
  lines.push(
    '- **Surgical Integer `do`-Ablations (`code/ecology/capability-ecology.ts`, `code/recurse/benchmarks.ts`):** measures exact integer knockout and unseen-domain knock-in deltas (`Delta_ko`, `Delta_ki^{src}`, `Delta_ki^{tgt}`) separating active mechanisms from confounded passenger switches.',
  )
  lines.push(
    '- **Falsification Probes and Negative-Control Mutants (`test/verify/`):** verifies 4-state paired 2-cycle collapse (`2` classes vs bottom-up stall at `4`), 1-bit sensor flip survival, Two-Curtain active sensing separation, 15-state probe-collision Stratified `Equate` safety, `T = 250` data-independent 1-bit Blum-Hardt adaptive attack resistance, and Rust `N = 10^5` scaling runs.',
  )
  lines.push(
    '- **Experimental Scaffolding-Removal Ladder (`E0` through `E9`):** staged falsifiable benchmarks tracked in [07-how-intelligence-evolves-and-discovers.md](math/07-how-intelligence-evolves-and-discovers.md).',
  )
  lines.push(
    '- **Base v3/v4 Live Discovery Showdown & Reflective Benchmarks (`task/demo-discovery.ts`, `code/evolve/self-improving-engine.ts`, `code/vm/self-hosting-vm.ts`, `code/discover/multiscale-renormalization.ts`):** equal-budget 5-domain `G0 -> G3` compounding and causal `do`-ablations with zero `F_eval` training leaks, 5 reflective bytecode passes certified by sealed `F_val` Blum-Hardt Ladder on held-out `F_eval`, and 4-way multi-scale renormalization showdown with lazy `k = 1` unpack, honest `F_2` / nonlinear hard-wall controls, and `40 -> 3` anti-swamping.',
  )
  lines.push(
    '- **Modality-Agnostic Sensory Grounding & Dual-Domain Showdown (`task/demo-discovery.ts --scene sense`, `code/sense/signal-and-lifting.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/sense/world-map-and-physics.ts`):** lossless 2D CDF 5/3 lifting, monotone Census invariance, multi-rate causal transport-delay calibration, Discrete Tropical H-JEPA + Spohn `k = 1` lazy unpack vs naive patch-average JEPA on a 1-site lever in 99% noisy texture, and identical core validation across both `Physical3DAudiovisualWorld` and `AsynchronousTelemetryWorld`.',
  )
  lines.push(
    '- **Sealed-Holdout Multi-Domain Self-Improvement Benchmark (`task/demo-real-world-benchmark.ts`, `code/runtime/self-improvement-benchmark.ts`, `test/verify/self-improvement-benchmark.ts`):** symmetric-budget 3-domain (`code_debugging`, `arc_grid_reasoning`, `symbolic_workflow`) x 3-arm (`raw_proposer`, `static_retrieval`, `link_self_improving`) sealed-holdout benchmark verifying `24/24` holdout pass rate, `87%` oracle/token reduction (`24 -> 3` calls), and `0` unsafe executions using the offline calibrated deterministic proposer (with optional live provider adapters via `LINK_LLM_PROVIDER`).',
  )
  lines.push('')

  // Tier 4: Planned Extensions and Open Obligations
  lines.push('## Tier 4: Planned Extensions and Open Obligations')
  lines.push('')
  lines.push('### Planned Algorithmic and Systems Extensions (Not Yet Implemented)')
  lines.push('')
  lines.push(
    '- **Full Turing-Expressive `Expr` Levin Enumeration:** extending the implemented phase-resumed `LevinProgramAst` searcher in `code/search/portfolio.ts` to enumerate full `Expr` programs from `code/abstract/egraph-and-library.ts`.',
  )
  lines.push(
    '- **Cross-Platform Linux/Container and WASM Adversarial Isolation:** deployment-level Linux seccomp, container, or WASM sandboxing for arbitrary untrusted candidate code on non-macOS hosts beyond the implemented macOS Seatbelt (`sandbox-exec`) and isolated `node:vm` runner in `code/runtime/real-code-sandbox.ts`.',
  )
  lines.push(
    '- **Asymptotically Faster Hopcroft / Paige-Tarjan Refinement:** `O(|M||S| log |S|)` splitter queue optimization preserving the exact same greatest fixed point currently computed by `O(|M||S|^2)` top-down coinductive Moore refinement.',
  )
  lines.push(
    '- **WebGPU WGSL Kernels for Tropical RRTN & Multi-Scale Renormalization:** porting the verified pure-integer CPU kernels in `code/rust/src/tropical_rrtn.rs` and `code/discover/multiscale-renormalization.ts` to 2D-dispatched WGSL compute shaders.',
  )
  lines.push('')
  lines.push('### Open Mathematical Problems')
  lines.push('')
  lines.push(
    'Tracked with formal statements, partial bounds, and falsification targets in [05-open-mathematical-problems.md](math/05-open-mathematical-problems.md) and [complete-closure-roadmap.md](open/complete-closure-roadmap.md):',
  )
  lines.push('')
  for (const prob of openProblems) {
    lines.push(`- ${prob}`)
  }
  lines.push('')

  return { markdown: `${lines.join('\n')}`, errors, warnings: leanAudit.warnings }
}

function main(): void {
  const pkgRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
  const checkMode = process.argv.includes('--check')
  const strictModelTable = process.argv.includes('--strict')
  const targetPath = join(pkgRoot, 'note', 'master-closure-ledger.md')

  const { markdown, errors, warnings } = renderLedger(pkgRoot, strictModelTable)
  for (const w of warnings) {
    console.warn(`WARN generate-closure-ledger: ${w}`)
  }
  if (errors.length > 0) {
    console.error('FAIL generate-closure-ledger:')
    for (const err of errors) {
      console.error(`  - ${err}`)
    }
    process.exit(1)
  }

  if (checkMode) {
    const existing = existsSync(targetPath) ? readFileSync(targetPath, 'utf8') : ''
    if (existing !== markdown) {
      console.error(
        'FAIL generate-closure-ledger --check: note/master-closure-ledger.md is out of date. Run tsx task/generate-closure-ledger.ts.',
      )
      process.exit(1)
    }
    console.log('PASS generate-closure-ledger --check: note/master-closure-ledger.md is up to date.')
    return
  }

  writeFileSync(targetPath, markdown, 'utf8')
  console.log('PASS generate-closure-ledger: wrote note/master-closure-ledger.md')
}

main()
