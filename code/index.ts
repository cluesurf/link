/**
 * Public root exports for @cluesurf/link — 100% strictly discrete, deterministic,
 * zero-float, zero-PRNG formal model of general intelligence.
 */

// Canonical Base v2 Minimal Kernel (single source of truth)
export * from './base/minimal-kernel'

// Formal Foundation of Problem, Solution, and Intelligence
export * from './base/intelligence-foundation'

// Adaptive Realizability & Practical General Intelligence Engine
export * from './base/adaptive-intelligence'

// Decoupled Factored Concept-Universe Simulator
export * from './base/concept-universe'

// Autonomous Causal Subgoal Discovery, Pure-Observation Splitting, and Parametric Concept Worlds
export * from './base/autonomous-subgoal'
export * from './base/pure-observation-splitting'
export * from './base/parametric-concept-worlds'

// Open Frontiers & Scale-Invariant Self-Specializing Universal Solver
export * from './base/noisy-sensor-recovery'
export * from './base/reset-free-homing'
export * from './base/raw-stream-discovery'
export * from './base/autonomous-isomorphism'
export * from './base/universal-solver'
export {
  AutonomousCurriculumSpecializer,
  buildFlatSequenceAst,
  computeFlatSequenceBits,
  computeLevinMdlReport,
  computeLibraryBits,
  computeLibraryEntryBits,
  computeSpecialistBits,
  createProceduralBlockCurriculumWorld,
  createTwoSkillCompositeCurriculumWorld,
  discoverPeriodicBlockDecomposition,
  eliasGammaBits as specialistEliasGammaBits,
  evaluateSpecialistAst,
  exactBitWidth,
  formatSpecialistAst,
  maxFeasibleEliasGammaArg,
  passesSkillPromotionMdlGate,
  synthesizeComposedSpecialist,
  verifySpecialistCandidateOnProblem,
  type BlockCurriculumState,
  type CompositionalSynthesisOptions,
  type CompositionalSynthesisResult,
  type CurriculumSolveOutcome,
  type CurriculumSolveRequest,
  type CurriculumStageTelemetry,
  type LevinMdlReport,
  type PeriodicBlockDecomposition,
  type ProceduralBlockCurriculumWorld,
  type PromotedSkill,
  type SpecialistAst,
  type SpecialistVerificationOutcome,
  type TwoSkillCompositeCurriculumWorld,
  type TwoSkillCompositeState,
} from './base/recursive-self-specialization'
export * from './base/branching-parameterized-skills'
export * from './base/untrusted-proposer-firewall'
export * from './base/parametric-codec-synthesis'
export * from './base/approximate-morphism-transfer'
export * from './base/autonomous-skill-indexing'
export * from './base/exact-rational-stochastic'
export {
  CoupledCurriculumEscalator,
  MAX_COUPLED_CURRICULUM_STAGE,
  buildCoupledBlockExpr,
  buildCoupledStageExpr,
  computeStageDlBudgetBits,
  createCoupledStageWorld,
  runUnifiedClosedLoopPipeline,
  type CoupledCurriculumLadderReport,
  type CoupledCurriculumStageReport,
  type UnifiedClosedLoopOptions,
  type UnifiedClosedLoopReport,
} from './base/unified-closed-loop'
export * from './base/operational-sufficiency'
export * from './base/higher-order-anti-unification'
export * from './base/directed-gromov-hausdorff'
export * from './base/curriculum-and-dynamic-paging'
export * from './base/noisy-joint-representation'
export {
  buildDeBruijnExploitOpponent,
  computeBlumHardtTranscriptBound,
  createCoAdaptiveMetaAgent,
  createPeriodicStrategy,
  createTruthTableWindowOpponent,
  encodeRecentAgentWindow,
  evaluateCoAdaptiveMetaAgentAgainstAllWindow1Opponents,
  evaluateGeneratorInversionSecurityBound,
  evaluatePeriodicStrategyAgainstAllWindowOpponents,
  exactPowBigInt as boundedAdversaryExactPowBigInt,
  findFiniteStatePigeonholeCollision,
  freshIndependentKey,
  generateBinaryDeBruijnCycle,
  generateSmallSeedLadderTranscript,
  invertSmallSeedGenerator,
  matchingPenniesPayoff,
  runBlumHardtLadder,
  runSmallSeedInversionAttack,
  scoreSmallSeedHoldoutBatch,
  simulateRepeatedMatchingPennies,
  smallSeedHoldoutLabel,
  smallestPowerOfTwoStrictlyAbove,
  verifyBinaryDeBruijnCycle,
  verifyInversionResistanceExhaustively,
  type AdaptiveBoolStrategy,
  type BlumHardtLadderState,
  type CoAdaptiveSweepResult,
  type DeBruijnCycleVerification,
  type ExhaustiveInversionResistanceWitness,
  type FiniteStateCollisionWitness,
  type FiniteStateOpponentMachine,
  type GeneratorInversionSecurityReport,
  type MatchingPenniesRoundRecord,
  type RepeatedMatchingPenniesResult,
  type SmallSeedAttackReport,
  type WindowOpponentSweepResult,
} from './base/bounded-adversary-and-holdout'

// Pure-Discrete Problem Space, Three Distances & Macro Edges
export {
  ProblemGraph,
  aStarSearch,
  bidirectionalSearch,
  breadthFirstSearch,
  crystallizeMacroEdge,
  dijkstraSearch,
  evaluateThreeDistances,
  type BidirectionalResult,
  type MissingGap,
  type ProblemEdge,
  type SearchResult,
  type ThreeDistanceReport,
} from './base/problem-space'

// Pure-Discrete Reversible Ternary Embedding & Integer Associative Memory
export {
  FixedLawTripartiteSystem,
  ReversibleTernaryEmbedding,
  discreteAssociativeEnergy,
  discreteAssociativeRecall,
  discreteAssociativeStep,
  discreteHammingEnergy,
  discreteNegativeInnerProductEnergy,
  dotProduct,
  hammingDistance,
  mod3Add,
  mod3Mul,
  mod3Sub,
  observeCoarseWorkingState,
  runDiscreteAssociativeDescent,
  squaredDistance,
  squaredNorm,
  statesEqual,
  toTrit,
  type DiscreteAssociativeRecallResult,
  type DiscreteAssociativeTrajectory,
  type TripartiteState,
  type Trit,
} from './base/associative-memory'

// Pure-Discrete Autonomous Representation, P_DSL CEGAR & Equivariant Transfer
export {
  HiddenOntologyWorld,
  LatentLatchWorld,
  XorLockWorld,
  createCanonicalHiddenWorld,
  createCanonicalLatentLatchWorld,
  createPermutedTwinWorld,
  curriculumPriority,
  discoverEquivariantTransfer,
  evaluateOperationalIntelligence,
  resourceWeightedCompression,
  runAutonomousRepresentationSolver,
  valueOfComputation,
  type AutonomousSolveReport,
  type AutonomousSolverOptions,
  type CegarPredicate,
  type EquivariantTransferReport,
  type HiddenWorldConfig,
  type HiddenWorldState,
  type LatentLatchWorldConfig,
  type OpaqueEnvironment,
  type RawObservation,
  type SolverAblationFlags,
  type TransitionSample,
} from './base/autonomous-representation'

// Higher-level pure-discrete modules exposed cleanly as namespaced exports
export * as quasimetric from './metric/quasimetric'
export * as portfolio from './search/portfolio'
export * as worldModel from './model/world-model'
export * as nineSystem from './memory/nine-system'
export * as egraphAndLibrary from './abstract/egraph-and-library'
export * as protectedKernel from './recurse/protected-kernel'
export * as benchmarks from './recurse/benchmarks'
export * as capabilityEcology from './ecology/capability-ecology'
export * as linkAgent from './agent/link-agent'
export * as simulation from './agent/simulation'
export * as multimodalAndEmotion from './agent/multimodal-and-emotion'

// Base v3/v4 pure-discrete graph, active PSR/atlas, tropical RRTN, self-improvement, VM, science & discovery engines
export * as dpoAndPartialOrder from './graph/dpo-and-partial-order'
export * as rankedPsrAndAtlas from './model/ranked-psr-and-atlas'
export * as tropicalRrtnAndRepair from './guide/tropical-rrtn-and-repair'
export * as selfImprovingEngine from './evolve/self-improving-engine'
export * as selfHostingVm from './vm/self-hosting-vm'
export * as ontologyAndSkillIndex from './science/ontology-and-skill-index'
export * as multiscaleRenormalization from './discover/multiscale-renormalization'

// Modality-agnostic pure-discrete sensory lifting, Discrete Tropical H-JEPA, world mapping, hybrid physics & anytime control
export * as signalAndLifting from './sense/signal-and-lifting'
export * as discreteTropicalJepa from './sense/discrete-tropical-jepa'
export * as worldMapAndPhysics from './sense/world-map-and-physics'

// Model- and system-agnostic recursive self-improving intelligence runtime
export * from './runtime/proposer-adapters'
export * from './runtime/skill-persistence'
export * from './runtime/system-adapters'
export * from './runtime/self-improving-intelligence'
export * from './runtime/rust-engine-bridge'
export * from './runtime/real-code-sandbox'
export * from './runtime/grounded-perception-runtime'
export * from './runtime/self-improvement-benchmark'
