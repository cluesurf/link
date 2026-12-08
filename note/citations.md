# Citations and References for `@cluesurf/link`

Complete catalog of external papers, monographs, named theorems, algorithms, classic benchmark graphs, synthetic evaluation suites, and formal tooling referenced or implemented across `@cluesurf/link`.

## Summary and Dataset Policy

| Category | Count | Scope |
| --- | --: | --- |
| External downloaded datasets | `0` | Zero external dataset downloads. Every verification suite, Rust stress test, and browser simulator runs on pure deterministic procedural or synthetic generators in code. |
| Foundations of intelligence and compression | `19` | Levin search, MDL, BIC, Kraft-McMillan, Huffman, Elias gamma, Shannon, Cohen kappa, NFL, Hoeffding, Popper, Goodhart, UCB, Gittins, VOC, Eluder, Simpson, Kendall-Cureton. |
| Category theory and metric geometry | `18` | Lawvere metrics, Grothendieck `S ⋊ M`, quantales, provenance semirings, max-plus algebra, Matoušek `L_∞` walls, ALT landmarks, VP-trees, shortest paths, Dayan SR, Gromov-Hausdorff, Gronwall, Knaster-Tarski, Cheeger expanders, Pareto antichains. |
| Beliefs causality and verification | `16` | Spohn ranking theory, Viterbi, Blum-Hardt Ladder, CEGAR, Moore/Hopcroft/Paige-Tarjan bisimulation, Angluin `L*`, PSR, Krob undecidability, CSSR, Pearl `do`-calculus, Gödel/Rice/Löb, empowerment, Open Games, Lewis-RSA, Level-`k` ToM, abstract interpretation. |
| Graph rewriting synthesis and e-graphs | `20` | Adhesive DPO, structured cospans, Godefroid sleep sets, `1`-WL, Edmonds-Karp, Fiduccia-Mattheyses, Plotkin anti-unification, online ski-rental, e-graphs/`egg`/`egglog`, Stitch/DreamCoder, POET/MAP-Elites, Kanerva VSA, Hungarian matching, Smith Normal Form, Goldreich/Bent functions, RG, Hindsight/Options, Union-Find/Hasse/CFG, Hopfield/Koopman controls, FNV-1a/SHA-256. |
| Sensory grounding and control | `7` | CDF 5/3 integer lifting wavelets, Zabih-Woodfill Census transform, AMDF pitch, Rayleigh ITD/ILD, LeCun JEPA/H-JEPA, SLAM/occupancy/consensus, Aubin viability and hybrid systems. |
| Reversible computing and game theory | `5` | Bennett pebbling, von Neumann minimax and Nash, Zermelo/Kuhn, Stackelberg mixed commitment, Matching Pennies / Prisoner's Dilemma / Colonel Blotto. |
| Classic problems and procedural benchmarks | `18` | Hanoi, Gray code, 8 cubic LCF/Petersen expanders, `C_6` vs `C_3 + C_3`, Cayley groups, directed cycles, and 12 multi-domain procedural suites. |
| Formal tooling and standards | `6` | Lean `4.35.0`, Rust 2021, WebGPU / WGSL 1.0, TypeScript / Node.js, IEEE 754 (explicitly excluded), SVG / HTML5 / CFF 1.2.0. |

Every relative path below refers to files inside `@cluesurf/link`.

---

## Foundations of Intelligence and Compression

1. **Levin Universal Search (1973)**
   - Leonid A. Levin (1973). "Universal Sequential Search Problems." *Problems of Information Transmission* (*Problemy Peredachi Informatsii*), 9(3), 265-266 (English translation 1975).
   - Used in `note/math/00-minimal-kernel.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/07-how-intelligence-evolves-and-discovers.md`, `code/search/portfolio.ts`, `code/discover/multiscale-renormalization.ts`, `code/proof/Link/SelfImprovingDiscovery.lean`, `test/verify/quasimetric-and-portfolio.ts`, `test/verify/multiscale-renormalization.ts`.
   - Defines Link's discrete tractability band `W_res < 2^{DL_L(p*) + 1} * t(p*)`, phase-resumed `LevinProgramAst` search, and the bi-cost Levin-MDL free energy `F_B`.

2. **Minimum Description Length Principle (1978, 1983, 2007)**
   - Jorma Rissanen (1978). "Modeling by Shortest Data Description." *Automatica*, 14(5), 465-471.
   - Jorma Rissanen (1983). "A Universal Prior for Integers and Estimation by Minimum Description Length." *Annals of Statistics*, 11(2), 416-431.
   - Peter D. Grünwald (2007). *The Minimum Description Length Principle*. Cambridge, MA: MIT Press.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `code/base/minimal-kernel.ts`, `code/model/world-model.ts`, `code/science/ontology-and-skill-index.ts`, `code/discover/multiscale-renormalization.ts`, `code/sense/signal-and-lifting.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/rust/src/sense.rs`, `code/proof/Link/SelfImprovingDiscovery.lean`.
   - Governs two-part prefix-free model-plus-residual coding (`mdlBits`, `biCostFreeEnergy`, Q16 integer Rissanen penalty in CSSR, and `partition_mdl_half_bits` in lazy `k = 1` unpacking).

3. **Bayesian Information Criterion (1978)**
   - Gideon Schwarz (1978). "Estimating the Dimension of a Model." *Annals of Statistics*, 6(2), 461-464.
   - Used in `code/sense/signal-and-lifting.ts`, `code/rust/src/sense.rs`.
   - Implemented in pure integers as the discrete `(1/2) * ceil(log2(N))` parameter penalty per bucket in causal channel delay identification and lazy `k = 1` unpacking.

4. **Enumerative Source Coding (1973)**
   - Thomas M. Cover (1973). "Enumerative Source Encoding." *IEEE Transactions on Information Theory*, 19(1), 73-77.
   - Used in `code/discover/multiscale-renormalization.ts`.
   - Provides exact `BigInt` combinatorial two-part MDL coding (`ceilLog2(total + 1) + ceilLog2(C(total, ones))`) in causal interaction edge scoring.

5. **Kraft-McMillan Inequality (1949, 1956)**
   - Leon G. Kraft (1949). "A Device for Quantizing, Grouping, and Coding Amplitude-Modulated Pulses." Master's Thesis, MIT.
   - Brockway McMillan (1956). "Two Inequalities Implied by Unique Decipherability." *IRE Transactions on Information Theory*, 2(4), 115-116.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/06-computational-ecology-and-evolution.md`, `code/base/minimal-kernel.ts`, `code/abstract/egraph-and-library.ts`, `code/evolve/self-improving-engine.ts`, `code/science/ontology-and-skill-index.ts`, `code/discover/multiscale-renormalization.ts`, `code/proof/Link/RecursiveKernel.lean`, `test/verify/protected-kernel.ts`, `test/verify/base-math-theorems.ts`.
   - Enforced in exact dyadic integers over the full primitive-plus-macro alphabet plus explicit stop token `⊥`, blocking free codeword inflation during library growth.

6. **Huffman Prefix Coding (1952)**
   - David A. Huffman (1952). "A Method for the Construction of Minimum-Redundancy Codes." *Proceedings of the IRE*, 40(9), 1098-1101.
   - Used in `code/base/minimal-kernel.ts`, `code/abstract/egraph-and-library.ts`, `test/verify/protected-kernel.ts`.
   - Assigns Kraft-valid prefix codeword lengths to operator libraries from exact integer usage counts (`rebalanceCodeLengthsHuffman`).

7. **Elias Gamma Universal Integer Coding (1975)**
   - Peter Elias (1975). "Universal Codeword Sets and Representations of the Integers." *IEEE Transactions on Information Theory*, 21(2), 194-203.
   - Used in `code/base/minimal-kernel.ts`, `code/guide/tropical-rrtn-and-repair.ts`, `code/evolve/self-improving-engine.ts`, `code/vm/self-hosting-vm.ts`, `code/science/ontology-and-skill-index.ts`, `code/discover/multiscale-renormalization.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/sense/world-map-and-physics.ts`, `code/rust/src/vm.rs`, `code/rust/src/tropical_rrtn.rs`.
   - Provides exact prefix-free integer bit-length accounting (`eliasGammaNonNegBits`, `eliasGammaSignedBits`, `elias_gamma_bits_u128`) for `B_dl` across bytecode, RRTN weights, ontologies, and IR terms.

8. **Shannon Information Theory (1948)**
   - Claude E. Shannon (1948). "A Mathematical Theory of Communication." *Bell System Technical Journal*, 27(3), 379-423 and 27(4), 623-656.
   - Used in `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `note/math/07-how-intelligence-evolves-and-discovers.md`.
   - Grounds the bisimulation mutual-information lower bound `I(S : E(S)) >= H_bisim` against representational collapse.

9. **Cohen Kappa Chance-Adjusted Agreement (1960)**
   - Jacob Cohen (1960). "A Coefficient of Agreement for Nominal Scales." *Educational and Psychological Measurement*, 20(1), 37-46.
   - Used in `code/sense/signal-and-lifting.ts`.
   - Computed via exact `BigInt` cross-multiplication (`κ >= 3/4`) to distinguish genuine driver periodicity from skewed sparse impulse trains and piecewise-constant held steps.

10. **No-Free-Lunch Theorems (1997)**
    - David H. Wolpert and William G. Macready (1997). "No Free Lunch Theorems for Optimization." *IEEE Transactions on Evolutionary Computation*, 1(1), 67-82.
    - Used in `note/math/00-minimal-kernel.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/07-how-intelligence-evolves-and-discovers.md`, `note/open/complete-closure-roadmap.md`, `code/proof/Link/MinimalKernel.lean`, `code/proof/Link/DiscreteAlgorithms.lean`, `test/verify/base-math-theorems.ts`.
    - Proved constructively in Lean 4 for finite non-adaptive and adaptive query trees over all permutations of finite domains.

11. **Hoeffding Inequality (1963)**
    - Wassily Hoeffding (1963). "Probability Inequalities for Sums of Bounded Random Variables." *Journal of the American Statistical Association*, 58(301), 13-30.
    - Used in `note/math/04-recursive-closure-and-incompleteness.md`.
    - Applied in the union-bound proof of 1-bit Blum-Hardt Ladder holdout generalization over at most `T (T + 1)^K` transcript-indexed hypotheses.

12. **Popperian Falsificationism (1934, 1959)**
    - Karl R. Popper (1934/1959). *The Logic of Scientific Discovery*. London: Hutchinson (original *Logik der Forschung*, Vienna: Springer, 1934).
    - Used in `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `note/agent-design.md`, `note/working-ai-system.md`, `code/base/minimal-kernel.ts`, `test/verify/discrete-minimal-kernel.ts`.
    - Encoded in graded discrete evidence `E(β_0, π, G) -> (falsified, residualCost, mdlBits)` so a single verified counterexample immediately falsifies a conjectured law or shortcut.

13. **Goodhart Law (1975)**
    - Charles A. E. Goodhart (1975). "Problems of Monetary Management: The U.K. Experience." In *Papers in Monetary Economics*, Vol. I, Reserve Bank of Australia.
    - Used in `note/math/04-recursive-closure-and-incompleteness.md`, `note/agent-design.md`, `note/rust-webgpu-engine.md`, `code/proof/Link/RecursiveKernel.lean` (`unprotected_verifier_goodhart_collapse`), `task/model-table.json`.
    - Formalized constructively in Lean 4 as an explicit collapse theorem when evaluation-boundary write-isolation is violated.

14. **Upper Confidence Bound Scheduling (2002)**
    - Peter Auer, Nicolò Cesa-Bianchi, and Paul Fischer (2002). "Finite-Time Analysis of the Multiarmed Bandit Problem." *Machine Learning*, 47(2-3), 235-256.
    - Used in `code/search/portfolio.ts`, `test/verify/quasimetric-and-portfolio.ts`.
    - Implemented in exact rational arithmetic (`ExactRatio`) in `SolverScheduler` across the 7-solver discrete portfolio.

15. **Gittins Index (1979)**
    - John C. Gittins (1979). "Bandit Processes and Dynamic Allocation Indices." *Journal of the Royal Statistical Society: Series B*, 41(2), 148-164.
    - Used in `note/math/05-open-mathematical-problems.md` (Open Problem 2).
    - Contrasted with coupled capability-DAG curriculum scheduling.

16. **Value of Computation and Rational Metareasoning (1991, 2012)**
    - Stuart J. Russell and Eric H. Wefald (1991). *Do the Right Thing: Studies in Limited Rationality*. Cambridge, MA: MIT Press.
    - Nicholas Hay, Stuart Russell, David Tolpin, and Solomon Eyal Shimony (2012). "Selecting Computations: Theory and Applications." *UAI 2012*, arXiv:1207.5879.
    - Used in `code/base/autonomous-representation.ts` (`valueOfComputation`), `code/index.ts`, `code/evolve/self-improving-engine.ts`, `test/verify/self-improving-engine.ts`.
    - Instantiated in pure integer and rational arithmetic as discrete VOC (`VOC(m) = V(A | m) - V(A) - C(m)`) and marginal return `ΔI_B / ΔB`.

17. **Eluder Dimension (2013)**
    - Daniel Russo and Benjamin Van Roy (2013). "Eluder Dimension and the Sample Complexity of Optimistic Exploration." *NeurIPS 2013*, 2256-2264.
    - Zheng Wen and Benjamin Van Roy (2013). "Efficient Exploration and Value Function Generalization in Deterministic Systems." *NeurIPS 2013*, arXiv:1307.4847.
    - Used in `code/model/ranked-psr-and-atlas.ts`.
    - Guides deterministic contradiction-driven core-test basis expansion (`eluderWitnessCount`) in `ActiveRankedPsrLearner`.

18. **Simpson Diversity Concentration (1949)**
    - Edward H. Simpson (1949). "Measurement of Diversity." *Nature*, 163(4148), 688.
    - Used in `code/base/associative-memory.ts`.
    - Exact integer concentration functional `∑ w_μ²` measuring discrete associative recall sharpness.

19. **Rank-Biserial Concordance Association (1938, 1956)**
    - Maurice G. Kendall (1938). "A New Measure of Rank Correlation." *Biometrika*, 30(1-2), 81-93.
    - Edward E. Cureton (1956). "Rank-Biserial Correlation." *Psychometrika*, 21(3), 287-290.
    - Used in `code/ecology/capability-ecology.ts` (`exactConcordanceAssociation`).
    - Replaces floating-point Pearson correlation with an exact rational concordance measure inside `InterventionalScienceLab`.

---

## Category Theory and Metric Geometry

1. **Lawvere Metric Spaces and Enriched Yoneda Lemma (1973)**
   - F. William Lawvere (1973). "Metric Spaces, Generalized Logic, and Closed Categories." *Rendiconti del Seminario Matematico e Fisico di Milano*, 43, 135-166 (reprinted in *Reprints in Theory and Applications of Categories*, No. 1, 2002, 1-37).
   - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `note/math/01-lawvere-problem-geometry.md`, `note/math/readme.md`, `code/proof/Link/LawvereQuasimetric.lean`, `code/proof/Link/TropicalUniversality.lean`, `code/proof/Link/MinimalKernel.lean`, `code/base/minimal-kernel.ts`, `code/metric/quasimetric.ts`, `code/guide/tropical-rrtn-and-repair.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/rust/src/shaders.rs`, `code/rust/src/sense.rs`, `view/link-webgpu-sim.html`, `test/verify/base-math-theorems.ts`.
   - Forms Axiom L1 of `@cluesurf/link`, modeling directed problem spaces as categories enriched over `(ℕ ∪ {∞}, ≥, +, 0)` with exact internal Hom `costMonus`.

2. **Grothendieck Construction (1971)**
   - Alexander Grothendieck (1971). *Revêtements Étales et Groupe Fondamental (SGA 1)*, Exposé VI. Lecture Notes in Mathematics 224, Springer.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/01-lawvere-problem-geometry.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/readme.md`, `note/research/foundations-of-link.md`, `note/open/complete-closure-roadmap.md`.
   - Formalizes partial state-indexed operator application `(s, w) : s → w · s` as the Grothendieck action category `S ⋊ M`.

3. **Quantales and Residuation (1986, 1990)**
   - Christopher J. Mulvey (1986). "&." *Supplemento ai Rendiconti del Circolo Matematico di Palermo*, Series II, 12, 99-104.
   - Kimmo I. Rosenthal (1990). *Quantales and Their Applications*. Pitman Research Notes in Mathematics 234, Longman.
   - Used in `note/math/01-lawvere-problem-geometry.md`, `note/math/readme.md`, `code/proof/Link/GameAndPolicy.lean`, `code/proof/Link/GraphAndPartialOrder.lean`, `code/graph/dpo-and-partial-order.ts`, `test/verify/dpo-and-partial-order.ts`.
   - Unifies five verified discrete cost and provenance algebras (Boolean, Tropical `Cost`, `LexParetoCost`, Pareto antichains `𝒫_↑(Q_viable)`, and `PosBool` Why-Provenance) with residuation.

4. **Provenance Semirings (2007)**
   - Todd J. Green, Grigoris Karvounarakis, and Val Tannen (2007). "Provenance Semirings." *Proceedings of the 26th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2007)*, 31-40. DOI: `10.1145/1265530.1265535`.
   - Used in `code/graph/dpo-and-partial-order.ts`, `code/proof/Link/GraphAndPartialOrder.lean` (`provenance_quantale_residuation`), `test/verify/dpo-and-partial-order.ts`.
   - Implemented as Instance 5 of `DiscreteQuantale<Q>` over minimal antichains of witness tag sets with Lean-proved residuation.

5. **Max-Plus and Min-Plus Tropical Algebra (1992)**
   - François Baccelli, Guy Cohen, Geert Jan Olsder, and Jean-Pierre Quadrat (1992). *Synchronization and Linearity: An Algebra for Discrete Event Systems*. Chichester: Wiley.
   - Used in `note/math/01-lawvere-problem-geometry.md`, `code/proof/Link/TropicalUniversality.lean`, `code/proof/Link/TropicalRrtn.lean`, `code/guide/tropical-rrtn-and-repair.ts`, `code/rust/src/tropical_rrtn.rs`, `code/sense/discrete-tropical-jepa.ts`.
   - Underpins Tropical `L_∞` potentials, `1`-Lipschitz Max-Plus/Min-Plus/Coupled Tropical RRTNs, and min-plus Viterbi belief filtering.

6. **Matoušek `L_∞` Metric Embedding Lower Bounds (1996, 1997)**
   - Jiří Matoušek (1996). "On the Distortion Required for Embedding Finite Metric Spaces into Normed Spaces." *Israel Journal of Mathematics*, 93, 333-344.
   - Jiří Matoušek (1997). "On Embedding Expander Graphs into `ℓ_p` Spaces." *Israel Journal of Mathematics*, 102, 189-197.
   - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `note/math/01-lawvere-problem-geometry.md`, `note/math/05-open-mathematical-problems.md`, `note/math/07-how-intelligence-evolves-and-discovers.md`, `note/math/readme.md`, `note/open/complete-closure-roadmap.md`, `note/recursive-intelligence-architecture.md`, `note/working-ai-system.md`.
   - Establishes geometric embedding walls (`Ω(n^{1/2}/log n)` on girth-6 `C_4`-free graphs and `k ≥ n^{c(d, λ_2)/D}` on bounded-degree expanders).

7. **ALT Landmark Shortest-Path Heuristics (2005)**
   - Andrew V. Goldberg and Chris Harrelson (2005). "Computing the Shortest Path: A* Search Meets Graph Theory." *Proceedings of the 16th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005)*, 156-165.
   - Used in `note/rust-webgpu-engine.md`, `code/base/minimal-kernel.ts` (`TropicalLandmarkQuasimetric`), `code/metric/quasimetric.ts`, `code/rust/src/engine.rs`, `code/rust/src/shaders.rs`.
   - Realized as `[N][K]` forward and reverse integer landmark potentials with `costMonus` triangle pruning on CPU and WebGPU WGSL.

8. **Vantage-Point Trees and Metric Triangle Pruning (1993)**
   - Peter N. Yianilos (1993). "Data Structures and Algorithms for Nearest Neighbor Search in General Metric Spaces." *Proceedings of the 4th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 1993)*, 311-321.
   - Used in `code/proof/Link/TropicalRrtn.lean` (`tropical_skill_index_asymmetric_pruning_sound`), `code/science/ontology-and-skill-index.ts` (`TropicalSkillIndex`), `code/rust/src/sense.rs`.
   - Generalized to directed Lawvere quasimetrics for 100% exact sub-linear skill retrieval and place-portal loop-closure search.

9. **Classic Shortest-Path and Search Algorithms (1956-1971)**
   - Lester R. Ford Jr. (1956), *Network Flow Theory*, RAND P-923, and Richard Bellman (1958), "On a Routing Problem," *Quarterly of Applied Mathematics*, 16(1), 87-90.
   - Edward F. Moore (1959), "The Shortest Path Through a Maze," *Proceedings of an International Symposium on the Theory of Switching*, Part II, 285-292.
   - Edsger W. Dijkstra (1959), "A Note on Two Problems in Connexion with Graphs," *Numerische Mathematik*, 1, 269-271.
   - Robert W. Floyd (1962), "Algorithm 97: Shortest Path," *Communications of the ACM*, 5(6), 345, and Stephen Warshall (1962), "A Theorem on Boolean Matrices," *Journal of the ACM*, 9(1), 11-12.
   - Peter E. Hart, Nils J. Nilsson, and Bertram Raphael (1968), "A Formal Basis for the Heuristic Determination of Minimum Cost Paths," *IEEE Transactions on Systems Science and Cybernetics*, 4(2), 100-107.
   - Ira Pohl (1971), "Bi-Directional Search," *Machine Intelligence*, 6, 127-140, and Nils J. Nilsson (1971), *Problem-Solving Methods in Artificial Intelligence*, McGraw-Hill.
   - Used in `code/proof/Link/ProblemSpace.lean`, `code/proof/Link/MinimalKernel.lean`, `code/base/problem-space.ts`, `code/search/portfolio.ts`, `code/metric/quasimetric.ts`, `code/guide/tropical-rrtn-and-repair.ts`, `code/rust/src/engine.rs`, `code/rust/src/shaders.rs`, `code/rust/src/tropical_rrtn.rs`, `view/link-webgpu-sim.html`.
   - Implemented over pure integer `DiscreteCost` with Lean-proved consistent-A* optimality and lock-free WGSL parallel Bellman-Ford relaxation.

10. **Successor Representation (1993)**
    - Peter Dayan (1993). "Improving Generalization for Temporal Difference Learning: The Successor Representation." *Neural Computation*, 5(4), 613-624.
    - Used in `code/metric/quasimetric.ts` (`DiscreteSuccessorMatrix`), `test/verify/quasimetric-and-portfolio.ts`.
    - Computes exact rational `(I - γ P)^{-1}` via `ExactRatio` Gauss-Jordan elimination and `BigInt` power sums with zero floating-point drift.

11. **Dushnik-Miller Order Dimension (1941, 1982)**
    - Ben Dushnik and E. W. Miller (1941). "Partially Ordered Sets." *American Journal of Mathematics*, 63(3), 600-610.
    - Mihalis Yannakakis (1982). "The Complexity of the Partial Order Dimension Problem." *SIAM Journal on Algebraic and Discrete Methods*, 3(3), 351-358.
    - Used in `note/math/05-open-mathematical-problems.md` (Open Problem 6).
    - Shows flat `L_∞` embedding dimension on posets reduces to order dimension (NP-complete for `k ≥ 3`).

12. **Gromov-Hausdorff Distance (1981, 1999)**
    - Mikhail Gromov (1981). *Structures Métriques pour les Variétés Riemanniennes*. Paris: CEDIC/Fernand Nathan (English edition: *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 1999).
    - Used in `note/math/05-open-mathematical-problems.md` (Open Problem 9), `note/open/complete-closure-roadmap.md`, `note/master-closure-ledger.md`.
    - Sets the directed distortion metric `δ_GH(Q_1, Q_2)` for cross-domain transfer bounds.

13. **Discrete Gronwall Inequality (1919)**
    - Thomas Hakon Gronwall (1919). "Note on the Derivatives with Respect to a Parameter of the Solutions of a System of Differential Equations." *Annals of Mathematics*, 20(4), 292-296.
    - Used in `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `code/proof/Link/RecursiveKernel.lean`, `test/verify/base-math-theorems.ts`.
    - Formalized in exact cross-multiplied integer arithmetic over `ℚ_{≥ 0}` to bound multi-step abstract rollout drift alongside discrete contraction impossibility on separated `ℕ`-valued spaces.

14. **Knaster-Tarski Fixed-Point Theorem and Galois Connections (1928, 1944, 1955)**
    - Bronisław Knaster (1928). "Un théorème sur les fonctions d'ensembles." *Annales de la Société Polonaise de Mathématique*, 6, 133-134.
    - Øystein Ore (1944). "Galois Connexions." *Transactions of the American Mathematical Society*, 55(3), 493-513.
    - Alfred Tarski (1955). "A Lattice-Theoretical Fixpoint Theorem and Its Applications." *Pacific Journal of Mathematics*, 5(2), 285-309.
    - Used in `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `code/proof/Link/GameAndPolicy.lean` (`viability_gfp_soundness`), `code/proof/Link/DiscreteAlgorithms.lean`.
    - Guarantees finite convergence of greatest fixed points for coinductive bisimulation refinement and safety viability kernels, plus the `(Ker, Sat)` predicate-partition Galois connection.

15. **Kantorovich Optimal Transport and QMDP Analytic Extensions (1942, 1995)**
    - Leonid V. Kantorovich (1942). "On the Translocation of Masses." *Doklady Akademii Nauk SSSR*, 37, 199-201.
    - Michael L. Littman, Anthony R. Cassandra, and Leslie Pack Kaelbling (1995). "Learning Policies for Partially Observable Environments: Scaling Up." *ICML 1995*, 362-370.
    - Used in `note/math/01-lawvere-problem-geometry.md` (Theorem 1.6, explicitly segregated outside the discrete base).
    - Documents how continuous optimal-transport duality and QMDP bounds appear strictly as analytic limit extensions.

16. **Cantor Cardinality Theorem (1891)**
    - Georg Cantor (1891). "Ueber eine elementare Frage der Mannigfaltigkeitslehre." *Jahresbericht der Deutschen Mathematiker-Vereinigung*, 1, 75-78.
    - Used in `note/universal-world-and-cognition.md`.
    - Rules out unbounded nested powerset Theory-of-Mind hierarchies `Pow(S_agent)`, motivating bounded Level-`k` ranked beliefs.

17. **Cheeger Conductance and Ramanujan Expanders (1970, 1985, 1988)**
    - Jeff Cheeger (1970). "A Lower Bound for the Smallest Eigenvalue of the Laplacian." In *Problems in Analysis*, Princeton University Press, 195-199.
    - Noga Alon and Vitali D. Milman (1985). "`λ_1`, Isoperimetric Inequalities for Graphs, and Superconcentrators." *Journal of Combinatorial Theory, Series B*, 38(1), 73-88.
    - Alexander Lubotzky, Ralph Phillips, and Peter Sarnak (1988). "Ramanujan Graphs." *Combinatorica*, 8(3), 261-277.
    - Used in `code/discover/multiscale-renormalization.ts`, `test/verify/multiscale-renormalization.ts`.
    - Sets the high-conductance refusal boundary (`Φ ≥ 1/6`) verified on deterministic cubic symmetric expanders so cospan discovery refuses false modularity.

18. **Pareto Dominance Antichains (1896)**
    - Vilfredo Pareto (1896). *Cours d'Économie Politique*. Lausanne: Rouge.
    - Used in `code/base/minimal-kernel.ts`, `code/graph/dpo-and-partial-order.ts`, `code/ecology/capability-ecology.ts`, `code/proof/Link/GameAndPolicy.lean` (`pareto_antichain_quantale_soundness`, `bitmask_pareto_frontier_dominance`), `code/rust/src/shaders.rs`.
    - Lifts `Q_viable` to minimal Pareto antichains under union and Minkowski addition for multi-objective shortest paths and stepping-stone frontiers.

---

## Beliefs Causality and Formal Verification

1. **Spohn Ranking Theory (1988, 2012)**
   - Wolfgang Spohn (1988). "Ordinal Conditional Functions: A Dynamic Theory of Epistemic States." In W. L. Harper and B. Skyrms (Eds.), *Causation in Decision, Belief Change, and Statistics*, Vol. II, Kluwer, 105-134.
   - Wolfgang Spohn (2012). *The Laws of Belief: Ranking Theory and Its Philosophical Applications*. Oxford: Oxford University Press.
   - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `note/math/01-lawvere-problem-geometry.md`, `code/proof/Link/RankedBelief.lean`, `code/proof/Link/RankedPsrAndAtlas.lean`, `code/proof/Link/DiscreteJepaAndSignals.lean`, `code/base/minimal-kernel.ts`, `code/model/ranked-psr-and-atlas.ts`, `code/agent/multimodal-and-emotion.ts`, `code/discover/multiscale-renormalization.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/sense/world-map-and-physics.ts`, `code/rust/src/engine.rs`, `code/rust/src/shaders.rs`, `code/rust/src/sense.rs`, `view/link-webgpu-sim.html`, `view/discovery-lab.html`, `view/problem-space-explorer.html`.
   - Replaces floating-point Bayesian probabilities with exact integer disbelief ranks `β ∈ [S_disc, Cost]` surviving bounded sensor faults without empty-set collapse.

2. **Viterbi Min-Plus Filtering (1967)**
   - Andrew J. Viterbi (1967). "Error Bounds for Convolutional Codes and an Asymptotically Optimum Decoding Algorithm." *IEEE Transactions on Information Theory*, 13(2), 260-269.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/01-lawvere-problem-geometry.md`, `code/proof/Link/RankedBelief.lean`, `code/proof/Link/GameAndPolicy.lean`, `code/base/minimal-kernel.ts`, `code/rust/src/shaders.rs`.
   - Executes exact integer min-plus belief propagation and multi-step transition composition `τ*` with guarded `costMonus` normalization.

3. **Blum-Hardt Deterministic Ladder Algorithm (2015)**
   - Avrim Blum and Moritz Hardt (2015). "The Ladder: A Reliable Leaderboard for Machine Learning Competitions." *Proceedings of the 32nd International Conference on Machine Learning (ICML 2015)*, PMLR 37, 1006-1014, arXiv:1502.04585.
   - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `note/math/readme.md`, `code/proof/Link/RecursiveKernel.lean` (`blum_hardt_ladder_promotion_bound`), `code/base/minimal-kernel.ts`, `code/recurse/protected-kernel.ts`, `code/recurse/benchmarks.ts`, `code/agent/link-agent.ts`, `code/evolve/self-improving-engine.ts`, `code/vm/self-hosting-vm.ts`, `view/link-webgpu-sim.html`, `test/verify/discrete-minimal-kernel.ts`, `test/verify/protected-kernel.ts`.
   - Enforces readout-channel isolation via 1-bit monotone promotion gating (`≤ (T + 1)^K` transcripts), tested against `T = 250` adaptive holdout attacks.

4. **Counterexample-Guided Abstraction Refinement (2000, 2003)**
   - Edmund M. Clarke, Orna Grumberg, Somesh Jha, Yuan Lu, and Helmut Veith (2000). "Counterexample-Guided Abstraction Refinement." *CAV 2000*, LNCS 1855, 154-169. Journal version: *Journal of the ACM*, 50(5), 752-794 (2003).
   - Used in `CITATION.cff`, `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `code/proof/Link/CegarRefinement.lean` (`cegar_split_terminates`), `code/base/minimal-kernel.ts`, `code/base/autonomous-representation.ts`, `code/agent/link-agent.ts`, `code/agent/multimodal-and-emotion.ts`, `code/rust/src/lib.rs`, `code/rust/src/shaders.rs`, `view/link-webgpu-sim.html`, `test/verify/cegar-autonomous-solver.ts`.
   - Instantiated as ascending-`DL` `P_DSL` compositional predicate synthesis on transition contradictions with Lean-proved `≤ |S| - 1` termination.

5. **Coinductive Partition Refinement and Bisimulation (1956-1987)**
   - Edward F. Moore (1956). "Gedanken-Experiments on Sequential Machines." *Automata Studies*, Princeton University Press, 129-153.
   - John E. Hopcroft (1971). "An `n log n` Algorithm for Minimizing States in a Finite Automaton." *Theory of Machines and Computations*, Academic Press, 189-196.
   - Robin Milner (1980). *A Calculus of Communicating Systems*. Lecture Notes in Computer Science 92, Springer.
   - David Park (1981). "Concurrency and Automata on Infinite Sequences." *Theoretical Computer Science*, LNCS 104, 167-183.
   - Robert Paige and Robert E. Tarjan (1987). "Three Partition Refinement Algorithms." *SIAM Journal on Computing*, 16(6), 973-989.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `note/agent-design.md`, `note/open/complete-closure-roadmap.md`, `note/master-closure-ledger.md`, `code/proof/Link/DiscreteAlgorithms.lean` (`coinductive_moore_coarsest_bisimulation`), `code/base/minimal-kernel.ts`, `code/model/world-model.ts`, `code/agent/multimodal-and-emotion.ts`, `test/verify/discrete-minimal-kernel.ts`, `test/verify/world-model-and-memory.ts`.
   - Computes the unique coarsest weighted Lawvere bisimulation preserving `(G, dom, w)` via top-down coinductive Moore refinement.

6. **Angluin `L*` Active Automaton Learning (1987)**
   - Dana Angluin (1987). "Learning Regular Sets from Queries and Counterexamples." *Information and Computation*, 75(2), 87-106. DOI: `10.1016/0890-5401(87)90052-6`.
   - Used in `note/math/05-open-mathematical-problems.md` (Open Problem 1).
   - Provides active automaton-learning background for black-box quotient sample complexity.

7. **Predictive State Representations (2001)**
   - Michael L. Littman, Richard S. Sutton, and Satinder Singh (2001). "Predictive Representations of State." *Advances in Neural Information Processing Systems 14 (NIPS 2001)*, 1555-1561.
   - Used in `readme.md`, `note/master-closure-ledger.md`, `code/model/ranked-psr-and-atlas.ts`, `code/proof/Link/RankedPsrAndAtlas.lean`, `code/evolve/self-improving-engine.ts`, `test/verify/ranked-psr-and-atlas.ts`.
   - Adapted to pure-integer Spohn-ranked core-test vectors with exact Hamming margins and active minimax probing.

8. **Krob Tropical Weighted Automaton Undecidability (1994)**
   - Daniel Krob (1994). "The Equality Problem for Rational Series with Multiplicities in the Tropical Semiring Is Undecidable." *International Journal of Algebra and Computation*, 4(3), 405-425.
   - Used in `code/model/ranked-psr-and-atlas.ts`.
   - Recorded as an explicit formal scope boundary restricting active ranked PSR learning to deterministic or finitely ambiguous hypothesis classes.

9. **Causal-State Splitting Reconstruction and Computational Mechanics (2001, 2004)**
   - Cosma Rohilla Shalizi and James P. Crutchfield (2001). "Computational Mechanics: Pattern and Prediction, Structure and Simplicity." *Journal of Statistical Physics*, 104(3-4), 817-879.
   - Cosma Rohilla Shalizi and Kristina Lisa Klinkner (2004). "Blind Construction of Optimal Nonlinear Recursive Predictors for Discrete Sequences." *UAI 2004*, 504-511.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `code/model/world-model.ts`, `test/verify/world-model-and-memory.ts`.
   - Implemented as a pure-integer Q16 Rissanen-MDL causal-state reconstructor and analytically compared with weighted bisimulation.

10. **Interventional Causality and `do`-Calculus (2000, 2009)**
    - Judea Pearl (2000/2009). *Causality: Models, Reasoning, and Inference* (2nd ed., 2009). Cambridge: Cambridge University Press.
    - Used in `note/math/00-minimal-kernel.md`, `note/math/06-computational-ecology-and-evolution.md`, `note/math/07-how-intelligence-evolves-and-discovers.md`, `code/ecology/capability-ecology.ts`, `code/evolve/self-improving-engine.ts`, `test/verify/capability-ecology.ts`, `test/verify/self-improving-engine.ts`.
    - Governs surgical `do()` knockouts and knock-ins separating causal capabilities from correlated passenger traits.

11. **Gödel Incompleteness Rice Undecidability Craig Trick and Löb Conditions (1931-1955)**
    - Kurt Gödel (1931). "Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I." *Monatshefte für Mathematik und Physik*, 38, 173-198.
    - David Hilbert and Paul Bernays (1939). *Grundlagen der Mathematik*, Vol. II. Berlin: Springer.
    - Henry Gordon Rice (1953). "Classes of Recursively Enumerable Sets and Their Decision Problems." *Transactions of the American Mathematical Society*, 74(2), 358-366.
    - William Craig (1953). "On Axiomatizability Within a System." *Journal of Symbolic Logic*, 18(1), 30-32.
    - Martin H. Löb (1955). "Solution of a Problem of Leon Henkin." *Journal of Symbolic Logic*, 20(2), 115-118.
    - Used in `note/math/04-recursive-closure-and-incompleteness.md`, `note/math/06-computational-ecology-and-evolution.md`, `note/math/readme.md`, `note/open/complete-closure-roadmap.md`.
    - Establishes formal undecidability boundaries for universal `∀ B` self-modification verification.

12. **Empowerment (2005, 2014)**
    - Alexander S. Klyubin, Daniel Polani, and Chrystopher L. Nehaniv (2005). "Empowerment: A Universal Agent-Centric Measure of Control." *IEEE Congress on Evolutionary Computation (CEC 2005)*, Vol. 1, 128-135.
    - Christoph Salge, Cornelius Glackin, and Daniel Polani (2014). "Empowerment: An Introduction." In *Guided Self-Organization: Inception*, Springer, 67-114, arXiv:1310.1863.
    - Used in `readme.md`, `note/master-closure-ledger.md`, `code/evolve/self-improving-engine.ts`, `test/verify/self-improving-engine.ts`.
    - Realized as strictly discrete viability-filtered `n`-step reachable state count `|Reach_n(s)|` inside `Win(G_viable)`.

13. **Compositional Open Games (2018)**
    - Neil Ghani, Jules Hedges, Viktor Winschel, and Philipp Zahn (2018). "Compositional Game Theory." *Proceedings of the 33rd Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2018)*, 472-481, arXiv:1603.04641.
    - Used in `readme.md`, `note/master-closure-ledger.md`, `code/evolve/self-improving-engine.ts`, `test/verify/self-improving-engine.ts`.
    - Implements modular sequential and parallel composition of discrete multi-agent strategic games.

14. **Lewis Signaling Games and Rational Speech Acts (1969, 2016)**
    - David K. Lewis (1969). *Convention: A Philosophical Study*. Cambridge, MA: Harvard University Press.
    - Noah D. Goodman and Michael C. Frank (2016). "Pragmatic Language Interpretation as Probabilistic Inference." *Trends in Cognitive Sciences*, 20(11), 818-829.
    - Used in `note/universal-world-and-cognition.md`, `note/master-closure-ledger.md`, `code/agent/multimodal-and-emotion.ts`, `test/verify/multimodal-and-emotion.ts`.
    - Adapted to Tropical and Spohn integer costs (`DiscretePragmaticSignaler`) to derive scalar and contrastive pragmatic implicatures without floats.

15. **Level-`k` and Cognitive Hierarchy Theory of Mind (1995, 2004)**
    - Rosemarie Nagel (1995). "Unraveling in Guessing Games: An Experimental Study." *American Economic Review*, 85(5), 1313-1326.
    - Dale O. Stahl and Paul W. Wilson (1995). "On Players' Models of Other Players: Theory and Experimental Evidence." *Games and Economic Behavior*, 10(1), 218-254.
    - Colin F. Camerer, Teck-Hua Ho, and Juin-Kuan Chong (2004). "A Cognitive Hierarchy Model of Games." *Quarterly Journal of Economics*, 119(3), 861-898.
    - Used in `note/universal-world-and-cognition.md`, `code/agent/multimodal-and-emotion.ts` (`BoundedRankedToM`), `test/verify/multimodal-and-emotion.ts`.
    - Implements bounded Level-`0..2` Spohn-ranked opponent modeling on cyclic duels.

16. **Abstract Interpretation (1977)**
    - Patrick Cousot and Radhia Cousot (1977). "Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs by Construction or Approximation of Fixpoints." *POPL 1977*, 238-252.
    - Used in `code/vm/self-hosting-vm.ts`, `code/rust/src/vm.rs`.
    - Runs branch-sensitive and path-sensitive forward abstract interpretation over the 19-opcode bytecode CFG to certify reflective optimization passes.

---

## Graph Rewriting Synthesis and E-Graphs

1. **Adhesive Double-Pushout Graph Rewriting and Local Church-Rosser (1936-2006)**
   - Alonzo Church and J. Barkley Rosser (1936). "Some Properties of Conversion." *Transactions of the American Mathematical Society*, 39(3), 472-482.
   - Hartmut Ehrig, Michael Pfender, and Hans-Jürgen Schneider (1973). "Graph-Grammars: An Algebraic Approach." *FOCS 1973*, 167-180.
   - Stephen Lack and Paweł Sobociński (2005). "Adhesive and Quasiadhesive Categories." *RAIRO - Theoretical Informatics and Applications*, 39(3), 511-545.
   - Hartmut Ehrig, Karsten Ehrig, Ulrike Prange, and Gabriele Taentzer (2006). *Fundamentals of Algebraic Graph Transformation*. Berlin: Springer.
   - Used in `readme.md`, `code/graph/dpo-and-partial-order.ts`, `code/proof/Link/GraphAndPartialOrder.lean` (`dpo_independent_commutation`), `code/discover/multiscale-renormalization.ts`, `test/verify/dpo-and-partial-order.ts`.
   - Formalizes typed attributed graph states and local `L ← K → R` rewrite rules with dangling-edge gluing checks and Lean-proved Local Church-Rosser commutation.

2. **Structured Graph Cospans (2020)**
   - John C. Baez and Kenny Courser (2020). "Structured Cospans." *Theory and Applications of Categories*, 35(48), 1771-1822, arXiv:1911.04630.
   - Used in `code/graph/dpo-and-partial-order.ts`, `code/proof/Link/GraphAndPartialOrder.lean` (`cospan_composition_associative`), `code/discover/multiscale-renormalization.ts`, `test/verify/dpo-and-partial-order.ts`.
   - Composes open graph subproblems via exact pushout gluing along boundary interfaces, proved associative in Lean 4.

3. **Godefroid Sleep-Set Partial-Order Reduction (1996)**
   - Patrice Godefroid (1996). *Partial-Order Methods for the Verification of Concurrent Systems: An Approach to the State-Explosion Problem*. Lecture Notes in Computer Science 1032, Springer.
   - Used in `readme.md`, `code/graph/dpo-and-partial-order.ts`, `code/proof/Link/GraphAndPartialOrder.lean`, `test/verify/dpo-and-partial-order.ts`.
   - Prunes redundant interleavings of parallel-independent DPO rules using isomorphism-transported sleep keys.

4. **Weisfeiler-Leman `1`-WL Color Refinement (1968)**
   - Boris Weisfeiler and Andrei A. Leman (1968). "The Reduction of a Graph to Canonical Form and the Algebra Which Appears Therein." *Nauchno-Tekhnicheskaya Informatsiya*, Series 2, No. 9, 12-16.
   - Used in `code/graph/dpo-and-partial-order.ts`, `test/verify/dpo-and-partial-order.ts`.
   - Accelerates exact multigraph isomorphism checking, verified alongside the `C_6 ≠ C_3 + C_3` `1`-WL tie counterexample.

5. **Edmonds-Karp Max-Flow and Min-Cut (1956, 1972)**
   - Lester R. Ford Jr. and Delbert R. Fulkerson (1956). "Maximal Flow Through a Network." *Canadian Journal of Mathematics*, 8, 399-404.
   - Jack Edmonds and Richard M. Karp (1972). "Theoretical Improvements in Algorithmic Efficiency for Network Flow Problems." *Journal of the ACM*, 19(2), 248-264.
   - Used in `readme.md`, `note/master-closure-ledger.md`, `code/graph/dpo-and-partial-order.ts`, `test/verify/dpo-and-partial-order.ts`.
   - Discovers minimum vertex and edge separators decomposing monolithic graphs into structured cospan subproblems.

6. **Fiduccia-Mattheyses Graph Partitioning (1982)**
   - Charles M. Fiduccia and Robert M. Mattheyses (1982). "A Linear-Time Heuristic for Improving Network Partitions." *Proceedings of the 19th Design Automation Conference (DAC 1982)*, 175-181.
   - Used in `code/discover/multiscale-renormalization.ts`.
   - Refines candidate cospan module boundaries via deterministic greedy conductance-minimizing single-node moves.

7. **Plotkin Structural Anti-Unification (1970)**
   - Gordon D. Plotkin (1970). "A Note on Inductive Generalization." *Machine Intelligence*, 5, 153-163.
   - John C. Reynolds (1970). "Transformational Systems and the Algebraic Structure of Atomic Formulas." *Machine Intelligence*, 5, 135-151.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/07-how-intelligence-evolves-and-discovers.md`, `code/abstract/egraph-and-library.ts`, `code/recurse/benchmarks.ts`, `code/agent/link-agent.ts`, `code/science/ontology-and-skill-index.ts`, `test/verify/abstraction-and-recursion.ts`.
   - Computes least general generalizations (LGG) over `Expr` ASTs and specialized skills.

8. **Online Ski-Rental Problem (1988, 1994)**
   - Anna R. Karlin, Mark S. Manasse, Larry Rudolph, and Daniel D. Sleator (1988). "Competitive Snoopy Caching." *Algorithmica*, 3(1), 79-119.
   - Anna R. Karlin, Mark S. Manasse, Lyle A. McGeoch, and Susan Owicki (1994). "Competitive Randomized Algorithms for Nonuniform Problems." *Algorithmica*, 11(6), 542-571.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/05-open-mathematical-problems.md`, `note/math/06-computational-ecology-and-evolution.md`, `code/proof/Link/DiscreteAlgorithms.lean` (`deterministic_ski_rental_two_competitive`), `code/base/minimal-kernel.ts`, `code/abstract/egraph-and-library.ts`, `code/ecology/capability-ecology.ts`, `code/science/ontology-and-skill-index.ts`, `test/verify/capability-ecology.ts`, `test/verify/base-math-theorems.ts`.
   - Proved 2-competitive in Lean 4 to govern online macro promotion and eviction against discovery cost and corpus bloat tax.

9. **E-Graphs Congruence Closure and Equality Saturation (1980-2023)**
   - Greg Nelson and Derek C. Oppen (1980). "Fast Decision Procedures Based on Congruence Closure." *Journal of the ACM*, 27(2), 356-364.
   - Ross Tate, Michael Stepp, Zachary Tatlock, and Sorin Lerner (2009). "Equality Saturation: A New Approach to Optimization." *POPL 2009*, 264-276.
   - Max Willsey, Chandrakana Nandi, Yisu Remy Wang, Oliver Flatt, Zachary Tatlock, and Pavel Panchekha (2021). "egg: Fast and Extensible Equality Saturation." *POPL 2021* (*PACMPL* 5, Article 23), arXiv:2004.03082.
   - Yihong Zhang, Yisu Remy Wang, Oliver Flatt, David Cao, Philip Zucker, Eli Rosenthal, Zachary Tatlock, and Max Willsey (2023). "Better Together: Unifying Datalog and Equality Saturation." *PLDI 2023* (*PACMPL* 7, Article 125), arXiv:2304.04332.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/02-bicost-compression-and-shortcuts.md`, `note/math/05-open-mathematical-problems.md`, `code/proof/Link/DiscreteAlgorithms.lean` (`egraph_congruence_and_extraction_soundness`), `code/abstract/egraph-and-library.ts`, `code/evolve/self-improving-engine.ts`, `code/rust/src/engine.rs`, `view/link-webgpu-sim.html`, `test/verify/abstraction-and-recursion.ts`, `test/verify/self-improving-engine.ts`.
   - Implements bounded DAG-aware equality saturation and Union-Find congruence closure with Lean-proved soundness.

10. **Stitch Top-Down Library Learning and DreamCoder (2021, 2023)**
    - Kevin Ellis, Catherine Wong, Maxwell Nye, Mathias Sablé-Meyer, Lucas Morales, Luke Hewitt, Luc Cary, Armando Solar-Lezama, and Joshua B. Tenenbaum (2021). "DreamCoder: Bootstrapping Inductive Program Synthesis with Wake-Sleep Library Learning." *PLDI 2021*, 835-850, arXiv:2006.08381.
    - Matthew Bowers, Theo X. Olausson, Catherine Wong, Gabriel Grand, Joshua B. Tenenbaum, Kevin Ellis, and Armando Solar-Lezama (2023). "Top-Down Synthesis for Library Learning." *POPL 2023* (*PACMPL* 7, Article 41), arXiv:2211.16605.
    - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `code/evolve/self-improving-engine.ts`, `test/verify/self-improving-engine.ts`.
    - Implemented as pure-integer top-down lexical `let_bind` abstraction mining with capture-avoiding β-equivalence verification.

11. **POET Co-Evolution and Quality-Diversity MAP-Elites (2011, 2015, 2019)**
    - Joel Lehman and Kenneth O. Stanley (2011). "Abandoning Objectives: Evolution Through the Search for Novelty Alone." *Evolutionary Computation*, 19(2), 189-223.
    - Jean-Baptiste Mouret and Jeff Clune (2015). "Illuminating Search Spaces by Mapping Elites." arXiv:1504.04909.
    - Rui Wang, Joel Lehman, Jeff Clune, and Kenneth O. Stanley (2019). "Paired Open-Ended Trailblazer (POET): Endlessly Generating Increasingly Complex and Diverse Learning Environments and Their Solutions." *GECCO 2019*, arXiv:1901.01753.
    - Used in `note/math/00-minimal-kernel.md`, `code/recurse/protected-kernel.ts`, `code/ecology/capability-ecology.ts`, `test/verify/capability-ecology.ts`.
    - Adapted deterministically into `ProtectedKernel` problem generators and Bitmask Pareto stepping-stone archives (`W ≥ 2`).

12. **Vector Symbolic Architectures and Hyperdimensional Computing (1988, 1995, 2009)**
    - Pentti Kanerva (1988). *Sparse Distributed Memory*. Cambridge, MA: MIT Press.
    - Tony A. Plate (1995). "Holographic Reduced Representations." *IEEE Transactions on Neural Networks*, 6(3), 623-641.
    - Pentti Kanerva (2009). "Hyperdimensional Computing: An Introduction to Computing in Distributed Representation with High-Dimensional Random Vectors." *Cognitive Computation*, 1(2), 139-159.
    - Used in `code/memory/nine-system.ts` (`TernaryVsa`), `test/verify/world-model-and-memory.ts`.
    - Realized with strictly deterministic balanced-ternary integer vectors (`{-1, 0, +1}^D`) and exact majority bundling inside the Nine-System Witness Memory.

13. **Kuhn-Munkres Hungarian Assignment (1955, 1957)**
    - Harold W. Kuhn (1955). "The Hungarian Method for the Assignment Problem." *Naval Research Logistics Quarterly*, 2(1-2), 83-97.
    - James Munkres (1957). "Algorithms for the Assignment and Transportation Problems." *Journal of the SIAM*, 5(1), 32-38.
    - Used in `readme.md`, `note/master-closure-ledger.md`, `code/model/ranked-psr-and-atlas.ts`, `test/verify/ranked-psr-and-atlas.ts`.
    - Solves exact pure-`BigInt` minimum-cost bipartite matching for persistent multi-object tracking across sparse `SE(2)` change events.

14. **Smith Normal Form `𝔽₂` Elimination and Lyapunov Functions (1861, 1892)**
    - Henry John Stephen Smith (1861). "On Systems of Linear Indeterminate Equations and Congruences." *Philosophical Transactions of the Royal Society of London*, 151, 293-326.
    - Aleksandr M. Lyapunov (1892). *The General Problem of the Stability of Motion* (Kharkov, English translation Taylor & Francis, 1992).
    - Used in `readme.md`, `code/science/ontology-and-skill-index.ts`, `code/discover/multiscale-renormalization.ts`, `code/base/associative-memory.ts`, `code/memory/nine-system.ts`, `test/verify/ontology-and-skill-index.ts`, `test/verify/multiscale-renormalization.ts`.
    - Automates discovery of modular parity invariants (`mod p`), bitwise `k`-XOR laws (`𝔽₂` elimination), and monotone Lyapunov potentials compiled into `O(1)` unreachability pruners.

15. **Goldreich Local One-Way Predicates and Bent Functions (1976, 2000)**
    - Oscar S. Rothaus (1976). "On 'Bent' Functions." *Journal of Combinatorial Theory, Series A*, 20(3), 300-305.
    - Oded Goldreich (2000). "Candidate One-Way Functions Based on Expander Graphs." *Electronic Colloquium on Computational Complexity (ECCC)*, TR00-090 / IACR ePrint 2000/063.
    - Used in `code/discover/multiscale-renormalization.ts`, `test/verify/multiscale-renormalization.ts`.
    - Constructs the World 3 nonlinear hard-wall negative control demonstrating honest `ΔF_B ≥ 0` refusal when both low-order marginals and `𝔽₂` linear projections vanish.

16. **Renormalization Group Coarse-Graining (1966, 1971)**
    - Leo P. Kadanoff (1966). "Scaling Laws for Ising Models Near `T_c`." *Physics Physique Fizika*, 2(6), 263-272.
    - Kenneth G. Wilson (1971). "Renormalization Group and Critical Phenomena I & II." *Physical Review B*, 4(9), 3174-3205.
    - Used in `code/discover/multiscale-renormalization.ts`, `test/verify/multiscale-renormalization.ts`.
    - Inspires the discrete multi-scale cospan renormalization tower `Σ_0 → ... → Σ_k` with lossless pullback and lazy `k = 1` contradiction unpacking.

17. **Hindsight Relabeling and Temporal Options (1999, 2017)**
    - Richard S. Sutton, Doina Precup, and Satinder Singh (1999). "Between MDPs and Semi-MDPs: A Framework for Temporal Abstraction in Reinforcement Learning." *Artificial Intelligence*, 112(1-2), 181-211.
    - Marcin Andrychowicz, Filip Wolski, Alex Ray, Jonas Schneider, Rachel Fong, Peter Welinder, Bob McGrew, Josh Tobin, Pieter Abbeel, and Wojciech Zaremba (2017). "Hindsight Experience Replay." *NeurIPS 2017*, arXiv:1707.01495.
    - Used in `note/math/00-minimal-kernel.md`, `code/guide/tropical-rrtn-and-repair.ts`, `code/rust/src/tropical_rrtn.rs`.
    - Harvests deterministic hindsight shortest-path pairs to train `TropicalRrtn` weights and maps temporal Options to Move 2a Ski-Rental macro composition.

18. **Union-Find Hasse Transitive Reduction and CFG Dataflow Analysis (1964-1975)**
    - Bernard A. Galler and Michael J. Fischer (1964). "An Improved Equivalence Algorithm." *Communications of the ACM*, 7(5), 301-303.
    - Alfred V. Aho, Michael R. Garey, and Jeffrey D. Ullman (1972). "The Transitive Reduction of a Directed Graph." *SIAM Journal on Computing*, 1(2), 131-137.
    - Gary A. Kildall (1973). "A Unified Approach to Global Program Optimization." *POPL 1973*, 194-206.
    - Robert E. Tarjan (1975). "Efficiency of a Good But Not Linear Set Union Algorithm." *Journal of the ACM*, 22(2), 215-225.
    - Used in `code/abstract/egraph-and-library.ts`, `code/evolve/self-improving-engine.ts`, `code/graph/dpo-and-partial-order.ts`, `code/vm/self-hosting-vm.ts`, `code/rust/src/vm.rs`.
    - Powers E-Graph equivalence classes, minimal Hasse DAG extraction, and the five reflective bytecode optimization passes.

19. **Modern Hopfield Networks and Koopman Operator Theory (1931, 1982, 2021)**
    - Bernard O. Koopman (1931). "Hamiltonian Systems and Transformation in Hilbert Space." *Proceedings of the National Academy of Sciences*, 17(5), 315-318.
    - John J. Hopfield (1982). "Neural Networks and Physical Systems with Emergent Collective Computational Abilities." *Proceedings of the National Academy of Sciences*, 79(8), 2554-2558.
    - Hubert Ramsauer, Bernhard Schäfl, Johannes Lehner, Philipp Seidl, Michael Widrich, Thomas Adler, Lukas Gruber, Markus Holzleitner, Milena Pavlović, Geir Kjetil Sandve, Victor Greiff, David Kreil, Michael Kopp, Günter Klambauer, Johannes Brandstetter, and Sepp Hochreiter (2021). "Hopfield Networks Is All You Need." *ICLR 2021*, arXiv:2008.02217.
    - Used in `note/research/foundations-of-link.md`, `CHANGELOG.md`.
    - Explicitly segregated outside the pure-discrete base as optional continuous analytic comparison adapters contrasted against exact integer Lyapunov recall.

20. **FNV-1a and SHA-256 Deterministic Content Hashing (1991, 2015)**
    - Glenn Fowler, Landon Curt Noll, and Kiem-Phong Vo (1991/1994). *FNV-1a Non-Cryptographic Hash Algorithm*.
    - National Institute of Standards and Technology (2015). *Secure Hash Standard (SHS)*, FIPS PUB 180-4.
    - Used in `code/evolve/self-improving-engine.ts`, `code/rust/src/engine.rs`, `code/recurse/protected-kernel.ts`, `code/recurse/benchmarks.ts`, `code/agent/link-agent.ts`, `code/agent/simulation.ts`, `code/vm/self-hosting-vm.ts`, `code/discover/multiscale-renormalization.ts`.
    - Provides bit-exact content addressing for immutable artifact stores, rollback digests, and `F_train`/`F_eval` signature verification.

---

## Sensory Grounding Wavelets and Control

1. **CDF 5/3 Integer Lifting Wavelets (1988-1998)**
   - Didier Le Gall and Ali Tabatabai (1988). "Sub-Band Coding of Digital Images Using Symmetric Short Kernel Filters and Arithmetic Coding Techniques." *IEEE ICASSP 1988*, 761-764.
   - Albert Cohen, Ingrid Daubechies, and Jean-Christophe Feauveau (1992). "Biorthogonal Bases of Compactly Supported Wavelets." *Communications on Pure and Applied Mathematics*, 45(5), 485-560.
   - Wim Sweldens (1996). "The Lifting Scheme: A Custom-Design Construction of Biorthogonal Wavelets." *Applied and Computational Harmonic Analysis*, 3(2), 186-200 (and *SIAM Journal on Mathematical Analysis*, 29(2), 511-546, 1998).
   - A. Robert Calderbank, Ingrid Daubechies, Wim Sweldens, and Boon-Lock Yeo (1998). "Wavelet Transforms That Map Integers to Integers." *Applied and Computational Harmonic Analysis*, 5(3), 332-369 (standardized in JPEG 2000, ISO/IEC 15444-1).
   - Used in `readme.md`, `code/proof/Link/DiscreteJepaAndSignals.lean` (`lifting_53_exact_integer_invertible`), `code/sense/signal-and-lifting.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/sense/world-map-and-physics.ts`, `code/rust/src/sense.rs`, `test/verify/signal-and-lifting.ts`.
   - Provides bit-exact invertible `1`-D, `2`-D, and `d`-D pure-integer multi-scale signal lifting proved lossless in Lean 4.

2. **Non-Parametric Census Transform (1994)**
   - Ramin Zabih and John Woodfill (1994). "Non-Parametric Local Transforms for Computing Visual Correspondence." *Proceedings of the 3rd European Conference on Computer Vision (ECCV 1994)*, LNCS 801, 151-158.
   - Used in `code/proof/Link/DiscreteJepaAndSignals.lean` (`census_monotone_gain_invariance`), `code/sense/signal-and-lifting.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/rust/src/sense.rs`, `test/verify/signal-and-lifting.ts`.
   - Computes binary and ternary `d`-D ordinal neighborhood signatures proved invariant under arbitrary strictly increasing monotone intensity distortions.

3. **Average Magnitude Difference Function Pitch Estimation (1974)**
   - Myron Jay Ross, Harry L. Shaffer, A. Cohen, Richard L. Freudberg, and Harold J. Manley (1974). "Average Magnitude Difference Function Pitch Extractor." *IEEE Transactions on Acoustics, Speech, and Signal Processing*, ASSP-22(5), 353-362.
   - Used in `note/master-closure-ledger.md`, `code/sense/signal-and-lifting.ts`, `code/rust/src/sense.rs`, `test/verify/signal-and-lifting.ts`.
   - Recovers integer fundamental periods over harmonic `2T` traps without floating-point FFTs.

4. **Duplex ITD and ILD Localization (1907)**
   - Lord Rayleigh (John William Strutt) (1907). "On Our Perception of Sound Direction." *Philosophical Magazine*, Series 6, 13(74), 214-232.
   - Used in `code/sense/signal-and-lifting.ts`, `code/sense/world-map-and-physics.ts`, `code/rust/src/sense.rs`, `test/verify/signal-and-lifting.ts`.
   - Estimates cross-channel integer sample lag (ITD or stereo disparity) and `L_1` level ratio (ILD) via SAD and Census cross-matching.

5. **Joint Embedding Predictive Architecture (2022)**
   - Yann LeCun (2022). "A Path Towards Autonomous Machine Intelligence." Version 0.9.2, OpenReview (`BZ5a1r-kVsf`).
   - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `note/math/03-abstraction-bisimulation-and-rollout-bounds.md`, `note/math/05-open-mathematical-problems.md`, `code/proof/Link/DiscreteJepaAndSignals.lean`, `code/sense/discrete-tropical-jepa.ts`, `code/rust/src/sense.rs`, `test/verify/discrete-tropical-jepa.ts`.
   - Reconstructs JEPA/H-JEPA purely over integers using exact codebook dispersion anti-collapse certificates, directed `1`-Lipschitz Lawvere energy, Spohn-ranked cause branching, and lazy `k = 1` contradiction unpacking.

6. **SLAM Occupancy Grids and Consensus Egomotion (1981-2005)**
   - Martin A. Fischler and Robert C. Bolles (1981). "Random Sample Consensus: A Paradigm for Model Fitting with Applications to Image Analysis and Automated Cartography." *Communications of the ACM*, 24(6), 381-395.
   - Hans P. Moravec (1988). "Sensor Fusion in Certainty Grids for Mobile Robots." *AI Magazine*, 9(2), 61-74.
   - Alberto Elfes (1989). "Using Occupancy Grids for Mobile Robot Perception and Navigation." *IEEE Computer*, 22(6), 46-57.
   - Sebastian Thrun, Wolfram Burgard, and Dieter Fox (2005). *Probabilistic Robotics*. Cambridge, MA: MIT Press.
   - Used in `code/sense/world-map-and-physics.ts`, `code/rust/src/sense.rs`, `test/verify/world-map-and-physics.ts`.
   - Realized deterministically (zero PRNGs) via exhaustive pairwise consensus voting over the 24-element octahedral rotation group `SO(3)_oct × ℤ³`, clamped integer log-odds voxel grids, Spohn occlusion tracking, and `TropicalSkillIndex` place-portal loop closure.

7. **Viability Theory and Hybrid Dynamical Systems (1991, 1995)**
   - Jean-Pierre Aubin (1991). *Viability Theory*. Boston: Birkhäuser.
   - Rajeev Alur, Costas Courcoubetis, Nicolas Halbwachs, Thomas A. Henzinger, Pei-Hsin Ho, Xavier Nicollin, Alfredo Olivero, Joseph Sifakis, and Sergio Yovine (1995). "The Algorithmic Analysis of Hybrid Systems." *Theoretical Computer Science*, 138(1), 3-34.
   - Used in `note/math/00-minimal-kernel.md`, `note/universal-world-and-cognition.md`, `code/proof/Link/GameAndPolicy.lean` (`viability_gfp_soundness`), `code/base/minimal-kernel.ts`, `code/agent/multimodal-and-emotion.ts`, `code/sense/world-map-and-physics.ts`, `test/verify/world-map-and-physics.ts`.
   - Realizes discrete safety viability kernels `Win(G_viable)`, `O(1)` Tier-1 anytime viability shields, and exact discovery of piecewise smooth-plus-switching hybrid laws.

---

## Reversible Computing and Game Theory

1. **Bennett Reversible Computation and Pebbling Bounds (1973, 1989)**
   - Charles H. Bennett (1973). "Logical Reversibility of Computation." *IBM Journal of Research and Development*, 17(6), 525-532.
   - Charles H. Bennett (1989). "Time/Space Trade-Offs for Reversible Computation." *SIAM Journal on Computing*, 18(4), 766-776.
   - Used in `readme.md`, `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `note/math/readme.md`, `note/research/foundations-of-link.md`, `note/decision/0001-separation-from-vibe.md`, `code/proof/Link/ReversibleAssociative.lean`, `code/base/associative-memory.ts`, `test/verify/reversible-ternary-associative.ts`.
   - Formalizes exact order-3 clean-ancilla reversible ternary embeddings (`U_f³ = I`) in Lean 4 with Bennett pebbling overhead metered inside budget `B`.

2. **von Neumann Minimax Theorem and Nash Equilibrium (1928, 1950)**
   - John von Neumann (1928). "Zur Theorie der Gesellschaftsspiele." *Mathematische Annalen*, 100(1), 295-320.
   - John F. Nash (1950). "Equilibrium Points in `n`-Person Games." *Proceedings of the National Academy of Sciences*, 36(1), 48-49.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `code/proof/Link/GameAndPolicy.lean`, `code/agent/multimodal-and-emotion.ts`.
   - Proves the Adversarial Determinism Minimax Obstruction (`Ω(T)` regret against a simulating adversary in simultaneous saddle-free zero-sum games).

3. **Zermelo and Kuhn Perfect-Information Determinacy (1913, 1953)**
   - Ernst Zermelo (1913). "Über eine Anwendung der Mengenlehre auf die Theorie des Schachspiels." *Proceedings of the 5th International Congress of Mathematicians*, Vol. 2, 501-504.
   - Harold W. Kuhn (1953). "Extensive Games and the Problem of Information." *Contributions to the Theory of Games*, Vol. II, Annals of Mathematics Studies 28, Princeton University Press, 193-216.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `note/universal-world-and-cognition.md`.
   - Defines the exact positive boundary where strict determinism incurs zero minimax gap.

4. **Stackelberg Mixed-Commitment Games (1934, 2006)**
   - Heinrich von Stackelberg (1934). *Marktform und Gleichgewicht*. Vienna: Springer.
   - Vincent Conitzer and Tuomas Sandholm (2006). "Computing the Optimal Strategy to Commit to." *Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006)*, 375-384.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `note/universal-world-and-cognition.md`, `note/math/readme.md`.
   - Instantiates the `2 × 2` mixed-commitment separation (`3.5 − ε > 3`) as a non-zero-sum boundary of pure determinism.

5. **Canonical Strategic Counterexamples (1921, 1950)**
   - Émile Borel (1921). "La théorie du jeu et les équations intégrales à noyau symétrique." *Comptes Rendus de l'Académie des Sciences*, 173, 1304-1308 (Colonel Blotto).
   - Merrill Flood and Melvin Dresher (1950) and Albert W. Tucker (1950), Prisoner's Dilemma, alongside Matching Pennies.
   - Used in `note/math/00-minimal-kernel.md`, `note/math/04-recursive-closure-and-incompleteness.md`, `note/universal-world-and-cognition.md`, `code/proof/Link/GameAndPolicy.lean`, `code/agent/multimodal-and-emotion.ts`.
   - Tests exogenous-entropy boundaries, bilateral Individual Rationality, and stake-weighted trust.

---

## Classic Graphs and Procedural Benchmarks

`@cluesurf/link` contains zero external downloaded datasets. Every benchmark below is generated deterministically in code with zero PRNGs.

### Classic Mathematical Structures and Graphs

- **Towers of Hanoi** (Édouard Lucas, 1883): 3-disk and 4-disk opaque fuel-metered instances (`code/recurse/benchmarks.ts`, `code/agent/simulation.ts`, `test/verify/quasimetric-and-portfolio.ts`, `view/link-webgpu-sim.html`).
- **3-Bit Gray Code Spine** (Frank Gray, 1953, US Patent 2,632,058): 11-state constructive witness for strict three-distance separation `d_S < d_T < d_C` (`code/proof/Link/ProblemSpace.lean`, `code/base/problem-space.ts`, `test/verify/problem-space-three-distances.ts`).
- **Deterministic 3-Regular Cubic Expander Family** (`code/discover/multiscale-renormalization.ts`, `test/verify/multiscale-renormalization.ts`), via LCF notation and Generalized Petersen graphs `GP(m, k)` (H. S. M. Coxeter, 1950, and Mark E. Watkins, 1969):
  - Petersen graph `GP(5, 2)` (`n = 10`, Julius Petersen, 1898)
  - Franklin graph `LCF [5, -5]^6` (`n = 12`, Philip Franklin, 1934)
  - Heawood `(3, 6)`-cage `LCF [5, -5]^7` (`n = 14`, Percy John Heawood, 1890)
  - Möbius-Kantor graph `GP(8, 3)` (`n = 16`, August F. Möbius, 1828, and Seligmann Kantor, 1881)
  - Pappus graph `LCF [5, 7, -7, 7, -7, -5]^3` (`n = 18`)
  - Desargues graph `GP(10, 3)` (`n = 20`)
  - Nauru graph `GP(12, 5)` (`n = 24`, David Eppstein, 2007)
  - Coxeter graph (`n = 28`, W. T. Tutte, 1960, Norman Biggs, 1973, and H. S. M. Coxeter, 1983)
- **`1`-WL Counterexample Pair `C_6` vs `C_3 + C_3`**: verifies exact multigraph isomorphism beyond `1`-WL (`test/verify/dpo-and-partial-order.ts`).
- **Cayley Group Navigation Family**: `S_3`, dihedral `D_4`, `ℤ_11 × ℤ_11`, `ℤ_12 × ℤ_12`, and `D_4 × ℤ_12` (`code/recurse/benchmarks.ts`, `code/model/ranked-psr-and-atlas.ts`, `code/evolve/self-improving-engine.ts`).
- **Directed Cycles `C_n` and Paired 2-Cycles**: witnesses for `L_1` zero-curl blindness, `k · ⌊D⌋ ≥ n` flat tropical walls, and coinductive Moore refinement (`code/proof/Link/TropicalUniversality.lean`, `code/proof/Link/DiscreteAlgorithms.lean`, `test/verify/base-math-theorems.ts`, `test/verify/discrete-minimal-kernel.ts`).

### Procedural Multi-Domain Verification Suites

- **5-Family Opaque Benchmark Universe** (`code/recurse/benchmarks.ts`, `test/verify/abstraction-and-recursion.ts`): asymmetric topology routing, key-door cyclic worlds, Towers of Hanoi, equational rewriting, and Cayley group navigation.
- **Head-to-Head Multi-Domain Evolution Suite** (`code/agent/simulation.ts`, `test/verify/link-agent-simulation.ts`, `view/link-webgpu-sim.html`): `F_train = 20` vs `F_eval = 24` plus withheld Domain E (`A:CyclicKeyDoor`, `B:Hierarchical`, `C:Equational`, `D:PartialObs`, `E:WithheldTransfer`).
- **Hidden-Ontology and Latent-State CEGAR Worlds** (`code/base/autonomous-representation.ts`, `test/verify/cegar-autonomous-solver.ts`): permuted isomorphic twin grids, temporal latch, and bitwise XOR lock.
- **Partial-Observation and Viability Worlds** (`code/agent/multimodal-and-emotion.ts`, `test/verify/multimodal-and-emotion.ts`): Two-Curtain POMDP, `64 × 64` occluded `SE(2)` tracker, exogenous drift, and three safety-viability traps (Cliff-Edge Bridge, Consumable Key, Burning Room + Adjacent Pit).
- **Active PSR and Four-Chart Atlas Worlds** (`code/model/ranked-psr-and-atlas.ts`, `test/verify/ranked-psr-and-atlas.ts`): opaque combination lock, noisy aliased corridor, dihedral grid, and symmetric ring puzzle.
- **DPO and Cospan Worlds** (`code/graph/dpo-and-partial-order.ts`, `test/verify/dpo-and-partial-order.ts`): hourglass cospan separator and concurrent rewriting worlds.
- **Portal-RRTN and Buggy DAG Repair Suites** (`code/guide/tropical-rrtn-and-repair.ts`, `code/rust/src/tropical_rrtn.rs`, `code/vm/self-hosting-vm.ts`, `code/rust/src/vm.rs`, `test/verify/tropical-rrtn-and-repair.ts`, `test/verify/self-hosting-vm.ts`): U-trap mazes, `24 × 24` zero-shot scale transfer, `33 × 33` VM mazes, and multi-bug DAG repair.
- **Compounding Meta-Learner Suite** (`code/evolve/self-improving-engine.ts`, `test/verify/self-improving-engine.ts`): sealed `G0 → G3` five-domain progression with `do`-ablations.
- **Scientific Invariant and 1,024-Skill Retrieval Suites** (`code/science/ontology-and-skill-index.ts`, `test/verify/ontology-and-skill-index.ts`): three-vessel conservation, parity-locked bit flips, and regime-shift skill eviction.
- **Multi-Scale Renormalization 3-World Showdown** (`code/discover/multiscale-renormalization.ts`, `test/verify/multiscale-renormalization.ts`): 16-bit 4-scale hierarchy, 16-room hidden-fuse trap, 12-bit nonlinear Bent / Goldreich hard wall, 6-XOR controls, 40-skill anti-swamping flood, and frog-boiling decoys.
- **Modality-Agnostic Sensory Grounding Suites** (`code/sense/signal-and-lifting.ts`, `code/sense/discrete-tropical-jepa.ts`, `code/sense/world-map-and-physics.ts`, `code/rust/src/sense.rs`, `test/verify/signal-and-lifting.ts`, `test/verify/discrete-tropical-jepa.ts`, `test/verify/world-map-and-physics.ts`): multi-rate delayed channels, harmonic-trap AMDF signals, sparse causal levers in 98%–99% noise, `Physical3DAudiovisualWorld`, and non-spatial `AsynchronousTelemetryWorld`.
- **Large-Scale Stress Benchmarks** (`code/rust/src/engine.rs`, `note/rust-webgpu-engine.md`, `test/verify/discrete-minimal-kernel.ts`): `N = 100,000` / `E = 800,000` directed small-world sparse graph and `T = 250` adaptive holdout stress test.

---

## Formal Tooling and Standards

1. **Lean 4 Theorem Prover (`v4.35.0`)**
   - Leonardo de Moura and Sebastian Ullrich (2021). "The Lean 4 Theorem Prover and Programming Language." *Proceedings of the 28th International Conference on Automated Deduction (CADE 28)*, LNCS 12699, Springer, 625-635.
   - Used in `code/proof/` (16 modules, 85 headline theorems verified strictly over Lean 4 standard library with zero Mathlib, zero `Classical.choice`, zero `sorry`, and zero `native_decide`).

2. **Rust Programming Language (Edition 2021)**
   - The Rust Foundation. *The Rust Programming Language, Edition 2021*.
   - Used in `code/rust/` with empty `[dependencies]`, zero `unsafe`, and zero floating-point types.

3. **WebGPU and WGSL (W3C Standards)**
   - W3C GPU for the Web Working Group. *WebGPU Specification* and *WebGPU Shading Language (WGSL) Specification*.
   - Used in `code/rust/src/shaders.rs`, `view/link-webgpu-sim.html`, `note/rust-webgpu-engine.md`, `task/check-layers.ts`.

4. **TypeScript ECMAScript and Node.js**
   - Microsoft *TypeScript Language Specification*, ECMA-262 (`BigInt`, `#private` fields), and Node.js standard built-in modules (`node:assert/strict`, `node:crypto`, `node:fs`, `node:path`, `node:child_process`, `node:url`, `node:util`, `node:v8`).
   - Used in `code/**/*.ts`, `test/verify/*.ts`, `task/*.ts` with zero runtime npm dependencies.

5. **IEEE Std 754 Floating-Point Arithmetic (Explicitly Excluded Boundary)**
   - IEEE Std 754-2019 (revising IEEE Std 754-2008 and 754-1985), *IEEE Standard for Floating-Point Arithmetic*.
   - Referenced in `note/math/01-lawvere-problem-geometry.md`, `note/rust-webgpu-engine.md`, `task/check-layers.ts` as the source of non-associativity and cross-device drift excluded fail-closed from `@cluesurf/link`.

6. **HTML5 SVG and Citation File Format (CFF 1.2.0)**
   - WHATWG *HTML Living Standard*, W3C *SVG 1.1*, and Stephan Druskat et al. (2021), *Citation File Format (CFF) 1.2.0*, DOI: `10.5281/zenodo.5171937`.
   - Used in `CITATION.cff`, `LICENSE`, and `view/*.html`.

---

## Conceptual Background Literature

Foundational works informing the broader problem formulation and design trade-offs in `@cluesurf/link` without being directly implemented as named modules:

- Ray J. Solomonoff (1964). "A Formal Theory of Inductive Inference, Parts I & II." *Information and Control*, 7(1), 1-22 and 7(2), 224-254.
- Andrei N. Kolmogorov (1965). "Three Approaches to the Quantitative Definition of Information." *Problems of Information Transmission*, 1(1), 1-7.
- Rolf Landauer (1961). "Irreversibility and Heat Generation in the Computing Process." *IBM Journal of Research and Development*, 5(3), 183-191.
- Edward Fredkin and Tommaso Toffoli (1982). "Conservative Logic." *International Journal of Theoretical Physics*, 21(3-4), 219-253.
- Andrew Chi-Chih Yao (1977). "Probabilistic Computations: Toward a Unified Measure of Complexity." *FOCS 1977*, 222-227.
- Marcus Hutter (2002). "The Fastest and Shortest Algorithm for All Well-Defined Problems." *International Journal of Foundations of Computer Science*, 13(3), 431-443, arXiv:cs/0206022.
- Shane Legg and Marcus Hutter (2007). "Universal Intelligence: A Definition of Machine Intelligence." *Minds and Machines*, 17(4), 391-444, arXiv:0712.3329.
- François Chollet (2019). "On the Measure of Intelligence." arXiv:1911.01547.
- Cynthia Dwork, Vitaly Feldman, Moritz Hardt, Toniann Pitassi, Omer Reingold, and Aaron Roth (2015). "Generalization in Adaptive Data Analysis and Holdout Reuse." *NeurIPS 2015*, arXiv:1506.02629.
- Brendan Fong and David I. Spivak (2019). *An Invitation to Applied Category Theory: Seven Sketches in Compositionality*. Cambridge University Press, arXiv:1803.05316.
- Malte Helmert, Patrik Haslum, Jörg Hoffmann, and Raz Nissim (2014). "Merge-and-Shrink Abstraction: A Method for Generating Lower Bounds in Factored State Spaces." *Journal of the ACM*, 61(3), Article 16.
- Mohammed Alshiekh, Roderick Bloem, Rüdiger Ehlers, Bettina Könighofer, Scott Niekum, and Ufuk Topcu (2018). "Safe Reinforcement Learning via Shielding." *AAAI 2018*, arXiv:1708.08611.
- Jonas Peters, Dominik Janzing, and Bernhard Schölkopf (2017). *Elements of Causal Inference: Foundations and Learning Algorithms*. Cambridge, MA: MIT Press.
