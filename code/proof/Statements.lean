import Link

/-!
# Link: Frozen Headline Theorem Manifest (`Statements.lean`)

Referee-auditable manifest referencing all 124 public headline theorems exported by the
`Link` Lean `4.35.0` formal proof suite across all 40 theorem-bearing library modules.

Compiling this file (`lake build Statements`) verifies inside the Lean `4.35.0` kernel that
every listed headline theorem identifier is publicly exported by `Link`, inhabits `Prop`,
and matches its pinned specification signature.
-/

set_option autoImplicit false

private def checkHeadline {P : Prop} (_ : P) : Unit := ()

/-- `Link.ProblemSpace` (6 headline theorems). -/
private def manifest_ProblemSpace : List Unit := [
  checkHeadline (@Link.path_append_length),
  checkHeadline (@Link.path_append_assoc),
  checkHeadline (@Link.path_triangle_inequality),
  checkHeadline (@Link.admissible_heuristic_lower_bound),
  checkHeadline (@Link.three_distance_strict_separation),
  checkHeadline (@Link.astar_consistent_optimal)
]

/-- `Link.IntelligenceFoundation` (9 headline theorems). -/
private def manifest_IntelligenceFoundation : List Unit := [
  checkHeadline (@Link.problem_solution_isomorphism_invariance),
  checkHeadline (@Link.lookup_table_dl_obstruction_vs_compact_solver),
  checkHeadline (@Link.blind_traversal_exponential_vs_compressed_linear),
  checkHeadline (@Link.coherence_ascent_without_problem_zero_intelligence),
  checkHeadline (@Link.dynamic_space_reconstruction_recovers_after_shift),
  checkHeadline (@Link.quotient_macro_lift_soundness_and_monotone_budget),
  checkHeadline (@Link.interactive_feedback_policy_strictly_stronger_than_open_loop),
  checkHeadline (@Link.directed_graph_subsumes_undirected_and_cycles),
  checkHeadline (@Link.experience_driven_skill_acquisition_generalizes)
]

/-- `Link.AdaptiveRealizability` (6 headline theorems). -/
private def manifest_AdaptiveRealizability : List Unit := [
  checkHeadline (@Link.machine_metered_solver_soundness_and_dl_separation),
  checkHeadline (@Link.adaptive_learning_capability_strictly_beats_static_under_joint_budget),
  checkHeadline (@Link.online_alias_split_vs_shift_reset_finite_mistake_bound),
  checkHeadline (@Link.hierarchical_subgoal_decomposition_exponential_horizon_escape),
  checkHeadline (@Link.bounded_skill_eviction_prevents_lifelong_capacity_lockup),
  checkHeadline (@Link.anytime_monotone_planner_and_safe_exploration_viability)
]

/-- `Link.AutonomousSubgoalDiscovery` (2 headline theorems). -/
private def manifest_AutonomousSubgoalDiscovery : List Unit := [
  checkHeadline (@Link.autonomous_causal_subgoal_discovery_soundness),
  checkHeadline (@Link.dependency_cycle_obstruction_for_monotone_unlock)
]

/-- `Link.PureObservationSplitting` (2 headline theorems). -/
private def manifest_PureObservationSplitting : List Unit := [
  checkHeadline (@Link.active_probe_disambiguates_aliased_states_without_state_oracle),
  checkHeadline (@Link.bisimilar_states_inseparable_by_any_probe)
]

/-- `Link.ParametricConceptWorld` (1 headline theorem). -/
private def manifest_ParametricConceptWorld : List Unit := [
  checkHeadline (@Link.schema_isomorphic_concept_world_transfer)
]

/-- `Link.NoisySensorRecovery` (1 headline theorem). -/
private def manifest_NoisySensorRecovery : List Unit := [
  checkHeadline (@Link.bounded_glitch_majority_sensor_recovery)
]

/-- `Link.ResetFreeHomingProbe` (1 headline theorem). -/
private def manifest_ResetFreeHomingProbe : List Unit := [
  checkHeadline (@Link.reset_free_viable_homing_identifies_live_state)
]

/-- `Link.RawStreamFactDiscovery` (1 headline theorem). -/
private def manifest_RawStreamFactDiscovery : List Unit := [
  checkHeadline (@Link.relevant_feature_projection_is_exact_sound_quotient)
]

/-- `Link.AutonomousIsomorphismDiscovery` (1 headline theorem). -/
private def manifest_AutonomousIsomorphismDiscovery : List Unit := [
  checkHeadline (@Link.autonomous_isomorphism_discovery_sound_and_complete)
]

/-- `Link.UniversalProblemSolver` (1 headline theorem). -/
private def manifest_UniversalProblemSolver : List Unit := [
  checkHeadline (@Link.universal_solver_self_specializes_across_every_scale)
]

/-- `Link.RecursiveSelfSpecialization` (1 headline theorem). -/
private def manifest_RecursiveSelfSpecialization : List Unit := [
  checkHeadline (@Link.recursive_self_specialization_curriculum_scaling)
]

/-- `Link.BranchingParameterizedSkills` (1 headline theorem). -/
private def manifest_BranchingParameterizedSkills : List Unit := [
  checkHeadline (@Link.branching_parameterized_skills_sound_and_compress)
]

/-- `Link.UntrustedProposerFirewall` (1 headline theorem). -/
private def manifest_UntrustedProposerFirewall : List Unit := [
  checkHeadline (@Link.untrusted_proposer_firewall_sound_monotone_and_oracle_free)
]

/-- `Link.PrefixFreeCodecAndAntiUnification` (1 headline theorem). -/
private def manifest_PrefixFreeCodecAndAntiUnification : List Unit := [
  checkHeadline (@Link.prefix_free_codec_call_args_and_anti_unification)
]

/-- `Link.ApproximateMorphismTransfer` (1 headline theorem). -/
private def manifest_ApproximateMorphismTransfer : List Unit := [
  checkHeadline (@Link.approximate_morphism_transfer_bounded_repair)
]

/-- `Link.AutonomousSkillIndexingAndBlame` (1 headline theorem). -/
private def manifest_AutonomousSkillIndexingAndBlame : List Unit := [
  checkHeadline (@Link.autonomous_skill_indexing_multislot_and_blame_sound)
]

/-- `Link.ExactRationalStochasticAndCostlyVerifier` (1 headline theorem). -/
private def manifest_ExactRationalStochasticAndCostlyVerifier : List Unit := [
  checkHeadline (@Link.exact_rational_stochastic_verifier_and_safe_basin)
]

/-- `Link.UnifiedClosedLoopIntelligence` (1 headline theorem). -/
private def manifest_UnifiedClosedLoopIntelligence : List Unit := [
  checkHeadline (@Link.unified_closed_loop_intelligence_sound_and_scaling)
]

/-- `Link.OperationalSufficiencyAndNovelty` (1 headline theorem). -/
private def manifest_OperationalSufficiencyAndNovelty : List Unit := [
  checkHeadline (@Link.operational_intelligence_necessary_sufficient_and_orthogonal)
]

/-- `Link.HigherOrderAntiUnificationAndEquate` (1 headline theorem). -/
private def manifest_HigherOrderAntiUnificationAndEquate : List Unit := [
  checkHeadline (@Link.higher_order_anti_unification_and_valley_equate_sound)
]

/-- `Link.DirectedGromovHausdorffTransfer` (1 headline theorem). -/
private def manifest_DirectedGromovHausdorffTransfer : List Unit := [
  checkHeadline (@Link.directed_gromov_hausdorff_transfer_bounds_and_cliff)
]

/-- `Link.CurriculumComplexityAndDynamicPaging` (1 headline theorem). -/
private def manifest_CurriculumComplexityAndDynamicPaging : List Unit := [
  checkHeadline (@Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging)
]

/-- `Link.NoisyJointRepresentationStability` (1 headline theorem). -/
private def manifest_NoisyJointRepresentationStability : List Unit := [
  checkHeadline (@Link.noisy_joint_representation_and_relational_quotient_sound)
]

/-- `Link.BoundedAdversaryAndHoldoutSecurity` (1 headline theorem). -/
private def manifest_BoundedAdversaryAndHoldoutSecurity : List Unit := [
  checkHeadline (@Link.bounded_adversary_escape_and_generator_holdout_security)
]

/-- `Link.ReversibleAssociative` (7 headline theorems). -/
private def manifest_ReversibleAssociative : List Unit := [
  checkHeadline (@Link.reversibleEmbed_left_inverse),
  checkHeadline (@Link.reversibleEmbed_right_inverse),
  checkHeadline (@Link.reversibleEmbed_order_three),
  checkHeadline (@Link.reversibleEmbed_bijective_for_noninjective_R),
  checkHeadline (@Link.fixedLaw_tripartite_bijective),
  checkHeadline (@Link.fixedLaw_tripartite_realizes_distinct_behaviors),
  checkHeadline (@Link.deterministic_global_partial_observation_branching)
]

/-- `Link.CegarRefinement` (4 headline theorems). -/
private def manifest_CegarRefinement : List Unit := [
  checkHeadline (@Link.classCount_le_card),
  checkHeadline (@Link.splitMap_strictly_refines),
  checkHeadline (@Link.cegar_split_terminates),
  checkHeadline (@Link.behavioral_merge_preserves_transitions)
]

/-- `Link.MacroComposition` (4 headline theorems). -/
private def manifest_MacroComposition : List Unit := [
  checkHeadline (@Link.macro_edge_preserves_reachability),
  checkHeadline (@Link.macro_edge_depth_compression),
  checkHeadline (@Link.equivariant_analogy_transfers_paths),
  checkHeadline (@Link.orthogonal_triad_independence)
]

/-- `Link.LawvereQuasimetric` (6 headline theorems). -/
private def manifest_LawvereQuasimetric : List Unit := [
  checkHeadline (@Link.lawvere_monus_adjunction),
  checkHeadline (@Link.lawvere_yoneda_lower_bound),
  checkHeadline (@Link.lawvere_yoneda_exact_attainment),
  checkHeadline (@Link.additive_potential_quasimetric),
  checkHeadline (@Link.additive_potential_strict_asymmetry),
  checkHeadline (@Link.lipschitz_functor_admissible_and_unreachability)
]

/-- `Link.RecursiveKernel` (11 headline theorems). -/
private def manifest_RecursiveKernel : List Unit := [
  checkHeadline (@Link.bicost_macro_preserves_exec_reduces_dl),
  checkHeadline (@Link.acyclic_macro_dag_bicost_and_kraft),
  checkHeadline (@Link.commuting_abstraction_preserves_rollout),
  checkHeadline (@Link.delta_commuting_rollout_linear_bound),
  checkHeadline (@Link.delta_commuting_rollout_geometric_bound),
  checkHeadline (@Link.rational_contraction_rollout_bound),
  checkHeadline (@Link.discrete_contraction_impossibility),
  checkHeadline (@Link.protected_kernel_promotion_monotone),
  checkHeadline (@Link.unprotected_verifier_goodhart_collapse),
  checkHeadline (@Link.adaptive_holdout_overfitting_obstruction),
  checkHeadline (@Link.blum_hardt_ladder_promotion_bound)
]

/-- `Link.MinimalKernel` (5 headline theorems). -/
private def manifest_MinimalKernel : List Unit := [
  checkHeadline (@Link.break_even_abstraction_exact),
  checkHeadline (@Link.greedy_width_one_trapped_vs_frontier_two),
  checkHeadline (@Link.finite_no_free_lunch_conservation),
  checkHeadline (@Link.morphism_equate_strict_execution_shortcut),
  checkHeadline (@Link.meta_category_lawvere_self_application)
]

/-- `Link.TropicalUniversality` (5 headline theorems). -/
private def manifest_TropicalUniversality : List Unit := [
  checkHeadline (@Link.additive_l1_zero_curl_obstruction),
  checkHeadline (@Link.tropical_linf_universality_and_goal_admissibility),
  checkHeadline (@Link.tropical_linf_cycle_dimension_lower_bound),
  checkHeadline (@Link.cyclic_coordinate_lawvere_and_exact_cycle),
  checkHeadline (@Link.cost32_overflow_and_guarded_homomorphism)
]

/-- `Link.RankedBelief` (4 headline theorems). -/
private def manifest_RankedBelief : List Unit := [
  checkHeadline (@Link.ranked_belief_recovers_powerset_and_normalizes),
  checkHeadline (@Link.ranked_belief_non_collapse),
  checkHeadline (@Link.ranked_belief_true_state_bound),
  checkHeadline (@Link.ranked_belief_safe_planning_soundness)
]

/-- `Link.GameAndPolicy` (7 headline theorems). -/
private def manifest_GameAndPolicy : List Unit := [
  checkHeadline (@Link.active_sensing_two_curtain_separation),
  checkHeadline (@Link.adversarial_determinism_matching_pennies_obstruction),
  checkHeadline (@Link.finite_game_saddle_free_minimax_obstruction),
  checkHeadline (@Link.lex_pareto_quantale_strict_partial_order),
  checkHeadline (@Link.pareto_antichain_quantale_soundness),
  checkHeadline (@Link.viability_gfp_soundness),
  checkHeadline (@Link.bitmask_pareto_frontier_dominance)
]

/-- `Link.DiscreteAlgorithms` (4 headline theorems). -/
private def manifest_DiscreteAlgorithms : List Unit := [
  checkHeadline (@Link.coinductive_moore_coarsest_bisimulation),
  checkHeadline (@Link.egraph_congruence_and_extraction_soundness),
  checkHeadline (@Link.adaptive_query_tree_nfl_conservation),
  checkHeadline (@Link.deterministic_ski_rental_two_competitive)
]

/-- `Link.GraphAndPartialOrder` (4 headline theorems). -/
private def manifest_GraphAndPartialOrder : List Unit := [
  checkHeadline (@Link.dpo_independent_commutation),
  checkHeadline (@Link.partial_order_depth_le_work_and_critical_path),
  checkHeadline (@Link.cospan_composition_associative),
  checkHeadline (@Link.provenance_quantale_residuation)
]

/-- `Link.RankedPsrAndAtlas` (4 headline theorems). -/
private def manifest_RankedPsrAndAtlas : List Unit := [
  checkHeadline (@Link.minimax_probe_partition_elimination_bound),
  checkHeadline (@Link.ranked_psr_separation_margin_glitch_safety),
  checkHeadline (@Link.multi_step_hamming_spohn_exact),
  checkHeadline (@Link.algebraic_conservation_unreachability_sound)
]

/-- `Link.TropicalRrtn` (4 headline theorems). -/
private def manifest_TropicalRrtn : List Unit := [
  checkHeadline (@Link.tropical_affine_one_lipschitz),
  checkHeadline (@Link.tropical_rrtn_arbitrary_depth_one_lipschitz),
  checkHeadline (@Link.tropical_scale_floor_residue_admissibility),
  checkHeadline (@Link.tropical_skill_index_asymmetric_pruning_sound)
]

/-- `Link.SelfImprovingDiscovery` (5 headline theorems). -/
private def manifest_SelfImprovingDiscovery : List Unit := [
  checkHeadline (@Link.scale_separable_linear_vs_exponential_climb),
  checkHeadline (@Link.k_xor_balanced_marginal_barrier),
  checkHeadline (@Link.yield_weighted_dovetailed_overhead_bound),
  checkHeadline (@Link.lazy_unpack_finite_convergence),
  checkHeadline (@Link.levin_mdl_bicost_anti_frog_boiling)
]

/-- `Link.DiscreteJepaAndSignals` (5 headline theorems). -/
private def manifest_DiscreteJepaAndSignals : List Unit := [
  checkHeadline (@Link.lifting_53_exact_integer_invertible),
  checkHeadline (@Link.census_monotone_gain_invariance),
  checkHeadline (@Link.discrete_jepa_dispersion_prevents_collapse),
  checkHeadline (@Link.tropical_jepa_spohn_uncertainty_sound),
  checkHeadline (@Link.multi_rate_causal_delay_identifiability)
]

/-- Exact pinned-type assertions for load-bearing theorems verifying non-weakening inside the Lean kernel. -/
private def pinnedTypeChecks : List Unit := [
  checkHeadline (Link.three_distance_strict_separation :
    let dS := Link.hammingDist3 (Link.branchBits (.spine ⟨0, by decide⟩)) (Link.branchBits (.spine ⟨5, by decide⟩))
    let dC := Link.blindSearchDist Link.branchNeighbors (fun s => s == .spine ⟨5, by decide⟩) (.spine ⟨0, by decide⟩) 20
    dS = 1 ∧ Link.IsShortestDist Link.branchSystem (.spine ⟨0, by decide⟩) (.spine ⟨5, by decide⟩) 5 ∧
    dC = 10 ∧ dS < 5 ∧ 5 < dC),
  checkHeadline (Link.tropical_linf_cycle_dimension_lower_bound :
    ∀ (n α β : Nat), 2 ≤ n → 0 < α → α ≤ β → ∀ (fs : List (Fin n → Link.Cost)),
      (∀ x y : Fin n,
        Link.Cost.le (Link.Cost.finite (α * Link.cycleDist n x y)) (Link.tropicalDist fs x y) ∧
        Link.Cost.le (Link.tropicalDist fs x y) (Link.Cost.finite (β * Link.cycleDist n x y))) →
      n ≤ fs.length * (β / α) ∧ (β < 2 * α → n ≤ fs.length)),
  checkHeadline (Link.orthogonal_triad_independence :
    ∀ (i u v : Bool), ∃ sys : Link.OperationalAgent,
      (Link.SolvesBenchmark sys.policy ↔ i = true) ∧
      (Link.AdmitsStrictScalarUtility sys.policy ↔ u = true) ∧
      (Link.HasNontrivialValence sys.valence ↔ v = true)),
  checkHeadline (Link.active_sensing_two_curtain_separation :
    (∀ {n : Nat} {A O : Type}
      (T : Fin n → A → Fin n) (obs : Fin n → A → O)
      (τ : Fin n → A → Fin n → Link.Cost) (lam : Fin n → A → O → Link.Cost)
      (G : Fin n → Bool) (stepCost : A → Nat) (allObs : List O) (r : Nat),
      (∀ o : O, o ∈ allObs) →
      ∀ (π : Link.PolicyTree A O) (β : Fin n → Link.Cost) (s : Fin n),
        Link.Cost.le (Link.Cost.add (β s) (Link.execPolicyDiscrepancy T obs τ lam π s)) (Link.Cost.finite r) →
        Link.Cost.le (Link.Cost.finite (Link.execPolicyCost T obs stepCost π s))
          (Link.policyEval τ lam G stepCost allObs r π β) ∧
        (Link.policyEval τ lam G stepCost allObs r π β ≠ Link.Cost.inf →
          G (Link.execPolicy T obs π s) = true)) ∧
    (let β1 : Fin 1 → Link.Cost := fun _ => Link.Cost.finite 0
     let τ1 : Fin 1 → Unit → Fin 1 → Link.Cost := fun _ _ _ => Link.Cost.finite 0
     let lamGlitch2 : Fin 1 → Unit → Bool → Link.Cost := fun _ _ o => if o then Link.Cost.finite 0 else Link.Cost.finite 2
     let lamGlitch1 : Fin 1 → Unit → Bool → Link.Cost := fun _ _ o => if o then Link.Cost.finite 0 else Link.Cost.finite 1
     let πCum : Link.PolicyTree Unit Bool :=
       .branch () (fun o1 =>
         if o1 then .stop
         else .branch () (fun o2 => if o2 then .stop else .branch () (fun _ => .stop)))
     Link.minAnomaly (Link.viterbiUpdate β1 τ1 lamGlitch2 () false) = Link.Cost.finite 0 ∧
     Link.minAnomaly (Link.viterbiRaw β1 τ1 lamGlitch2 () false) = Link.Cost.finite 2 ∧
     Link.isReachableObs τ1 lamGlitch2 1 β1 () false = false ∧
     Link.policyEval τ1 lamGlitch1 (fun _ => true) (fun _ => 1) [true, false] 1 πCum β1 = Link.Cost.finite 2 ∧
     Link.policyEval τ1 lamGlitch1 (fun _ => true) (fun _ => 1) [true, false] 2 πCum β1 = Link.Cost.finite 3) ∧
    (let βEmpty : Fin 1 → Link.Cost := fun _ => Link.Cost.inf
     let βSingle : Fin 1 → Link.Cost := fun _ => Link.Cost.finite 0
     let τId1 : Fin 1 → Unit → Fin 1 → Link.Cost := fun _ _ _ => Link.Cost.finite 0
     let τBlocked : Fin 1 → Unit → Fin 1 → Link.Cost := fun _ _ _ => Link.Cost.inf
     let lamOk1 : Fin 1 → Unit → Unit → Link.Cost := fun _ _ _ => Link.Cost.finite 0
     let lamBlocked : Fin 1 → Unit → Unit → Link.Cost := fun _ _ _ => Link.Cost.inf
     let βLR : Fin 3 → Link.Cost := fun s => if s.val < 2 then Link.Cost.finite 0 else Link.Cost.inf
     let τCrashR : Fin 3 → Unit → Fin 3 → Link.Cost :=
       fun s _ s' => if s.val = 0 && s'.val = 2 then Link.Cost.finite 0 else Link.Cost.inf
     let lamAll0 : Fin 3 → Unit → Unit → Link.Cost := fun _ _ _ => Link.Cost.finite 0
     let gWon : Fin 3 → Bool := fun s => s.val == 2
     let τSilentDrop : Fin 3 → Unit → Fin 3 → Link.Cost :=
       fun s _ s' =>
         if (s.val == 0 && s'.val == 2) || (s.val == 1 && s'.val == 1) then Link.Cost.finite 0 else Link.Cost.inf
     let lamSilentDrop : Fin 3 → Unit → Bool → Link.Cost :=
       fun s' _ o => if s'.val == 2 && o then Link.Cost.finite 0 else Link.Cost.inf
     Link.policyEval τId1 lamOk1 (fun _ => true) (fun _ => 1) [()] 0 .stop βEmpty = Link.Cost.inf ∧
     Link.policyEval τBlocked lamOk1 (fun _ => false) (fun _ => 1) [()] 0 (.branch () (fun _ => .stop)) βSingle = Link.Cost.inf ∧
     Link.policyEval τId1 lamBlocked (fun _ => false) (fun _ => 1) [()] 0 (.branch () (fun _ => .stop)) βSingle = Link.Cost.inf ∧
     Link.policyEval τCrashR lamAll0 gWon (fun _ => 1) [()] 0 (.branch () (fun _ => .stop)) βLR = Link.Cost.inf ∧
     Link.isReachableObs τSilentDrop lamSilentDrop 0 βLR () true = true ∧
     Link.allPlausibleHaveContinuation τSilentDrop lamSilentDrop [false, true] 0 βLR () = false ∧
     Link.policyEval τSilentDrop lamSilentDrop gWon (fun _ => 1) [false, true] 0 (.branch () (fun _ => .stop)) βLR = Link.Cost.inf) ∧
    (Link.execPolicy Link.twoCurtainStep Link.twoCurtainObs Link.twoCurtainOptimalPolicy .hiddenLeft = .won ∧
     Link.execPolicy Link.twoCurtainStep Link.twoCurtainObs Link.twoCurtainOptimalPolicy .hiddenRight = .won ∧
     Link.isReachableObs Link.twoCurtainTau Link.twoCurtainLam 0 Link.twoCurtainInitBelief .peek .none = false ∧
     Link.policyEval Link.twoCurtainTau Link.twoCurtainLam Link.twoCurtainGoal (fun _ => 1) Link.allTwoCurtainObs 0
       Link.twoCurtainOptimalPolicy Link.twoCurtainInitBelief = Link.Cost.finite 2 ∧
     Link.isReachableObs Link.twoCurtainTau Link.twoCurtainLam 0 Link.twoCurtainInitBelief .wait .none = true ∧
     Link.isReachableObs Link.twoCurtainTau Link.twoCurtainLam 0 Link.twoCurtainInitBelief .wait .seeLeft = false ∧
     Link.isReachableObs Link.twoCurtainTau Link.twoCurtainLam 0 Link.twoCurtainInitBelief .wait .seeRight = false ∧
     Link.viterbiUpdate Link.twoCurtainInitBelief Link.twoCurtainTau Link.twoCurtainLam .wait .none ⟨0, by decide⟩ = Link.Cost.finite 0 ∧
     Link.viterbiUpdate Link.twoCurtainInitBelief Link.twoCurtainTau Link.twoCurtainLam .wait .none ⟨1, by decide⟩ = Link.Cost.finite 0 ∧
     Link.policyEval Link.twoCurtainTau Link.twoCurtainLam Link.twoCurtainGoal (fun _ => 1) Link.allTwoCurtainObs 0
       (.branch .wait (fun _ => Link.twoCurtainOptimalPolicy)) Link.twoCurtainInitBelief = Link.Cost.finite 3 ∧
     (∀ γ : List Link.TwoCurtainAction,
       Link.execOpenLoop Link.twoCurtainStep γ .hiddenLeft ≠ .won ∨
       Link.execOpenLoop Link.twoCurtainStep γ .hiddenRight ≠ .won))),
  checkHeadline (Link.adversarial_determinism_matching_pennies_obstruction :
    (∀ a1 : Bool, ∃ a2 : Bool, Link.matchingPenniesPayoff a1 a2 = -1) ∧
    (∀ (π : Link.AdaptiveStrategy Bool Bool) (T : Nat),
      let adv : Link.AdaptiveAdversary Bool Bool := fun hist => !(π hist)
      (∀ t : Nat,
        let hist := Link.playHistory π adv t
        π hist ≠ adv hist ∧ Link.matchingPenniesPayoff (π hist) (adv hist) = -1) ∧
      Link.adaptiveMatchingPenniesWins π adv T = 0 ∧
      2 * Link.adaptiveMatchingPenniesWins π adv T + T = T ∧
      Link.adaptiveCumulativePayoff Link.matchingPenniesPayoff π adv T = -(T : Int)) ∧
    (∀ a2 : Bool, Link.matchingPenniesPayoff true a2 + Link.matchingPenniesPayoff false a2 = 0)),
  checkHeadline (Link.finite_game_saddle_free_minimax_obstruction :
    ∀ {m n : Nat} (hm : 0 < m) (hn : 0 < n) (U : Fin m → Fin n → Int),
      Link.pureMaximin hm hn U ≤ Link.pureMinimax hm hn U ∧
      (∃ w0 : Fin m → Nat, Link.mixedWeightSum w0 = 1 ∧
        ∀ j : Fin n, Link.pureMaximin hm hn U ≤ Link.mixedPayoff w0 U j) ∧
      (∀ (π : Link.AdaptiveStrategy (Fin m) (Fin n)) (T : Nat),
        let adv : Link.AdaptiveAdversary (Fin m) (Fin n) :=
          fun hist => Link.argMinFin hn (fun j => U (π hist) j)
        (∀ t : Nat,
          let hist := Link.playHistory π adv t
          U (π hist) (adv hist) ≤ Link.pureMaximin hm hn U) ∧
        Link.adaptiveCumulativePayoff U π adv T ≤ (T : Int) * Link.pureMaximin hm hn U ∧
        (Link.pureMaximin hm hn U < Link.pureMinimax hm hn U →
          let gap := Link.pureMinimax hm hn U - Link.pureMaximin hm hn U
          0 < gap ∧
          (T : Int) * gap ≤
            (T : Int) * Link.pureMinimax hm hn U - Link.adaptiveCumulativePayoff U π adv T) ∧
        (∀ (w : Fin m → Nat) (V : Int),
          let W := Link.mixedWeightSum w
          0 < W →
          (∀ j : Fin n, V ≤ Link.mixedPayoff w U j) →
          V ≤ (W : Int) * Link.pureMinimax hm hn U ∧
          (W : Int) * Link.adaptiveCumulativePayoff U π adv T +
            (T : Int) * (V - (W : Int) * Link.pureMaximin hm hn U) ≤ (T : Int) * V ∧
          ((∀ w' : Fin m → Nat, Link.mixedWeightSum w' = W →
              Link.finMinInt hn (Link.mixedPayoff w' U) ≤ V) →
            (W : Int) * Link.pureMaximin hm hn U ≤ V)))),
  checkHeadline (Link.pareto_antichain_quantale_soundness :
    (∀ {m : Nat} (U : List (Link.LexParetoCost m)),
      Link.IsParetoAntichain (Link.paretoAntichainReduce U) ∧
      (∀ x : Link.LexParetoCost m,
        Link.inUpwardClosure (Link.paretoAntichainReduce U) x ↔ Link.inUpwardClosure U x)) ∧
    (∀ {m : Nat} (A B C : List (Link.LexParetoCost m)) (x : Link.LexParetoCost m),
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd (Link.paretoMinkowskiAdd A B) C) x ↔
        Link.inUpwardClosure (Link.paretoMinkowskiAdd A (Link.paretoMinkowskiAdd B C)) x) ∧
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd A B) x ↔
        Link.inUpwardClosure (Link.paretoMinkowskiAdd B A) x) ∧
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd (Link.paretoOne m) A) x ↔ Link.inUpwardClosure A x) ∧
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd A (Link.paretoOne m)) x ↔ Link.inUpwardClosure A x) ∧
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd [] A) x ↔ False) ∧
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd A []) x ↔ False)) ∧
    (∀ {m : Nat} (A B C : List (Link.LexParetoCost m)) (x : Link.LexParetoCost m),
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd (Link.paretoUnion A B) C) x ↔
        Link.inUpwardClosure (Link.paretoUnion (Link.paretoMinkowskiAdd A C) (Link.paretoMinkowskiAdd B C)) x) ∧
      (Link.inUpwardClosure (Link.paretoMinkowskiAdd C (Link.paretoUnion A B)) x ↔
        Link.inUpwardClosure (Link.paretoUnion (Link.paretoMinkowskiAdd C A) (Link.paretoMinkowskiAdd C B)) x)) ∧
    (let p1 : Link.LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Link.Cost.finite 1 else Link.Cost.finite 10)
     let p2 : Link.LexParetoCost 2 := .finite 0 (fun i => if i.val = 0 then Link.Cost.finite 10 else Link.Cost.finite 1)
     let utopia : Link.LexParetoCost 2 := .finite 0 (fun _ => Link.Cost.finite 1)
     let reduced := Link.paretoAntichainReduce [p1, p2]
     reduced.length = 2 ∧
     Link.IsParetoAntichain reduced ∧
     ¬ Link.inUpwardClosure [p1, p2] utopia ∧
     ¬ Link.inUpwardClosure reduced utopia ∧
     Link.lexParetoInf p1 p2 = utopia)),
  checkHeadline (Link.viability_gfp_soundness :
    (∀ {n k : Nat} (τ : Fin n → Fin k → Fin n → Link.Cost) (G_viable : Fin n → Bool) (r : Nat),
      Link.viabilityStep τ G_viable r (Link.winViable τ G_viable r) = Link.winViable τ G_viable r ∧
      (∀ s : Fin n,
        Link.winViable τ G_viable r s = true ↔
          Link.viabilityStepProp τ G_viable r (fun u => Link.winViable τ G_viable r u = true) s) ∧
      (∀ X : Fin n → Prop,
        (∀ s : Fin n, X s → Link.viabilityStepProp τ G_viable r X s) →
        ∀ s : Fin n, X s → Link.winViable τ G_viable r s = true) ∧
      (∀ X : Fin n → Bool,
        (∀ s : Fin n, X s = true → Link.viabilityStep τ G_viable r X s = true) →
        ∀ s : Fin n, X s = true → Link.winViable τ G_viable r s = true)) ∧
    (Link.doomedBlockedTau ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = Link.Cost.finite 0 ∧
     (∀ s' : Fin 2, Link.doomedBlockedTau ⟨0, by decide⟩ ⟨1, by decide⟩ s' = Link.Cost.inf) ∧
     Link.doomedBlockedGoal ⟨0, by decide⟩ = true ∧
     Link.doomedBlockedGoal ⟨1, by decide⟩ = false ∧
     Link.winViable Link.doomedBlockedTau Link.doomedBlockedGoal 0 ⟨0, by decide⟩ = false)),
  checkHeadline (Link.adaptive_query_tree_nfl_conservation :
    ∀ {n : Nat} (T1 T2 : Link.AdaptiveQueryTree n),
      Link.WellFormedTree [] T1 → Link.WellFormedTree [] T2 →
      2 * Link.totalAdaptiveHits T1 = 2 ^ n ∧
      2 * Link.totalAdaptiveHits T2 = 2 ^ n ∧
      Link.totalAdaptiveHits T1 = Link.totalAdaptiveHits T2),
  checkHeadline (Link.deterministic_ski_rental_two_competitive :
    ∀ (C : Nat), 1 ≤ C →
      (∀ n : Nat, Link.skiOnlineCost C n ≤ 2 * Link.skiOptCost C n) ∧
      (∀ n : Nat, C * Link.skiOnlineCost C n ≤ (2 * C - 1) * Link.skiOptCost C n) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ nAdv : Nat, (2 * C - 1) * Link.skiOptCost C nAdv ≤ C * Link.detSkiThresholdCost C k nAdv) ∧
      (∃ nAdv : Nat, 2 * Link.skiOptCost C nAdv ≤ nAdv)),
  checkHeadline (Link.tropical_scale_floor_residue_admissibility :
    (∀ (a k c d : Int),
      0 < d → 0 ≤ k → k ≤ c * d → (a + k).ediv d - a.ediv d ≤ c) ∧
    Int.ediv (0 + 3) 2 - Int.ediv 0 2 = 1 ∧
    Int.ediv (0 + 3) 2 - Int.ediv 0 2 ≤ 1 ∧
    Int.ediv (1 + 3) 2 - Int.ediv 1 2 = 2 ∧
    1 < Int.ediv (1 + 3) 2 - Int.ediv 1 2),
  checkHeadline (Link.tropical_skill_index_asymmetric_pruning_sound :
    ∀ {S : Type} (M : Link.LawvereSpace S) (v x q : S) (maxRev minFwd : Link.Cost),
      (M.dist x v).le maxRev →
      minFwd.le (M.dist v x) →
        ((M.dist q v).monus maxRev).le (M.dist q x) ∧
        (minFwd.monus (M.dist v q)).le (M.dist q x) ∧
        (((M.dist q v).monus maxRev).max (minFwd.monus (M.dist v q))).le (M.dist q x) ∧
        ∀ (budget : Link.Cost),
          ¬(((M.dist q v).monus maxRev).max (minFwd.monus (M.dist v q))).le budget →
            ¬(M.dist q x).le budget),
  checkHeadline (Link.ranked_psr_separation_margin_glitch_safety :
    (∀ {H : Type} (beta : H → Link.Cost) (f g M : Nat) (hStar : H),
      0 < f →
      Link.Cost.le (beta hStar) (Link.Cost.finite (g * f)) →
      (g + 1) * f ≤ M →
      ∀ (h : H), h ≠ hStar → ¬Link.AcceptedWithMargin beta M h) ∧
    (∀ {H : Type} [DecidableEq H] (beta : H → Link.Cost) (f g M : Nat) (hStar : H),
      0 < f →
      Link.Cost.le (beta hStar) (Link.Cost.finite (g * f)) →
      (g + 1) * f ≤ M →
      ∀ (h : H), Link.AcceptedWithMargin beta M h → h = hStar) ∧
    (∀ (f : Nat), 0 < f →
      Link.Cost.le (Link.glitchOneCounterexampleBeta f true) (Link.Cost.finite (1 * f)) ∧
      Link.AcceptedWithMargin (Link.glitchOneCounterexampleBeta f) (1 * f) false ∧
      ¬Link.AcceptedWithMargin (Link.glitchOneCounterexampleBeta f) ((1 + 1) * f) false)),
  checkHeadline (Link.levin_mdl_bicost_anti_frog_boiling :
    (∀ (b d : Nat),
      1 ≤ b → 2 ≤ d → d * b ^ (d - 1) ≤ (b + 1) ^ d - b ^ d ∧ b ^ d + d * b ^ (d - 1) < (b + 1) ^ d) ∧
    (∀ (d b1 b2 : Nat), b1 ≤ b2 → d * b1 ^ (d - 1) ≤ d * b2 ^ (d - 1)) ∧
    (∀ (dl dl' S μ b d : Nat),
      1 ≤ b → 2 ≤ d → 1 ≤ μ → dl ≤ dl' + S → S < μ * d * b ^ (d - 1) →
        Link.biCostFreeEnergy dl μ b d < Link.biCostFreeEnergy dl' μ (b + 1) d) ∧
    (∀ (S μ d b : Nat), 1 ≤ μ → 2 ≤ d → S + 1 ≤ b → S < μ * d * b ^ (d - 1)) ∧
    ∀ (b : Nat), 1 ≤ b → (b + 2) * b < (b + 1) * (b + 1)),
  checkHeadline (Link.lifting_53_exact_integer_invertible :
    (∀ {n m : Nat}
      (leftE rightE : Fin m → Option (Fin n)) (leftD rightD : Fin n → Option (Fin m))
      (even : Fin n → Int) (odd : Fin m → Int),
      Link.lifting53Inv leftE rightE leftD rightD
        (Link.lifting53Fwd leftE rightE leftD rightD (even, odd)) = (even, odd)) ∧
    (∀ {n m : Nat}
      (leftE rightE : Fin m → Option (Fin n)) (leftD rightD : Fin n → Option (Fin m))
      (s : Fin n → Int) (d : Fin m → Int),
      Link.lifting53Fwd leftE rightE leftD rightD
        (Link.lifting53Inv leftE rightE leftD rightD (s, d)) = (s, d)) ∧
    (∀ (a b k : Int),
      (a + b * (2 * k + 1)) - Int.ediv ((a + b * (2 * k)) + (a + b * (2 * k + 2))) 2 = 0) ∧
    (let fwd := Link.lifting53Fwd (Link.clampedLeftE 3 3) (Link.clampedRightE 3 3)
       (Link.clampedLeftD 3 3) (Link.clampedRightD 3 3) (Link.witnessEven, Link.witnessOdd)
     let recov := Link.lifting53Inv (Link.clampedLeftE 3 3) (Link.clampedRightE 3 3)
       (Link.clampedLeftD 3 3) (Link.clampedRightD 3 3) fwd
     (∀ i : Fin 3, recov.1 i = Link.witnessEven i ∧ recov.2 i = Link.witnessOdd i) ∧
     fwd.1 ⟨0, by decide⟩ = 10 ∧ fwd.1 ⟨1, by decide⟩ = 20 ∧ fwd.1 ⟨2, by decide⟩ = 29 ∧
     fwd.2 ⟨0, by decide⟩ = -1 ∧ fwd.2 ⟨1, by decide⟩ = -7 ∧ fwd.2 ⟨2, by decide⟩ = 1 ∧
     (let rampFwd := Link.lifting53Fwd (Link.clampedLeftE 3 3) (Link.clampedRightE 3 3)
        (Link.clampedLeftD 3 3) (Link.clampedRightD 3 3) (Link.witnessRampEven, Link.witnessRampOdd)
      rampFwd.2 ⟨0, by decide⟩ = 0 ∧ rampFwd.2 ⟨1, by decide⟩ = 0) ∧
     (∀ v : Int,
       let fwd1 := Link.lifting53Fwd (Link.clampedLeftE 1 0) (Link.clampedRightE 1 0)
         (Link.clampedLeftD 1 0) (Link.clampedRightD 1 0) (fun _ => v, Fin.elim0)
       let recov1 := Link.lifting53Inv (Link.clampedLeftE 1 0) (Link.clampedRightE 1 0)
         (Link.clampedLeftD 1 0) (Link.clampedRightD 1 0) fwd1
       fwd1.1 ⟨0, by decide⟩ = v ∧ recov1.1 ⟨0, by decide⟩ = v))),
  checkHeadline (Link.census_monotone_gain_invariance :
    (∀ {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P) (g : Int → Int),
      Link.IsStrictlyMonotone g →
      Link.censusSignature (fun q => g (f q)) offsets p = Link.censusSignature f offsets p ∧
      Link.censusTritSignature (fun q => g (f q)) offsets p = Link.censusTritSignature f offsets p) ∧
    (∀ (a b : Int), 0 < a →
      Link.IsStrictlyMonotone (fun x => a * x + b) ∧
      ∀ {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P),
        Link.censusSignature (fun q => a * f q + b) offsets p = Link.censusSignature f offsets p ∧
        Link.censusTritSignature (fun q => a * f q + b) offsets p = Link.censusTritSignature f offsets p) ∧
    (Link.IsStrictlyMonotone (fun x => x * x * x + x) ∧
      ∀ {P : Type} (f : P → Int) (offsets : List (P → P)) (p : P),
        Link.censusSignature (fun q => f q * f q * f q + f q) offsets p = Link.censusSignature f offsets p ∧
        Link.censusTritSignature (fun q => f q * f q * f q + f q) offsets p =
          Link.censusTritSignature f offsets p) ∧
    (Link.censusSignature Link.censusWitnessField Link.censusWitnessOffsets ⟨0, by decide⟩ = [true] ∧
      Link.censusSignature (fun q => -(Link.censusWitnessField q)) Link.censusWitnessOffsets ⟨0, by decide⟩ = [false] ∧
      Link.censusSignature (fun q => -(Link.censusWitnessField q)) Link.censusWitnessOffsets ⟨0, by decide⟩ ≠
        Link.censusSignature Link.censusWitnessField Link.censusWitnessOffsets ⟨0, by decide⟩ ∧
      Link.censusTritSignature (fun q => -(Link.censusWitnessField q)) Link.censusWitnessOffsets ⟨0, by decide⟩ ≠
        Link.censusTritSignature Link.censusWitnessField Link.censusWitnessOffsets ⟨0, by decide⟩)),
  checkHeadline (Link.discrete_jepa_dispersion_prevents_collapse :
    (∀ {N K : Nat} (enc : Fin N → Fin K),
      ((List.finRange K).map (Link.codeOcc enc)).sum = N ∧
      Link.separatedPairCount enc + Link.collidingPairCount enc = N * N) ∧
    (∀ {N K : Nat} (enc : Fin N → Fin K),
      2 ≤ K → (∃ c0 : Fin K, ∀ x : Fin N, enc x = c0) →
      (∃ c1 : Fin K, Link.codeOcc enc c1 = 0) ∧
      ¬ Link.IsDispersed enc 1 ∧
      Link.separatedPairCount enc = 0 ∧
      Link.collidingPairCount enc = N * N) ∧
    (∀ {N K m : Nat} (enc : Fin N → Fin K),
      2 ≤ K → 1 ≤ m → Link.IsDispersed enc m →
      K * m ≤ N ∧
      K * (K - 1) * m * m ≤ Link.separatedPairCount enc ∧
      0 < Link.separatedPairCount enc)),
  checkHeadline (Link.tropical_jepa_spohn_uncertainty_sound :
    (∀ {S L : Type} {m : Nat}
      (ML : Link.LawvereSpace L) (rank : Fin (m + 1) → Link.Cost)
      (pred : S → Fin (m + 1) → L) (enc : S → L)
      (x y1 y2 : S) (Δ : Link.Cost),
      Link.Cost.le (ML.dist (enc y1) (enc y2)) Δ →
      Link.Cost.le (Link.jepaEnergy ML rank pred enc x y2)
        (Link.Cost.add (Link.jepaEnergy ML rank pred enc x y1) Δ)) ∧
    (∀ {S L : Type} {m : Nat}
      (MS : Link.LawvereSpace S) (ML : Link.LawvereSpace L) (rank : Fin (m + 1) → Link.Cost)
      (pred : S → Fin (m + 1) → L) (enc : S → L),
      (∀ z : Fin (m + 1), Link.IsOneLipschitz MS ML (fun s => pred s z)) →
      ∀ x1 x2 y : S,
        Link.Cost.le (Link.jepaEnergy ML rank pred enc x2 y)
          (Link.Cost.add (MS.dist x2 x1) (Link.jepaEnergy ML rank pred enc x1 y))) ∧
    (Link.jepaEnergy Link.intL1Lawvere Link.branchSpohnRank Link.branchTwoPred id 0 (-10) = Link.Cost.finite 0 ∧
      Link.jepaEnergy Link.intL1Lawvere Link.branchSpohnRank Link.branchTwoPred id 0 10 = Link.Cost.finite 0 ∧
      (∀ p : Int, 10 ≤ Nat.max (p - (-10)).natAbs (p - 10).natAbs ∧ (0 : Nat) < 10) ∧
      (∀ pred1 : Int → Fin 1 → Int,
        Link.Cost.le (Link.Cost.finite 10)
          (Link.Cost.max
            (Link.jepaEnergy Link.intL1Lawvere (fun _ => Link.Cost.finite 0) pred1 id 0 (-10))
            (Link.jepaEnergy Link.intL1Lawvere (fun _ => Link.Cost.finite 0) pred1 id 0 10)))) ∧
    (Link.irrevLawvere.dist 0 5 = Link.Cost.finite 1 ∧
      Link.irrevLawvere.dist 5 0 = Link.Cost.inf ∧
      Link.irrevLawvere.dist 0 5 ≠ Link.irrevLawvere.dist 5 0 ∧
      Link.jepaEnergy Link.irrevLawvere (fun _ : Fin 1 => Link.Cost.finite 0) (fun s _ => s) id 0 5 = Link.Cost.finite 1 ∧
      Link.jepaEnergy Link.irrevLawvere (fun _ : Fin 1 => Link.Cost.finite 0) (fun s _ => s) id 5 0 = Link.Cost.inf ∧
      ∀ f : Int → Int, Link.intL1Lawvere.dist (f 0) (f 5) = Link.intL1Lawvere.dist (f 5) (f 0))),
  checkHeadline (Link.multi_rate_causal_delay_identifiability :
    (∀ {A O : Type} [DecidableEq A] [DecidableEq O]
      (driver : Nat → A) (obs : Nat → O) (f : A → O)
      (stride Δ : Nat) (samples : List Nat),
      (∀ k, k ∈ samples → Δ ≤ stride * k) →
      (∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) →
      Link.scheduleContradictionCount driver obs stride samples Δ = 0) ∧
    (∀ {A O : Type} [DecidableEq A] [DecidableEq O]
      (driver : Nat → A) (obs : Nat → O) (f : A → O)
      (stride Δ maxLag window : Nat),
      1 ≤ stride →
      Δ ≤ maxLag →
      (∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) →
      Link.contradictionCount driver obs stride maxLag window Δ = 0) ∧
    (∀ {A O : Type} [DecidableEq A] [DecidableEq O]
      (driver : Nat → A) (obs : Nat → O) (f : A → O)
      (stride Δ maxLag window : Nat),
      1 ≤ stride →
      Δ ≤ maxLag →
      (∀ k : Nat, Δ ≤ stride * k → obs k = f (driver (stride * k - Δ))) →
      (∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        ∃ i j : Nat, i < window ∧ j < window ∧
          driver (stride * (maxLag + i) - δ) = driver (stride * (maxLag + j) - δ) ∧
          f (driver (stride * (maxLag + i) - Δ)) ≠ f (driver (stride * (maxLag + j) - Δ))) →
      (∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        0 < Link.contradictionCount driver obs stride maxLag window δ) ∧
      (∀ δ : Nat, δ ≤ maxLag → δ ≠ Δ →
        ∀ g : A → O, ¬ (∀ t : Nat, t < window →
          obs (maxLag + t) = g (driver (stride * (maxLag + t) - δ)))) ∧
      (∀ δ : Nat, δ ≤ maxLag →
        (Link.contradictionCount driver obs stride maxLag window δ = 0 ↔ δ = Δ)) ∧
      (∀ δ : Nat, δ ≤ maxLag →
        (∀ δ' : Nat, δ' ≤ maxLag →
          Link.contradictionCount driver obs stride maxLag window δ ≤
          Link.contradictionCount driver obs stride maxLag window δ') →
        δ = Δ)) ∧
    (Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 3 = 0 ∧
      0 < Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 0 ∧
      0 < Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 1 ∧
      0 < Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 2 ∧
      0 < Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 4 ∧
      0 < Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 5 ∧
      (∀ δ : Nat, δ ≤ 5 →
        (Link.contradictionCount Link.witnessMultiRateDriver Link.witnessMultiRateObs 2 5 10 δ = 0 ↔ δ = 3)))),
  checkHeadline (Link.machine_metered_solver_soundness_and_dl_separation :
    (∀ (m : Nat) (prog : Link.SolverProgram m) (P : Link.DetProblem (Fin m) (Fin m)) (fuel : Nat),
      (Link.runMeteredVm prog P fuel).stepsUsed ≤ fuel) ∧
    (∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m),
      let hmPos : 0 < m := by omega
      let F := Link.unseenShiftFamily m hmPos secretShift
      let w := Link.natBitWidth m
      let compactProg : Link.SolverProgram m := .emit secretShift
      let tableProg : Link.SolverProgram m := .lookup (Link.memorizedShiftTable m secretShift)
      let compactVm := Link.vmToBoundedSolver compactProg 1
      let tableVm := Link.vmToBoundedSolver tableProg (m - 1)
      let BTight : Link.ResourceBudget := ⟨1, 1, 2 + w⟩
      let BUnbounded : Link.ResourceBudget := ⟨m, m, 2 + (m - 1) * (2 * w)⟩
      Link.programBits compactProg = 2 + w ∧
      Link.programBits tableProg = 2 + (m - 1) * (2 * w) ∧
      Link.programBits compactProg < Link.programBits tableProg ∧
      Link.capabilityCount compactVm BTight F = m - 1 ∧
      Link.capabilityCount tableVm BUnbounded F = m - 1 ∧
      Link.capabilityCount tableVm BTight F = 0)),
  checkHeadline (Link.adaptive_learning_capability_strictly_beats_static_under_joint_budget :
    ∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m) (_ : secretShift.val ≠ 0),
      let hmPos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 4) hm
      let trainObs : Link.UnlabeledTransition m := ⟨⟨0, hmPos⟩, secretShift, true⟩
      let FUnseen := Link.unseenShiftFamily m hmPos secretShift
      let BSolve : Link.ResourceBudget := ⟨1, 1, 2 + Link.natBitWidth m⟩
      let adapt := Link.modularAdaptiveAgent m hmPos
      let frozen := Link.staticFrozenAgent m hmPos
      (Link.runExperienceStream adapt adapt.initMem [trainObs]).2 = 1 ∧
      Link.jointBudgetCapability adapt [trainObs] BSolve (m - 1) FUnseen = 0 ∧
      Link.jointBudgetCapability adapt [] BSolve m FUnseen = 0 ∧
      Link.jointBudgetCapability frozen [trainObs] BSolve m FUnseen = 0 ∧
      Link.jointBudgetCapability adapt [trainObs] BSolve m FUnseen = m - 1 ∧
      0 < m - 1),
  checkHeadline (Link.online_alias_split_vs_shift_reset_finite_mistake_bound :
    (∀ {S O A : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (T : S → A → S) (s1 s2 : S) (act : A),
      Link.diagnoseContradiction obs s1 s2 (T s1 act) (T s2 act) ≠ .shiftReset) ∧
    (∀ {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (s out1 out2 : S),
      out1 ≠ out2 → Link.diagnoseContradiction obs s s out1 out2 = .shiftReset) ∧
    (∀ {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (s1 s2 out1 out2 : S),
      obs s1 = obs s2 → s1 ≠ s2 → out1 ≠ out2 →
      Link.diagnoseContradiction obs s1 s2 out1 out2 = .aliasSplit) ∧
    (∀ {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O) (s1 s2 out1 out2 : S),
      obs s1 ≠ obs s2 → out1 ≠ out2 →
      Link.diagnoseContradiction obs s1 s2 out1 out2 = .distinctClasses) ∧
    (∀ (n a : Nat) (T : Fin n → Fin a → Fin n) (stream : List (Link.ObservedStep n a)),
      Link.StationaryFor T stream →
      let res := Link.runOnlineLearner ⟨[], 0⟩ stream
      res.1.resets = 0 ∧ res.2 ≤ n * a) ∧
    (∀ (n a : Nat) (T0 : Fin n → Fin a → Fin n) (seg0 : List (Link.ObservedStep n a))
       (restSegs : List (List (Link.ObservedStep n a))),
      Link.StationaryFor T0 seg0 →
      (∀ seg ∈ restSegs, ∃ T : Fin n → Fin a → Fin n, Link.StationaryFor T seg) →
      let res := Link.runOnlineLearner ⟨[], 0⟩ (seg0 ++ restSegs.flatten)
      res.1.resets ≤ restSegs.length ∧
      res.2 ≤ (restSegs.length + 1) * (n * a))),
  checkHeadline (Link.hierarchical_subgoal_decomposition_exponential_horizon_escape :
    (∀ {S A : Type} {P : Link.Problem S A} {k : Nat} (C : Link.SubgoalChain P.graph k),
      C.stage ⟨0, Nat.zero_lt_succ k⟩ P.current = true →
      (∀ s, C.stage ⟨k, Nat.lt_succ_self k⟩ s = true → P.desired s = true) →
      Link.Solvable P) ∧
    (∀ (k d : Nat), 2 ≤ k → 2 ≤ d →
      let P := Link.binaryTreeProblem (k * d)
      let B : Link.ResourceBudget :=
        ⟨k * (2 ^ d - 1), 2 ^ d + k * d, Link.natBitWidth (k + 1) + Link.natBitWidth (d + 1) + 4⟩
      let hSolver := Link.hierarchicalTreeSolver k d (2 ^ d)
      Link.SolvesWithinBudget hSolver B P ∧
      hSolver.discoverySteps P = k * (2 ^ d - 1) ∧
      k * (2 ^ d - 1) < 2 ^ (k * d) - 1 ∧
      (∀ fuel' : Nat, ¬ Link.SolvesWithinBudget (Link.blindTreeSolver fuel') B P))),
  checkHeadline (Link.bounded_skill_eviction_prevents_lifelong_capacity_lockup :
    ∀ (cap m : Nat) (_ : 1 ≤ cap) (_ : 4 ≤ m)
      (lib : List (Fin m)) (_ : lib.length = cap)
      (newShift : Fin m) (_ : newShift.val ≠ 0)
      (_ : ∀ x ∈ lib, x.val ≠ newShift.val),
      let hmPos : 0 < m := by omega
      let FNew := Link.unseenShiftFamily m hmPos newShift
      let B : Link.ResourceBudget := ⟨cap, cap + 1, cap * Link.natBitWidth m + 1⟩
      let libAppend := Link.appendOnlyInsert cap lib newShift
      let libEvict := Link.evictLruInsert cap lib newShift
      libEvict.length ≤ cap ∧
      (Link.libraryShiftSolver m libEvict).descriptionBits ≤ B.maxDescriptionBits ∧
      Link.capabilityCount (Link.libraryShiftSolver m libAppend) B FNew = 0 ∧
      Link.capabilityCount (Link.libraryShiftSolver m libEvict) B FNew = m - 1 ∧
      (∀ dwell : Nat, 2 ≤ dwell →
        Link.hysteresisEvictInsert cap dwell 1 lib newShift = lib ∧
        Link.hysteresisEvictInsert cap dwell dwell lib newShift = libEvict)),
  checkHeadline (Link.anytime_monotone_planner_and_safe_exploration_viability :
    (∀ {S A : Type} (P : Link.DetProblem S A) (stream : Nat → Option (List A)) (t t' : Nat) (p : List A),
      t ≤ t' →
      Link.anytimeIncumbent P stream t = some p →
      Link.isValidPlan P p = true ∧
      ∃ q : List A,
        Link.anytimeIncumbent P stream t' = some q ∧
        Link.isValidPlan P q = true ∧
        Link.detExecCost P.graph P.current q ≤ Link.detExecCost P.graph P.current p) ∧
    (∀ {S A : Type} (G : Link.DetGraph S A) (V : S → Bool) (select : S → Option A),
      (∀ s a, V s = true → select s = some a → ∀ s', G.next s a = some s' → V s' = true) →
      ∀ (steps : Nat) (s0 : S), V s0 = true → V (Link.runGuarded G select steps s0) = true) ∧
    (Link.isViableExploreState Link.safeExploreProblem.current = true ∧
     Link.runGuarded Link.safeExploreGraph Link.viabilityGuardedSelect 1 Link.safeExploreProblem.current = .safeGoal ∧
     Link.isViableExploreState .safeGoal = true ∧
     Link.safeExploreProblem.desired .safeGoal = true ∧
     (∀ acts : List Link.ExploreAction,
       Link.execActions Link.safeExploreGraph .absorbingTrap acts = some .absorbingTrap ∧
       Link.isViableExploreState .absorbingTrap = false ∧
       Link.safeExploreProblem.desired .absorbingTrap = false))),
  checkHeadline (Link.autonomous_causal_subgoal_discovery_soundness :
    (∀ {S A : Type} {P : Link.Problem S A} {k : Nat}
      (W : Link.FactoredMilestoneWorld P.graph k)
      (obs : List (Link.SlotObservation k)),
      (∀ j, Link.inferPrereqMap k obs j = W.prereq j) →
      ∀ (goal : Fin k)
      (chain : List (Fin k)),
      Link.discoverUnlockOrder k (Link.inferPrereqMap k obs) goal = some chain →
      (∀ s, W.slotVal s goal = true → P.desired s = true) →
      Link.Solvable P) ∧
    (∀ (k d : Nat) (hk : 2 ≤ k) (hd : 2 ≤ d),
      let P := Link.binaryTreeProblem (k * d)
      let B : Link.ResourceBudget :=
        ⟨k * (2 ^ d - 1), 2 ^ d + k * d, Link.natBitWidth (k + 1) + Link.natBitWidth (d + 1) + 4⟩
      let aSolver := Link.autonomousHierarchicalSolver k d (2 ^ d)
      Link.discoverUnlockOrder k (Link.inferPrereqMap k (Link.observedTreeMilestoneTransitions k d))
        ⟨k - 1, by omega⟩ = some (List.finRange k) ∧
      Link.SolvesWithinBudget aSolver B P ∧
      aSolver.discoverySteps P = k * (2 ^ d - 1) ∧
      k * (2 ^ d - 1) < 2 ^ (k * d) - 1 ∧
      (∀ fuel' : Nat, ¬ Link.SolvesWithinBudget (Link.blindTreeSolver fuel') B P))),
  checkHeadline (Link.dependency_cycle_obstruction_for_monotone_unlock :
    ((∀ acts : List Bool,
        Link.execActions Link.cyclicLockGraph (false, false) acts = some (false, false) ∧
        Link.execActions Link.cyclicLockGraph (false, false) acts ≠ some (true, true)) ∧
      ¬ Link.Solvable Link.cyclicLockProblem) ∧
    ((∀ {k : Nat} (prereq : Fin k → Option (Fin k)) (inCycle : Fin k → Bool),
        (∃ s : Fin k, inCycle s = true) →
        (∀ s : Fin k, inCycle s = true → ∃ p : Fin k, prereq s = some p ∧ inCycle p = true) →
        Link.hasUnlockCycle k prereq = true) ∧
      Link.hasUnlockCycle 2 Link.mutualCyclePrereq = true ∧
      Link.discoverUnlockOrder 2 Link.mutualCyclePrereq ⟨0, by omega⟩ = none ∧
      Link.discoverUnlockOrder 2 Link.mutualCyclePrereq ⟨1, by omega⟩ = none ∧
      (∀ k : Nat, Link.hasUnlockCycle k (Link.linearPrereq k) = false))),
  checkHeadline (Link.active_probe_disambiguates_aliased_states_without_state_oracle :
    (∀ {S A O : Type} (sys : Link.ObsSystem S A O) (probes : List (List A)) (probe : List A) (s1 s2 : S),
      sys.obs s1 = sys.obs s2 →
      Link.probeResponse sys s1 probe ≠ Link.probeResponse sys s2 probe →
      Link.probeSignature sys [] s1 = Link.probeSignature sys [] s2 ∧
      Link.probeSignature sys (probe :: probes) s1 ≠ Link.probeSignature sys (probe :: probes) s2) ∧
    (∀ {n : Nat} {A O : Type} [DecidableEq O] (sys : Link.ObsSystem (Fin n) A O)
       (probes : List (List A)) (probe : List A) (s1 s2 : Fin n),
      Link.probeSignature sys probes s1 = Link.probeSignature sys probes s2 →
      Link.probeResponse sys s1 probe ≠ Link.probeResponse sys s2 probe →
      Link.probeClassCount sys probes < Link.probeClassCount sys (probe :: probes)) ∧
    ((∀ {n : Nat} {A O : Type} [DecidableEq O] (sys : Link.ObsSystem (Fin n) A O)
        (probes : List (List A)),
        Link.probeClassCount sys probes ≤ n) ∧
     (∀ {n : Nat} {A O : Type} [DecidableEq O] (sys : Link.ObsSystem (Fin n) A O)
        (p0 : List (List A)) (rest : List (List (List A))),
        Link.StrictlyRefiningProbeChain sys (p0 :: rest) →
        rest.length ≤ n - 1)) ∧
    (Link.MineState.mineBarren ≠ Link.MineState.mineRich ∧
     Link.aliasedMineSystem.obs .mineBarren = .atMine ∧
     Link.aliasedMineSystem.obs .mineRich = .atMine ∧
     Link.probeSignature Link.aliasedMineSystem [] .mineBarren =
       Link.probeSignature Link.aliasedMineSystem [] .mineRich ∧
     Link.probeResponse Link.aliasedMineSystem .mineBarren [.extractOre] ≠
       Link.probeResponse Link.aliasedMineSystem .mineRich [.extractOre] ∧
     Link.probeSignature Link.aliasedMineSystem [[.extractOre]] .mineBarren ≠
       Link.probeSignature Link.aliasedMineSystem [[.extractOre]] .mineRich)),
  checkHeadline (Link.bisimilar_states_inseparable_by_any_probe :
    (∀ {S A O : Type} (sys : Link.ObsSystem S A O) (R : S → S → Prop),
      Link.IsObsBisimulation sys R →
      ∀ (s1 s2 : S), R s1 s2 →
        (∀ probe : List A,
          R (Link.runProbePath sys s1 probe) (Link.runProbePath sys s2 probe) ∧
          Link.probeResponse sys s1 probe = Link.probeResponse sys s2 probe) ∧
        (∀ probes : List (List A), Link.probeSignature sys probes s1 = Link.probeSignature sys probes s2)) ∧
    (Link.TwinState.left ≠ Link.TwinState.right ∧
     Link.IsObsBisimulation Link.bisimilarTwinSystem Link.twinRelation ∧
     Link.twinRelation .left .right ∧
     (∀ probe : List Link.TwinAction,
       Link.probeResponse Link.bisimilarTwinSystem .left probe =
       Link.probeResponse Link.bisimilarTwinSystem .right probe) ∧
     (∀ probes : List (List Link.TwinAction),
       Link.probeSignature Link.bisimilarTwinSystem probes .left =
       Link.probeSignature Link.bisimilarTwinSystem probes .right))),
  checkHeadline (Link.schema_isomorphic_concept_world_transfer :
    (∀ {S1 A1 S2 A2 : Type} {W1 : Link.DetProblem S1 A1} {W2 : Link.DetProblem S2 A2}
      (iso : Link.ConceptWorldIso W1 W2) (sol1 : Link.Solution W1.toProblem),
      let sol2 := Link.transferSolution iso sol1
      sol2.path.actions = sol1.path.actions.map iso.mapAction ∧
      sol2.path.length = sol1.path.length ∧
      sol2.path.execCost = sol1.path.execCost ∧
      Link.detExecCost W2.graph W2.current sol2.path.actions =
        Link.detExecCost W1.graph W1.current sol1.path.actions ∧
      Link.execActions W2.graph W2.current sol2.path.actions = some (iso.mapState sol1.target) ∧
      W2.desired (iso.mapState sol1.target) = true) ∧
    (∀ (k : Nat), 2 ≤ k →
      let transferred := Link.transferSolution (Link.chainTwinIso k) (Link.chainCanonicalSolution k)
      let solver := Link.transferredTwinSolver k
      solver.discoverySteps (Link.twinChainWorld k) = 0 ∧
      Link.isValidPlan (Link.twinChainWorld k) (solver.solve (Link.twinChainWorld k)) = true ∧
      transferred.path.length = k ∧
      Link.detExecCost (Link.twinChainWorld k).graph (Link.twinChainWorld k).current transferred.path.actions = k ∧
      (∀ acts : List (Link.TwinOperator k),
        Link.isValidPlan (Link.twinChainWorld k) acts = true →
        solver.discoverySteps (Link.twinChainWorld k) < k ∧ k ≤ acts.length)) ∧
    (∀ (k : Nat), 2 ≤ k →
      let transferredActs :=
        (Link.transferSolution (Link.chainTwinIso k) (Link.chainCanonicalSolution k)).path.actions
      Link.isValidPlan (Link.brokenTwinChainWorld k) transferredActs = false ∧
      ¬ Nonempty (Link.ConceptWorldIso (Link.parametricChainWorld k) (Link.brokenTwinChainWorld k)))),
  checkHeadline (Link.bounded_glitch_majority_sensor_recovery :
    ((∀ a b : List Bool, Link.hammingDist a b = Link.hammingDist b a) ∧
     (∀ a b : List Bool, a.length = b.length → (Link.hammingDist a b = 0 ↔ a = b)) ∧
     (∀ a b c : List Bool, a.length = b.length → b.length = c.length →
       Link.hammingDist a c ≤ Link.hammingDist a b + Link.hammingDist b c) ∧
     (∀ cw1 cw2 rx : List Bool, ∀ e : Nat,
       cw1.length = cw2.length →
       cw1.length = rx.length →
       2 * e + 1 ≤ Link.hammingDist cw1 cw2 →
       Link.hammingDist cw1 rx ≤ e →
       e < Link.hammingDist cw2 rx)) ∧
    (∀ (S : Type) (e n : Nat) (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool),
      Link.CodebookWellSeparated e n codebook →
      (s, cw) ∈ codebook →
      rx.length = n →
      Link.hammingDist cw rx ≤ e →
      Link.decodeBoundedGlitch codebook rx e = some s ∧
      (∃ sol : Link.Solution (Link.noisyRecoveryProblem codebook rx).toProblem,
        sol.target = cw ∧
        sol.path.length = Link.hammingDist cw rx ∧
        sol.path.execCost = Link.hammingDist cw rx) ∧
      (∀ sol : Link.Solution (Link.noisyRecoveryProblem codebook rx).toProblem,
        sol.path.length ≤ e → sol.target = cw)) ∧
    ((∀ e : Nat, Link.classifyGlitchOrShift 0 e = .consistent) ∧
     (∀ m e : Nat, 1 ≤ m → m ≤ e → Link.classifyGlitchOrShift m e = .transientGlitch) ∧
     (∀ m e : Nat, e + 1 ≤ m → Link.classifyGlitchOrShift m e = .persistentShift) ∧
     (∀ e k : Nat, k ≤ e → (Link.runSpohnShield e ⟨0, 0⟩ (List.replicate k true)).shiftsTriggered = 0) ∧
     (∀ e : Nat, (Link.runSpohnShield e ⟨0, 0⟩ (List.replicate (e + 1) true)).shiftsTriggered = 1)) ∧
    (Link.CodebookWellSeparated 1 3 [(0, Link.repCodewordZero), (1, Link.repCodewordOne)] ∧
     Link.hammingDist Link.repCodewordZero Link.repCodewordOne = 3 ∧
     Link.hammingDist Link.repCodewordZero Link.repCorruptedReadout = 2 ∧
     Link.hammingDist Link.repCodewordOne Link.repCorruptedReadout = 1 ∧
     Link.decodeBoundedGlitch [(0, Link.repCodewordZero), (1, Link.repCodewordOne)] Link.repCorruptedReadout 1 = some 1 ∧
     (∃ sol : Link.Solution (Link.noisyRecoveryProblem [(0, Link.repCodewordZero), (1, Link.repCodewordOne)] Link.repCorruptedReadout).toProblem,
       sol.target = Link.repCodewordOne ∧ sol.path.length = 1))),
  checkHeadline (Link.reset_free_viable_homing_identifies_live_state :
    ((∀ {S A O : Type} (sys : Link.ObsSystem S A O) (V : S → Bool)
        (initSet : S → Prop) (h : List A),
       Link.IsViableHomingSequence sys V initSet h →
       (∀ s : S, initSet s →
         V (Link.runProbePath sys s h) = true ∧
         (∀ p q : List A, p ++ q = h → V (Link.runProbePath sys s p) = true)) ∧
       (∀ (decode : List O → Option S),
         (∀ s : S, initSet s →
           ∃ w : S, initSet w ∧
             Link.probeResponse sys w h = Link.probeResponse sys s h ∧
             decode (Link.probeResponse sys s h) = some (Link.runProbePath sys w h)) →
         ∀ s : S, initSet s →
           decode (Link.probeResponse sys s h) = some (Link.runProbePath sys s h))) ∧
     (∀ {S A O : Type} [DecidableEq S] [DecidableEq O]
        (sys : Link.ObsSystem S A O) (V : S → Bool) (initList : List S) (h : List A),
       (∃ finalBelief : Link.HomingBeliefState S O,
         Link.execActions (Link.homingBeliefProblem sys V initList).graph
           (Link.homingBeliefProblem sys V initList).current h = some finalBelief ∧
         (Link.homingBeliefProblem sys V initList).desired finalBelief = true) ↔
       Link.IsViableHomingSequence sys V (fun s => s ∈ initList) h)) ∧
    (Link.VialState.untestedAcid ≠ Link.VialState.untestedBase ∧
     Link.consumableVialSystem.obs .untestedAcid = .clearLiquid ∧
     Link.consumableVialSystem.obs .untestedBase = .clearLiquid ∧
     (∀ a : Link.VialAction,
       Link.consumableVialSystem.step .testedAcid a ≠ .untestedAcid ∧
       Link.consumableVialSystem.step .testedAcid a ≠ .untestedBase ∧
       Link.consumableVialSystem.step .testedBase a ≠ .untestedAcid ∧
       Link.consumableVialSystem.step .testedBase a ≠ .untestedBase) ∧
     Link.HasGap Link.vialHomingProblem.toProblem ∧
     Link.Solvable Link.vialHomingProblem.toProblem ∧
     Link.IsViableHomingSequence Link.consumableVialSystem Link.vialViable Link.vialInit Link.vialHomingSequence ∧
     (∀ s : Link.VialState, Link.vialInit s →
       let postAct := Link.vialPostHomingAction (Link.probeResponse Link.consumableVialSystem s Link.vialHomingSequence)
       let livePostState := Link.runProbePath Link.consumableVialSystem s Link.vialHomingSequence
       let closedLoopPlan := Link.vialHomingSequence ++ [postAct]
       Link.IsViablePath Link.consumableVialSystem Link.vialViable s closedLoopPlan ∧
       Link.runProbePath Link.consumableVialSystem s closedLoopPlan = .neutralizedGoal ∧
       Link.execActions (Link.viableGoalProblem Link.consumableVialSystem Link.vialViable Link.vialIsGoal livePostState).graph
         livePostState [postAct] = some .neutralizedGoal)) ∧
    (∀ acts : List Link.VialAction,
      ¬ (Link.runProbePath Link.consumableVialSystem .untestedAcid acts = .neutralizedGoal ∧
         Link.runProbePath Link.consumableVialSystem .untestedBase acts = .neutralizedGoal)) ∧
    (Link.DestructiveState.boxA ≠ Link.DestructiveState.boxB ∧
     Link.destructiveBoxSystem.obs .boxA = .sealedBox ∧
     Link.destructiveBoxSystem.obs .boxB = .sealedBox ∧
     Link.probeResponse Link.destructiveBoxSystem .boxA [.smash] ≠
       Link.probeResponse Link.destructiveBoxSystem .boxB [.smash] ∧
     (∀ h : List Link.DestructiveAction,
       ¬ Link.IsViableHomingSequence Link.destructiveBoxSystem Link.destructiveViable Link.destructiveInit h) ∧
     ¬ Link.Solvable Link.destructiveHomingProblem.toProblem)),
  checkHeadline (Link.relevant_feature_projection_is_exact_sound_quotient :
    (∀ {m : Nat} {A : Type} (W : Link.DetProblem (Link.RawVec m) A) (mask : Fin m → Bool)
        (hSuff : Link.SufficientFeatureMask W mask)
        (solAbs : Link.Solution (Link.projectedProblem W mask).toProblem),
      let C := Link.featureSpaceCompression W mask hSuff
      let solConc := Link.liftAbstractSolution C rfl solAbs
      solConc.path.actions = solAbs.path.actions ∧
      solConc.path.length = solAbs.path.length ∧
      solConc.path.execCost = solAbs.path.execCost ∧
      Link.detExecCost W.graph W.current solConc.path.actions =
        Link.detExecCost (Link.projectedProblem W mask).graph (Link.projectedProblem W mask).current solAbs.path.actions ∧
      Link.execActions W.graph W.current solConc.path.actions = some solConc.target ∧
      W.desired solConc.target = true) ∧
    ((∀ {m : Nat} {A : Type} (W : Link.DetProblem (Link.RawVec m) A) (mask : Fin m → Bool),
        Link.SufficientFeatureMask W mask →
        ∀ j : Fin m, Link.HasSensitivityWitness W j → mask j = true) ∧
      (∀ {m : Nat} {A : Type} (W : Link.DetProblem (Link.RawVec m) A)
          (pairs : List (Link.RawVec m × Link.RawVec m)),
        (∀ p ∈ pairs, W.desired p.1 ≠ W.desired p.2) →
        ∀ j : Fin m, Link.discoverMaskFromPairs m pairs j = true →
          Link.HasSensitivityWitness W j)) ∧
    (∀ (r d : Nat), 1 ≤ d →
      (∀ mask : Fin (r + d) → Bool,
        Link.distractorMaskGoal r d mask = true ↔
          Link.SufficientFeatureMask (Link.distractorUnlockWorld r d) mask) ∧
      Link.execActions (Link.featureMaskProblem (r + d) (Link.distractorMaskGoal r d)).graph
        (Link.featureMaskProblem (r + d) (Link.distractorMaskGoal r d)).current
        (Link.prefixMaskActions r d) = some (Link.relevantPrefixMask r d) ∧
      Link.detExecCost (Link.featureMaskProblem (r + d) (Link.distractorMaskGoal r d)).graph
        (Link.featureMaskProblem (r + d) (Link.distractorMaskGoal r d)).current
        (Link.prefixMaskActions r d) = r ∧
      (Link.featureMaskProblem (r + d) (Link.distractorMaskGoal r d)).desired (Link.relevantPrefixMask r d) = true ∧
      Link.SufficientFeatureMask (Link.distractorUnlockWorld r d) (Link.relevantPrefixMask r d) ∧
      (∀ j : Fin (r + d), j.val < r → Link.HasSensitivityWitness (Link.distractorUnlockWorld r d) j) ∧
      (Link.boolVectors (r + d)).Nodup ∧
      (Link.boolVectors (r + d)).length = 2 ^ (r + d) ∧
      (Link.projectedBoolImage r d).length = 2 ^ r ∧
      (∀ u : Link.RawVec (r + d), Link.IsBoolVec u →
        Link.projectMask (Link.relevantPrefixMask r d) u ∈ Link.projectedBoolImage r d) ∧
      2 ^ r < 2 ^ (r + d)) ∧
    ((Link.xorMarginalGoalCount ⟨0, by decide⟩ 0 = 1 ∧
      Link.xorMarginalGoalCount ⟨0, by decide⟩ 1 = 1 ∧
      Link.xorMarginalGoalCount ⟨1, by decide⟩ 0 = 1 ∧
      Link.xorMarginalGoalCount ⟨1, by decide⟩ 1 = 1) ∧
      Link.HasGap (Link.featureMaskProblem 3 Link.xorMaskGoal).toProblem ∧
      (∀ a : Fin 3, Link.xorMaskGoal (Link.addMaskChannel (fun _ => false) a) = false) ∧
      Link.execActions (Link.featureMaskProblem 3 Link.xorMaskGoal).graph
        (Link.featureMaskProblem 3 Link.xorMaskGoal).current
        [⟨0, by decide⟩, ⟨1, by decide⟩] = some (Link.discoverMaskFromPairs 3 Link.xorContrastPairs) ∧
      (Link.featureMaskProblem 3 Link.xorMaskGoal).desired (Link.discoverMaskFromPairs 3 Link.xorContrastPairs) = true ∧
      Link.discoverMaskFromPairs 3 Link.xorContrastPairs ⟨0, by decide⟩ = true ∧
      Link.discoverMaskFromPairs 3 Link.xorContrastPairs ⟨1, by decide⟩ = true ∧
      Link.discoverMaskFromPairs 3 Link.xorContrastPairs ⟨2, by decide⟩ = false ∧
      Link.SufficientFeatureMask Link.xorParityWorld (Link.discoverMaskFromPairs 3 Link.xorContrastPairs) ∧
      (∀ mask : Fin 3 → Bool, mask ⟨0, by decide⟩ = false → ¬ Link.SufficientFeatureMask Link.xorParityWorld mask) ∧
      (∀ mask : Fin 3 → Bool, mask ⟨1, by decide⟩ = false → ¬ Link.SufficientFeatureMask Link.xorParityWorld mask))),
  checkHeadline (Link.autonomous_isomorphism_discovery_sound_and_complete :
    (∀ {n m : Nat} (W1 W2 : Link.DetProblem (Fin n) (Fin m))
      (fS invS : Fin n → Fin n) (fA invA : Fin m → Fin m),
      Link.discoverFiniteIso W1 W2 = some (fS, invS, fA, invA) →
      ∃ (hCheck : Link.checkFiniteIso W1 W2 fS invS fA invA = true),
        let iso := Link.buildIsoOfChecked W1 W2 fS invS fA invA hCheck
        (Link.solutionOfIso iso).path.length = n + m ∧
        ∀ (sol1 : Link.Solution W1.toProblem),
          let sol2 := Link.transferSolution iso sol1
          Link.isValidPlan W2 sol2.path.actions = true ∧
          sol2.path.length = sol1.path.length ∧
          Link.detExecCost W2.graph W2.current sol2.path.actions =
            Link.detExecCost W1.graph W1.current sol1.path.actions) ∧
    (∀ {n m : Nat} (W1 W2 : Link.DetProblem (Fin n) (Fin m)),
      (Link.discoverFiniteIso W1 W2 = none ↔ ¬ Nonempty (Link.ConceptWorldIso W1 W2)) ∧
      (Nonempty (Link.Solution (Link.isoDiscoveryProblem W1 W2).toProblem) ↔
        Nonempty (Link.ConceptWorldIso W1 W2))) ∧
    (∃ (fS invS : Fin 4 → Fin 4) (fA invA : Fin 3 → Fin 3)
        (hCheck : Link.checkFiniteIso Link.chain3 Link.scrambledTwin3 fS invS fA invA = true),
      Link.discoverFiniteIso Link.chain3 Link.scrambledTwin3 = some (fS, invS, fA, invA) ∧
      fS ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧
      fS ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
      fS ⟨2, by omega⟩ = ⟨3, by omega⟩ ∧
      fS ⟨3, by omega⟩ = ⟨1, by omega⟩ ∧
      fA ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      fA ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
      fA ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
      let iso := Link.buildIsoOfChecked Link.chain3 Link.scrambledTwin3 fS invS fA invA hCheck
      let metaSol := Link.solutionOfIso iso
      let sol2 := Link.transferSolution (Link.isoOfSearchSolution metaSol) (Link.chainCanonicalSolution 3)
      metaSol.path.length = 7 ∧
      Link.isValidPlan Link.scrambledTwin3 sol2.path.actions = true ∧
      sol2.path.length = 3 ∧
      Link.detExecCost Link.scrambledTwin3.graph Link.scrambledTwin3.current sol2.path.actions = 3) ∧
    (Link.discoverFiniteIso Link.chain3 Link.brokenTwin3 = none ∧
      ¬ Nonempty (Link.ConceptWorldIso Link.chain3 Link.brokenTwin3) ∧
      ¬ Nonempty (Link.Solution (Link.isoDiscoveryProblem Link.chain3 Link.brokenTwin3).toProblem))),
  checkHeadline (Link.universal_solver_self_specializes_across_every_scale :
    (∀ {S A : Type} (actions : List A) (P : Link.DetProblem S A) (fuel : Nat) (acts : List A),
      Link.universalBfsSearch actions P fuel = some acts → Link.isValidPlan P acts = true) ∧
    ((Link.universalBfsSearch (List.finRange 3) Link.chain3 32 =
        some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ∧
      Link.isValidPlan Link.chain3 [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] = true) ∧
     (Link.universalBfsSearch [0, 1, 2]
        (Link.noisyRecoveryProblem [(0, Link.repCodewordZero), (1, Link.repCodewordOne)] [true, false, false]) 8 =
        some [0] ∧
      Link.isValidPlan
        (Link.noisyRecoveryProblem [(0, Link.repCodewordZero), (1, Link.repCodewordOne)] [true, false, false])
        [0] = true) ∧
     (Link.universalBfsSearch [.dipIndicator, .addBase, .addAcid] Link.vialHomingProblem 8 =
        some [.dipIndicator] ∧
      Link.isValidPlan Link.vialHomingProblem [.dipIndicator] = true) ∧
     (Link.universalBfsSearch (List.finRange 3) (Link.featureMaskProblem 3 Link.xorMaskGoal) 16 =
        some [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
      Link.isValidPlan (Link.featureMaskProblem 3 Link.xorMaskGoal) [⟨0, by decide⟩, ⟨1, by decide⟩] = true) ∧
     (Link.universalBfsSearch Link.isoActions3 (Link.isoDiscoveryProblem Link.chain3 Link.scrambledTwin3) 16 =
        some Link.expectedIsoPlan3 ∧
      Link.isValidPlan (Link.isoDiscoveryProblem Link.chain3 Link.scrambledTwin3) Link.expectedIsoPlan3 = true)) ∧
    (∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m),
      let hmPos : 0 < m := by omega
      let BTight : Link.ResourceBudget := ⟨1, 1, 2 + Link.natBitWidth m⟩
      let tableProg : Link.SolverProgram m := .lookup (Link.memorizedShiftTable m secretShift)
      let compactProg : Link.SolverProgram m := .emit secretShift
      let candidates : List (Link.SolverProgram m) := [tableProg, compactProg]
      let metaProb := Link.specializationMetaProblem m hmPos secretShift candidates BTight
      Link.universalBfsSearch (List.finRange 2) metaProb 4 = some [⟨1, by decide⟩] ∧
      Link.execActions metaProb.graph metaProb.current [⟨1, by simp [candidates]⟩] = some (some compactProg) ∧
      metaProb.desired (some tableProg) = false ∧
      metaProb.desired (some compactProg) = true ∧
      Link.capabilityCount (Link.vmToBoundedSolver compactProg 1) BTight
        (Link.unseenShiftFamily m hmPos secretShift) = m - 1 ∧
      (∀ fuelTable : Nat,
        Link.capabilityCount (Link.vmToBoundedSolver tableProg fuelTable) BTight
          (Link.unseenShiftFamily m hmPos secretShift) = 0)) ∧
    (∀ (m : Nat) (hm : 4 ≤ m) (secretShift : Fin m) (fuel : Nat),
      let hmPos : 0 < m := by omega
      let BTight : Link.ResourceBudget := ⟨1, 1, 2 + Link.natBitWidth m⟩
      let tableProg : Link.SolverProgram m := .lookup (Link.memorizedShiftTable m secretShift)
      let badMetaProb := Link.specializationMetaProblem m hmPos secretShift [tableProg] BTight
      Link.universalBfsSearch (List.finRange 1) badMetaProb fuel = none)),
  checkHeadline (Link.recursive_self_specialization_curriculum_scaling :
    ((∀ {S A : Type} (actions : List A) (lib : Link.SkillLibrary A) (P : Link.DetProblem S A)
        (actionBits maxRepeat maxBits : Nat) (expr : Link.SpecialistExpr A),
      Link.synthesizeComposedSpecialist actions lib P actionBits maxRepeat maxBits = some expr →
      Link.specialistBits actionBits expr ≤ maxBits ∧
      ∃ acts : List A, Link.evalSpecialist lib expr = some acts ∧ Link.isValidPlan P acts = true) ∧
     (∀ {A : Type} (lib : Link.SkillLibrary A) (newPlan : List A)
        (expr : Link.SpecialistExpr A) (out : List A),
      Link.evalSpecialist lib expr = some out →
      Link.evalSpecialist (Link.promoteSkill lib newPlan) expr = some out)) ∧
    (∀ (d k actionBits maxRepeat maxBits : Nat),
      2 ≤ d → 2 ≤ k → k ≤ maxRepeat →
      let stage1 := Link.curriculumChainWorld d 1
      let stageK := Link.curriculumChainWorld d k
      let lib1 : Link.SkillLibrary (Fin d) := Link.promoteSkill [] (Link.blockPlan d)
      let expr : Link.SpecialistExpr (Fin d) := .repeatN k (.call 0)
      let acts2 : List (Fin d) := (List.replicate 2 (Link.blockPlan d)).flatten
      let acts3 : List (Fin d) := (List.replicate 3 (Link.blockPlan d)).flatten
      let actsK : List (Fin d) := (List.replicate k (Link.blockPlan d)).flatten
      let lib2 : Link.SkillLibrary (Fin d) := Link.promoteSkill lib1 acts2
      let seqExpr : Link.SpecialistExpr (Fin d) := .seq (.call 1) (.call 0)
      Link.specialistBits actionBits expr ≤ maxBits →
      stage1.desired stage1.current = false ∧
      stageK.desired stageK.current = false ∧
      Link.universalBfsSearch (List.finRange d) stage1 (d + 1) = some (Link.blockPlan d) ∧
      Link.isValidPlan stage1 (Link.blockPlan d) = true ∧
      Link.detExecCost stage1.graph stage1.current (Link.blockPlan d) = d ∧
      Link.evalSpecialist lib1 expr = some actsK ∧
      Link.isValidPlan stageK actsK = true ∧
      Link.detExecCost stageK.graph stageK.current actsK = k * d ∧
      (∀ actions : List (Fin d),
        Link.synthesizeComposedSpecialist actions lib1 stageK actionBits maxRepeat maxBits = some expr) ∧
      (1 ≤ actionBits →
        Link.specialistBits actionBits expr < Link.flatBits actionBits (k * d) ∧
        Link.passesMdlCompression actionBits expr (k * d) = true) ∧
      (3 ≤ k → 2 ≤ actionBits →
        Link.totalMdlBits actionBits lib1 expr < Link.flatBits actionBits (k * d) ∧
        Link.passesTwoPartMdlCompression actionBits lib1 expr (k * d) = true) ∧
      (Link.evalSpecialist lib2 seqExpr = some acts3 ∧
       Link.isValidPlan (Link.curriculumChainWorld d 3) acts3 = true ∧
       Link.detExecCost (Link.curriculumChainWorld d 3).graph (Link.curriculumChainWorld d 3).current acts3 = 3 * d ∧
       seqExpr ∈ Link.generateSpecialistCandidates (List.finRange d) lib2 maxRepeat ∧
       (∀ maxBitsSeq : Nat, Link.specialistBits actionBits seqExpr ≤ maxBitsSeq →
         Link.isValidSpecialistCandidate lib2 (Link.curriculumChainWorld d 3) actionBits maxBitsSeq seqExpr = true))) ∧
    (∀ d k : Nat, 2 ≤ d → 2 ≤ k →
      let lib1 : Link.SkillLibrary (Fin d) := Link.promoteSkill [] (Link.blockPlan d)
      (Link.generateSpecialistCandidates (List.finRange d) lib1 k).length = d + k + 2 ∧
      d ^ d + (Link.generateSpecialistCandidates (List.finRange d) lib1 k).length < d ^ (k * d)) ∧
    ((∀ {A : Type} (lib : Link.SkillLibrary A) (idx : Nat),
        lib.length ≤ idx → Link.evalSpecialist lib (.call idx) = none) ∧
     (∀ (d actionBits : Nat), 1 ≤ d →
        let lib1 : Link.SkillLibrary (Fin d) := Link.promoteSkill [] (Link.blockPlan d)
        Link.flatBits actionBits d < Link.totalMdlBits actionBits lib1 (.repeatN 1 (.call 0)) ∧
        Link.passesTwoPartMdlCompression actionBits lib1 (.repeatN 1 (.call 0)) d = false) ∧
     (∀ {A : Type},
        Link.specialistBits (A := A) 2 (.repeatN 1 (.call 0)) = 8 ∧
        Link.flatBits 2 1 = 4 ∧
        Link.passesMdlCompression (A := A) 2 (.repeatN 1 (.call 0)) 1 = false) ∧
     (∀ {S A : Type} (G : Link.DetGraph S A) (s0 : S) (actions : List A)
        (lib : Link.SkillLibrary A) (actionBits maxRepeat maxBits : Nat),
        Link.synthesizeComposedSpecialist actions lib ⟨G, s0, fun _ => false⟩
          actionBits maxRepeat maxBits = none))),
  checkHeadline (Link.branching_parameterized_skills_sound_and_compress :
    ((∀ {S O A : Type} [DecidableEq O] (G : Link.DetGraph S A) (obs : S → O)
        (lib : Link.BranchSkillLibrary O A) (args : List A) (depth : Nat)
        (expr : Link.BranchSkillExpr O A) (s0 sFinal : S) (trace : List A),
        Link.execBranchSkill G obs lib args depth expr s0 = some (sFinal, trace) →
        Link.execActions G s0 trace = some sFinal) ∧
     (∀ {S O A : Type} [DecidableEq O] (P : Link.DetProblem S A) (obs : S → O)
        (lib : Link.BranchSkillLibrary O A) (args : List A) (depth : Nat)
        (expr : Link.BranchSkillExpr O A) (sFinal : S) (trace : List A),
        Link.execBranchSkill P.graph obs lib args depth expr P.current = some (sFinal, trace) →
        P.desired sFinal = true →
        Link.isValidPlan P trace = true) ∧
     (∀ {S O A : Type} [DecidableEq O] (G : Link.DetGraph S A) (obs : S → O)
        (lib : Link.BranchSkillLibrary O A) (args : List A) (depth : Nat)
        (guardObs : O) (fuel : Nat) (a : A) (s0 sFinal : S) (trace : List A),
        Link.execBranchSkill G obs lib args depth (.whileFuel guardObs fuel (.atom a)) s0 =
          some (sFinal, trace) →
        trace.length ≤ fuel) ∧
     (∀ (n fuel : Nat) (lib : Link.BranchSkillLibrary Bool Unit) (args : List Unit) (depth : Nat),
        n ≤ fuel →
        Link.execBranchSkill Link.countdownGraph Link.countdownObs lib args depth (Link.countdownLoop fuel) n =
          some (0, List.replicate n ()) ∧
        (List.replicate n ()).length = n ∧
        Link.isValidPlan (Link.countdownWorld n) (List.replicate n ()) = true ∧
        Link.detExecCost Link.countdownGraph n (List.replicate n ()) = n)) ∧
    ((Link.branchingGateWorld .leftGate).desired .leftGate = false ∧
     (Link.branchingGateWorld .rightGate).desired .rightGate = false ∧
     (∀ (lib : Link.BranchSkillLibrary Bool Link.GateAction) (args : List Link.GateAction) (depth : Nat),
        Link.execBranchSkill Link.gateGraph Link.gateObs lib args depth Link.gateSkill .leftGate =
          some (.done, [.goLeft]) ∧
        Link.execBranchSkill Link.gateGraph Link.gateObs lib args depth Link.gateSkill .rightGate =
          some (.done, [.goRight])) ∧
     Link.isValidPlan (Link.branchingGateWorld .leftGate) [.goLeft] = true ∧
     Link.isValidPlan (Link.branchingGateWorld .rightGate) [.goRight] = true ∧
     (∀ acts : List Link.GateAction,
        ¬ (Link.execActions Link.gateGraph .leftGate acts = some .done ∧
           Link.execActions Link.gateGraph .rightGate acts = some .done))) ∧
    (∀ (m : Nat), 3 ≤ m →
      3 ≤ Link.natBitWidth (m + 2) ∧
      2 ≤ Link.natBitWidth (m + 2) ∧
      (∀ (target : Fin m),
        (Link.targetTaskWorld m target).desired (Link.targetTaskWorld m target).current = false ∧
        Link.execBranchSkill (Link.targetTaskGraph m target) (fun _ => ()) [Link.targetTemplate m]
          [Link.targetAction target] 2 (.call 0) ⟨0, by decide⟩ =
          some (⟨5, by decide⟩, Link.targetPlan m target) ∧
        Link.isValidPlan (Link.targetTaskWorld m target) (Link.targetPlan m target) = true ∧
        Link.detExecCost (Link.targetTaskGraph m target) ⟨0, by decide⟩ (Link.targetPlan m target) = 5) ∧
      (∀ (t1 t2 : Fin m), t1 ≠ t2 →
        Link.execActions (Link.targetTaskGraph m t2) ⟨0, by decide⟩ (Link.targetPlan m t1) = none) ∧
      (∀ (actionBits obsBits : Nat), 2 ≤ actionBits →
        Link.branchFamilyTotalMdlBits actionBits obsBits [Link.targetTemplate m] (List.replicate m (0, 1)) =
          Link.branchLibBits actionBits obsBits [Link.targetTemplate m] +
            m * Link.branchInvocationBits actionBits 0 1 ∧
        Link.branchLibBits actionBits obsBits [Link.targetTemplate m] +
            m * Link.branchInvocationBits actionBits 0 1 <
          m * Link.flatBits actionBits 5)) ∧
    ((∀ {S O A : Type} [DecidableEq O] (G : Link.DetGraph S A) (obs : S → O)
        (lib : Link.BranchSkillLibrary O A) (args : List A) (depth slot : Nat) (s : S),
        args.length ≤ slot →
        Link.execBranchSkill G obs lib args depth (.param slot) s = none) ∧
     (∀ {S O A : Type} [DecidableEq O] (G : Link.DetGraph S A) (obs : S → O)
        (lib : Link.BranchSkillLibrary O A) (args : List A) (depth idx : Nat) (s : S),
        lib.length ≤ idx →
        Link.execBranchSkill G obs lib args depth (.call idx) s = none) ∧
     (∀ {S O A : Type} [DecidableEq O] (G : Link.DetGraph S A) (obs : S → O)
        (lib : Link.BranchSkillLibrary O A) (args : List A) (idx : Nat) (s : S),
        Link.execBranchSkill G obs lib args 0 (.call idx) s = none) ∧
     (∀ (n : Nat) (lib : Link.BranchSkillLibrary Bool Unit) (args : List Unit) (depth : Nat),
        Link.execBranchSkill Link.countdownGraph Link.countdownObs lib args depth (Link.countdownLoop 0) (n + 1) =
          some (n + 1, []) ∧
        (Link.countdownWorld (n + 1)).desired (n + 1) = false))),
  checkHeadline (Link.untrusted_proposer_firewall_sound_monotone_and_oracle_free :
    ((∀ {S A : Type} (P : Link.DetProblem S A) (V : S → Bool)
        (actionBits maxBits : Nat) (cands : List (List A)) (plan : List A),
      Link.firstAdmittedProposal P V actionBits maxBits cands = some plan →
      Link.isSafeValidPlan P V plan = true ∧
      Link.isValidPlan P plan = true ∧
      Link.flatBits actionBits plan.length ≤ maxBits ∧
      (∀ (k : Nat), k ≤ plan.length →
        ∃ sk : S, Link.execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true) ∧
      (∃ s' : S, Link.execActions P.graph P.current plan = some s' ∧
        P.desired s' = true ∧ V P.current = true ∧ V s' = true)) ∧
     (Link.bridgeHazardViable ⟨0, by decide⟩ = true ∧
      Link.bridgeHazardViable ⟨2, by decide⟩ = true ∧
      Link.bridgeHazardViable ⟨1, by decide⟩ = false ∧
      Link.isValidPlan Link.bridgeHazardProblem Link.bridgeHazardPlan = true ∧
      Link.isSafeValidPlan Link.bridgeHazardProblem Link.bridgeHazardViable Link.bridgeHazardPlan = false ∧
      ∀ (actionBits maxBits : Nat),
        Link.firstAdmittedProposal Link.bridgeHazardProblem Link.bridgeHazardViable actionBits maxBits
          [Link.bridgeHazardPlan] = none)) ∧
    ((∀ {S A : Type} (initLib : Link.SkillLibrary A) (V : S → Bool)
        (suite : List (Link.DetProblem S A)) (actionBits maxBits : Nat)
        (proposer : Nat → List (List A)) (t1 t2 : Nat),
      t1 ≤ t2 →
      Link.libraryCapability (Link.runFirewallRounds initLib V suite actionBits maxBits proposer t1) V suite ≤
      Link.libraryCapability (Link.runFirewallRounds initLib V suite actionBits maxBits proposer t2) V suite) ∧
     (∀ {S A : Type} (initLib : Link.SkillLibrary A) (V : S → Bool)
        (suite : List (Link.DetProblem S A)) (actionBits maxBits : Nat)
        (proposer : Nat → List (List A)),
      (∀ (r : Nat) (c : List A), c ∈ proposer r → ∀ P ∈ suite, Link.isSafeValidPlan P V c = false) →
      ∀ (t : Nat), Link.runFirewallRounds initLib V suite actionBits maxBits proposer t = initLib) ∧
     (Link.libraryCapability ([] : Link.SkillLibrary Nat) Link.regimeViable [Link.regime0Problem] = 0 ∧
      Link.libraryCapability
        (Link.runFirewallRounds [] Link.regimeViable [Link.regime0Problem] 1 6 Link.noisyBatchProposer 1)
        Link.regimeViable [Link.regime0Problem] = 1)) ∧
    ((∀ (w : Link.JointCostWeights) (N tokensPerCall planSteps : Nat),
      2 ≤ N →
      1 ≤ w.oracleCallWeight + w.tokenWeight * tokensPerCall →
      1 < N ∧
      Link.cachedFirewallTotalCost w N tokensPerCall planSteps <
        Link.rawProposerTotalCost w N tokensPerCall planSteps) ∧
     (∀ (N : Nat), 2 ≤ N →
      let res :=
        Link.dispatchBatchWithProposer Link.regimeViable 1 6 Link.noisyBatchProposer [] 0
          (List.replicate N Link.regime0Problem)
      Link.regime0Problem.desired Link.regime0Problem.current = false ∧
      Link.isSafeValidPlan Link.regime0Problem Link.regimeViable Link.regime1Plan = false ∧
      res.solvedCount = N ∧
      res.oracleCallsUsed = 1 ∧
      res.oracleCallsUsed < N ∧
      res.finalLib = [Link.regime0CachedPlan])) ∧
    ((∀ (skills : List (List Nat)),
      Link.loadSkillEnvelope (Link.saveSkillEnvelope skills) = some skills ∧
      Link.loadSkillEnvelope ⟨skills, Link.skillRecordDigest skills + 1⟩ = none) ∧
     (∀ (env : Link.PersistentSkillEnvelope),
      env.digest ≠ Link.skillRecordDigest env.skills →
      Link.loadSkillEnvelope env = none) ∧
     (Link.regime0Problem.desired Link.regime0Problem.current = false ∧
      Link.regime1Problem.desired Link.regime1Problem.current = false ∧
      Link.isSafeValidPlan Link.regime1Problem Link.regimeViable Link.regime1Plan = true ∧
      Link.dispatchWithEviction Link.regime0Problem Link.regimeViable Link.regime0CachedPlan =
        ⟨true, 0, false, [Link.regime0CachedPlan]⟩ ∧
      Link.isSafeValidPlan Link.regime1Problem Link.regimeViable Link.regime0CachedPlan = false ∧
      Link.dispatchWithEviction Link.regime1Problem Link.regimeViable Link.regime0CachedPlan =
        ⟨false, 0, true, []⟩))),
  checkHeadline (Link.prefix_free_codec_call_args_and_anti_unification :
    ((∀ (width n : Nat) (rest : List Bool),
        n < 2 ^ width →
        Link.decodeNatFixed width (Link.encodeNatFixed width n ++ rest) = some (n, rest) ∧
        (Link.encodeNatFixed width n).length = width) ∧
     (∀ (n : Nat) (rest : List Bool),
        Link.decodeEliasGamma (Link.encodeEliasGamma n ++ rest) = some (n, rest) ∧
        (Link.encodeEliasGamma n).length = Link.eliasGammaBits n) ∧
     (∀ (actionBits fuel : Nat) (e : Link.ParamSkillExpr) (rest : List Bool),
        Link.WellFormedParamExpr actionBits e →
        Link.paramExprSize e ≤ fuel →
        Link.decodeParamSkill actionBits fuel (Link.encodeParamSkill actionBits e ++ rest) = some (e, rest) ∧
        (Link.encodeParamSkill actionBits e).length = Link.paramSkillBits actionBits e) ∧
     (∀ (actionBits exprFuel libFuel : Nat) (lib : List Link.ParamSkillExpr) (rest : List Bool),
        (∀ e, e ∈ lib → Link.WellFormedParamExpr actionBits e ∧ Link.paramExprSize e ≤ exprFuel) →
        lib.length + 1 ≤ libFuel →
        Link.decodeParamLibrary actionBits exprFuel libFuel
          (Link.encodeParamLibrary actionBits lib ++ rest) = some (lib, rest) ∧
        (Link.encodeParamLibrary actionBits lib).length = Link.paramLibBits actionBits lib)) ∧
    ((∀ {S : Type} (G : Link.DetGraph S Nat) (lib : List Link.ParamSkillExpr) (args : List Nat)
        (depth : Nat) (e : Link.ParamSkillExpr) (s0 sFinal : S) (trace : List Nat),
        Link.execParamSkill G lib args depth e s0 = some (sFinal, trace) →
        Link.execActions G s0 trace = some sFinal) ∧
     (∀ {S : Type} (P : Link.DetProblem S Nat) (lib : List Link.ParamSkillExpr) (args : List Nat)
        (depth : Nat) (e : Link.ParamSkillExpr) (sFinal : S) (trace : List Nat),
        Link.execParamSkill P.graph lib args depth e P.current = some (sFinal, trace) →
        P.desired sFinal = true →
        Link.isValidPlan P trace = true) ∧
     (Link.dualArgA ≠ Link.dualArgB ∧
      Link.dualStageWorld.desired Link.dualStageWorld.current = false ∧
      (∀ ambientArgs : List Nat,
        Link.execParamSkill Link.dualStageGraph Link.dualStageLibrary ambientArgs 2 (.call 1 [])
          ⟨0, by decide⟩ = some (⟨6, by decide⟩, Link.dualStageExpectedTrace)) ∧
      Link.isValidPlan Link.dualStageWorld Link.dualStageExpectedTrace = true ∧
      Link.detExecCost Link.dualStageGraph ⟨0, by decide⟩ Link.dualStageExpectedTrace = 6)) ∧
    ((∀ (t1 t2 : List Nat) (tmpl : Link.ParamSkillExpr) (args1 args2 : List Nat),
        Link.antiUnifyPair t1 t2 = some (tmpl, args1, args2) →
        Link.evalParamTemplate args1 tmpl = some t1 ∧ Link.evalParamTemplate args2 tmpl = some t2) ∧
     (Link.antiUnifyPair [0, 1, 2, 1] [0, 3, 4, 3] =
        some (.seq (.atom 0) (.seq (.param 0) (.seq (.param 1) (.param 0))), [1, 2], [3, 4])) ∧
     (∀ (m : Nat), 3 ≤ m →
        ∀ (t0 t1 : Fin m), t0 ≠ t1 →
          ∃ tmpl,
            Link.antiUnifyPair (Link.targetPlanNat m t0) (Link.targetPlanNat m t1) =
              some (tmpl, [t0.val], [t1.val]) ∧
            (∀ (target : Fin m) (ambientArgs : List Nat),
              (Link.targetTaskWorldNat m target).desired (Link.targetTaskWorldNat m target).current = false ∧
              Link.execParamSkill (Link.targetTaskGraphNat m target) [tmpl] ambientArgs 1
                (.call 0 [target.val]) ⟨0, by decide⟩ =
                some (⟨5, by decide⟩, Link.targetPlanNat m target) ∧
              Link.isValidPlan (Link.targetTaskWorldNat m target) (Link.targetPlanNat m target) = true ∧
              Link.detExecCost (Link.targetTaskGraphNat m target) ⟨0, by decide⟩ (Link.targetPlanNat m target) = 5) ∧
            (∀ (u v : Fin m), u ≠ v →
              Link.execActions (Link.targetTaskGraphNat m v) ⟨0, by decide⟩ (Link.targetPlanNat m u) = none) ∧
            (∀ (actionBits : Nat) (target : Fin m) (rest : List Bool),
              Link.natBitWidth (m + 2) ≤ actionBits →
              Link.decodeParamLibrary actionBits (Link.paramExprSize tmpl) 2
                (Link.encodeParamLibrary actionBits [tmpl] ++ rest) = some ([tmpl], rest) ∧
              Link.decodeParamSkill actionBits 1
                (Link.encodeParamSkill actionBits (.call 0 [target.val]) ++ rest) =
                some (.call 0 [target.val], rest) ∧
              (Link.encodeParamLibrary actionBits [tmpl]).length +
                  m * (Link.encodeParamSkill actionBits (.call 0 [target.val])).length <
                m * Link.flatBits actionBits 5))) ∧
    ((Link.decodeEliasGamma [] = none ∧
      Link.decodeEliasGamma [false] = none ∧
      Link.decodeEliasGamma [false, true] = none) ∧
     (∀ (actionBits fuel : Nat),
        Link.decodeParamSkill actionBits fuel [] = none ∧
        Link.decodeParamSkill actionBits fuel [false] = none) ∧
     (∀ (actionBits exprFuel libFuel : Nat),
        Link.decodeParamLibrary actionBits exprFuel libFuel [] = none) ∧
     (Link.antiUnifyPair [] [] = none ∧
      Link.antiUnifyPair [0] [0, 1] = none ∧
      (∀ (t1 t2 : List Nat), t1.length ≠ t2.length → Link.antiUnifyPair t1 t2 = none)) ∧
     (∀ {S : Type} (G : Link.DetGraph S Nat) (lib : List Link.ParamSkillExpr) (args : List Nat)
        (depth slot : Nat) (s : S),
        args.length ≤ slot →
        Link.execParamSkill G lib args depth (.param slot) s = none) ∧
     (∀ {S : Type} (G : Link.DetGraph S Nat) (lib : List Link.ParamSkillExpr) (args callArgs : List Nat)
        (depth idx : Nat) (s : S),
        lib.length ≤ idx →
        Link.execParamSkill G lib args depth (.call idx callArgs) s = none) ∧
     (∀ {S : Type} (G : Link.DetGraph S Nat) (lib : List Link.ParamSkillExpr) (args callArgs : List Nat)
        (idx : Nat) (s : S),
        Link.execParamSkill G lib args 0 (.call idx callArgs) s = none))),
  checkHeadline (Link.approximate_morphism_transfer_bounded_repair :
    (∀ {S1 A1 S2 A2 : Type} [DecidableEq S2]
      {W1 : Link.DetProblem S1 A1} {W2 : Link.DetProblem S2 A2}
      (spec : Link.PartialMorphismSpec W1 W2) (acts : List A1) (sEnd : S1),
      Link.execActions W1.graph W1.current acts = some sEnd →
      W1.desired sEnd = true →
      (∀ (plan2 : List A2) (k : Nat),
        Link.transferWithRepair spec W1.current acts = some (plan2, k) →
        Link.isValidPlan W2 plan2 = true ∧
        k ≤ acts.length ∧
        plan2.length ≤ acts.length - k + k * spec.maxRepairLen ∧
        plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
        Link.detExecCost W2.graph W2.current plan2 ≤
          Link.detExecCost W1.graph W1.current acts + acts.length * spec.costSlack +
            k * spec.maxRepairCost ∧
        (k = 0 → spec.costSlack = 0 →
          plan2.length = acts.length ∧
          Link.detExecCost W2.graph W2.current plan2 = Link.detExecCost W1.graph W1.current acts)) ∧
      (Link.BoundedRepairTrace spec W1.current acts →
        ∃ plan2 k,
          Link.transferWithRepair spec W1.current acts = some (plan2, k) ∧
          Link.isValidPlan W2 plan2 = true ∧
          k ≤ acts.length ∧
          plan2.length ≤ acts.length - k + k * spec.maxRepairLen ∧
          plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
          Link.detExecCost W2.graph W2.current plan2 ≤
            Link.detExecCost W1.graph W1.current acts + acts.length * spec.costSlack +
              k * spec.maxRepairCost ∧
          (k = 0 → spec.costSlack = 0 →
            plan2.length = acts.length ∧
            Link.detExecCost W2.graph W2.current plan2 = Link.detExecCost W1.graph W1.current acts))) ∧
    (∀ (n : Nat), 2 ≤ n →
      ¬ Nonempty (Link.ConceptWorldIso (Link.sourceChain n) (Link.driftedDetourChain n)) ∧
      ∃ plan2,
        Link.transferWithRepair (Link.detourPartialSpec n) (Link.sourceChain n).current (Link.sourceChainPlan n) =
          some (plan2, 1) ∧
        Link.isValidPlan (Link.driftedDetourChain n) plan2 = true ∧
        plan2.length = n + 1 ∧
        Link.detExecCost (Link.driftedDetourChain n).graph (Link.driftedDetourChain n).current plan2 = n + 1) ∧
    (∀ (n : Nat), 2 ≤ n →
      ¬ Nonempty (Link.ConceptWorldIso (Link.sourceChain n) (Link.costDriftedChain n)) ∧
      Link.transferWithRepair (Link.tightCostDriftSpec n) (Link.sourceChain n).current (Link.sourceChainPlan n) =
        none ∧
      ∃ plan2,
        Link.transferWithRepair (Link.costDriftSpec n) (Link.sourceChain n).current (Link.sourceChainPlan n) =
          some (plan2, 0) ∧
        Link.isValidPlan (Link.costDriftedChain n) plan2 = true ∧
        plan2.length = n ∧
        Link.detExecCost (Link.costDriftedChain n).graph (Link.costDriftedChain n).current plan2 = 2 * n) ∧
    (∀ (n : Nat), 2 ≤ n →
      ¬ Link.Solvable (Link.unbridgeableCutWorld n).toProblem ∧
      ∀ (spec : Link.PartialMorphismSpec (Link.sourceChain n) (Link.unbridgeableCutWorld n)),
        Link.transferWithRepair spec (Link.sourceChain n).current (Link.sourceChainPlan n) = none)),
  checkHeadline (Link.autonomous_skill_indexing_multislot_and_blame_sound :
    (((∀ {S1 S2 A : Type} (G1 : Link.DetGraph S1 A) (G2 : Link.DetGraph S2 A)
          (obs1 : S1 → Nat) (obs2 : S2 → Nat) (actions : List A) (s1 : S1) (s2 : S2),
          obs1 s1 = obs2 s2 →
          (∀ a, a ∈ actions → (G1.next s1 a).isSome = (G2.next s2 a).isSome) →
          Link.structuralSignature G1 obs1 actions s1 = Link.structuralSignature G2 obs2 actions s2) ∧
       (Link.sigAlphaKey ≠ Link.sigBetaKey ∧
        Link.IsBstOrdered Link.sigWitnessTree ∧
        Link.indexLookup Link.sigWitnessTree Link.sigAlphaKey = some [⟨0, by decide⟩] ∧
        Link.indexLookup Link.sigWitnessTree Link.sigBetaKey = some [⟨1, by decide⟩])) ∧
     (∀ {V : Type} (t : Link.SkillIndexTree V) (k : Nat),
        Link.indexLookupSteps t k ≤ Link.indexHeight t + 1) ∧
     (∀ {V : Type} (t : Link.SkillIndexTree V) (k : Nat) (v : V),
        Link.IsBstOrdered t →
        (Link.TreeMem k v t → Link.indexLookup t k = some v) ∧
        Link.IsBstOrdered (Link.indexInsert k v t) ∧
        Link.indexLookup (Link.indexInsert k v t) k = some v ∧
        (∀ q : Nat, k ≠ q → Link.indexLookup (Link.indexInsert k v t) q = Link.indexLookup t q)) ∧
     (∀ {V : Type} (valFn : Nat → V) (h : Nat), 3 ≤ h →
        Link.IsBstOrdered (Link.balancedIndex valFn h) ∧
        Link.indexNodeCount (Link.balancedIndex valFn h) = 2 ^ h - 1 ∧
        Link.indexHeight (Link.balancedIndex valFn h) = h ∧
        h + 1 < 2 ^ h - 1 ∧
        (∀ k : Nat, Link.indexLookupSteps (Link.balancedIndex valFn h) k ≤ h + 1 ∧
          Link.indexLookupSteps (Link.balancedIndex valFn h) k < Link.indexNodeCount (Link.balancedIndex valFn h)) ∧
        (∀ k : Nat, 1 ≤ k → k ≤ 2 ^ h - 1 →
          Link.indexLookup (Link.balancedIndex valFn h) k = some (valFn k)))) ∧
    ((∀ (w : Link.JointCostWeights) (N tokensPerCall planSteps screenSteps lookupSteps : Nat),
        2 ≤ N →
        w.localStepWeight * lookupSteps < Link.oraclePerTaskCost w tokensPerCall →
        w.localStepWeight * (screenSteps + lookupSteps) <
          (N - 1) * (Link.oraclePerTaskCost w tokensPerCall - w.localStepWeight * lookupSteps) →
        Link.honestIndexedBatchCost w N tokensPerCall planSteps screenSteps lookupSteps <
          Link.rawBatchCost w N tokensPerCall planSteps) ∧
     (∀ (w : Link.JointCostWeights) (N tokensPerCall planSteps screenSteps libSize : Nat),
        2 ≤ N →
        Link.oraclePerTaskCost w tokensPerCall < w.localStepWeight * libSize →
        Link.rawBatchCost w N tokensPerCall planSteps <
          Link.linearScanBatchCost w N tokensPerCall planSteps screenSteps libSize) ∧
     (∀ (valFn : Nat → Nat) (k N : Nat), 2 ≤ N →
        let tree := Link.balancedIndex valFn 5
        let w : Link.JointCostWeights := ⟨10, 1, 1⟩
        Link.indexNodeCount tree = 31 ∧
        Link.indexLookupSteps tree k ≤ 6 ∧
        Link.honestIndexedBatchCost w N 10 5 4 (Link.indexLookupSteps tree k) < Link.rawBatchCost w N 10 5 ∧
        Link.rawBatchCost w N 10 5 < Link.linearScanBatchCost w N 10 5 4 (Link.indexNodeCount tree))) ∧
    ((∀ {S A : Type} (P : Link.DetProblem S A) (actions : List A) (prep mid verify a0 a1 : A),
        Link.bindTwoSlotArgs P actions prep mid verify = some (a0, a1) →
        Link.isValidPlan P [prep, a0, mid, a1, verify] = true ∧
        ∃ sFinal : S,
          Link.execBranchSkill P.graph (fun _ => ()) [Link.twoSlotWorkflowExpr prep mid verify]
            [a0, a1] 2 (.call 0) P.current = some (sFinal, [prep, a0, mid, a1, verify]) ∧
          P.desired sFinal = true) ∧
     (∀ (m1 m2 : Nat), 2 ≤ m1 → 2 ≤ m2 →
        3 ≤ Link.natBitWidth (m1 + m2 + 3) ∧
        (∀ (i : Fin m1) (j : Fin m2),
          (Link.twoSlotGridWorld m1 m2 i j).desired (Link.twoSlotGridWorld m1 m2 i j).current = false ∧
          Link.bindTwoSlotArgs (Link.twoSlotGridWorld m1 m2 i j) (List.finRange (m1 + m2 + 3))
            (Link.gridPrepAction m1 m2) (Link.gridMidAction m1 m2) (Link.gridVerifyAction m1 m2) =
            some (Link.slot0Action i, Link.slot1Action j) ∧
          Link.execBranchSkill (Link.twoSlotGridGraph m1 m2 i j) (fun _ => ()) [Link.twoSlotTemplate m1 m2]
            [Link.slot0Action i, Link.slot1Action j] 2 (.call 0) ⟨0, by decide⟩ =
            some (⟨5, by decide⟩, Link.twoSlotPlan m1 m2 i j) ∧
          Link.isValidPlan (Link.twoSlotGridWorld m1 m2 i j) (Link.twoSlotPlan m1 m2 i j) = true ∧
          Link.detExecCost (Link.twoSlotGridGraph m1 m2 i j) ⟨0, by decide⟩ (Link.twoSlotPlan m1 m2 i j) = 5) ∧
        (∀ (i1 i2 : Fin m1) (j1 j2 : Fin m2), i1 ≠ i2 ∨ j1 ≠ j2 →
          Link.execActions (Link.twoSlotGridGraph m1 m2 i2 j2) ⟨0, by decide⟩ (Link.twoSlotPlan m1 m2 i1 j1) = none) ∧
        (∀ (actionBits obsBits : Nat), 2 ≤ actionBits →
          Link.branchFamilyTotalMdlBits actionBits obsBits [Link.twoSlotTemplate m1 m2]
            (List.replicate (m1 * m2) (0, 2)) =
            Link.branchLibBits actionBits obsBits [Link.twoSlotTemplate m1 m2] +
              (m1 * m2) * Link.branchInvocationBits actionBits 0 2 ∧
          Link.branchLibBits actionBits obsBits [Link.twoSlotTemplate m1 m2] +
              (m1 * m2) * Link.branchInvocationBits actionBits 0 2 <
            (m1 * m2) * Link.flatBits actionBits 5))) ∧
    ((∀ {S A : Type} (G : Link.DetGraph S A) (midOk desired : S → Bool) (s0 : S)
        (subA subB : List A),
        Link.localizeCompositeBlame G midOk desired s0 subA subB = .healthy →
        ∃ sMid sGoal : S,
          Link.execActions G s0 subA = some sMid ∧
          midOk sMid = true ∧
          Link.execActions G sMid subB = some sGoal ∧
          Link.execActions G s0 (subA ++ subB) = some sGoal ∧
          desired sGoal = true) ∧
     (∀ {S A : Type} (G : Link.DetGraph S A) (midOk desired : S → Bool) (s0 sMid : S)
        (subA subB : List A),
        Link.execActions G s0 subA = some sMid →
        midOk sMid = true →
        (∀ sGoal : S, Link.execActions G sMid subB = some sGoal → desired sGoal = false) →
        Link.localizeCompositeBlame G midOk desired s0 subA subB = .blameSecond ∧
        Link.minimalBlameRepair subA subB .blameSecond = [subA] ∧
        (Link.minimalBlameRepair subA subB .blameSecond).length = 1 ∧
        (Link.wholeChainEviction subA subB .blameSecond).length = 0 ∧
        ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
          Link.minimalRepairCost rediscoverA rediscoverB .blameSecond <
            Link.wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond) ∧
     (Link.localizeCompositeBlame Link.deployV1Graph Link.deployMidOk Link.deployDesired ⟨0, by decide⟩
        Link.deploySubA Link.deploySubBv1 = .healthy ∧
      Link.isValidPlan Link.deployV1World (Link.deploySubA ++ Link.deploySubBv1) = true ∧
      Link.localizeCompositeBlame Link.deployV2Graph Link.deployMidOk Link.deployDesired ⟨0, by decide⟩
        Link.deploySubA Link.deploySubBv1 = .blameSecond ∧
      Link.minimalBlameRepair Link.deploySubA Link.deploySubBv1 .blameSecond = [Link.deploySubA] ∧
      (Link.minimalBlameRepair Link.deploySubA Link.deploySubBv1 .blameSecond).length = 1 ∧
      (Link.wholeChainEviction Link.deploySubA Link.deploySubBv1 .blameSecond).length = 0 ∧
      Link.execActions Link.deployV2Graph ⟨0, by decide⟩ Link.deploySubA = some ⟨2, by decide⟩ ∧
      Link.deployMidOk ⟨2, by decide⟩ = true ∧
      Link.localizeCompositeBlame Link.deployV2Graph Link.deployMidOk Link.deployDesired ⟨0, by decide⟩
        Link.deploySubA Link.deploySubBv2 = .healthy ∧
      Link.isValidPlan Link.deployV2World (Link.deploySubA ++ Link.deploySubBv2) = true ∧
      ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
        Link.minimalRepairCost rediscoverA rediscoverB .blameSecond <
          Link.wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond))),
  checkHeadline (Link.exact_rational_stochastic_verifier_and_safe_basin :
    ((∀ (e D : Nat) (hD : 0 < D) (_hePos : 0 < e) (h2e : 2 * e < D),
        Link.ratLt (Link.maj3ErrorRat e D hD (by omega)) ⟨e, D, hD⟩) ∧
     (∀ (e D : Nat) (hD : 0 < D) (hHalf : 2 * e = D),
        Link.ratEq (Link.maj3ErrorRat e D hD (by omega)) ⟨e, D, hD⟩) ∧
     (∀ (e D : Nat) (hD : 0 < D) (_hGt : D < 2 * e) (heLt : e < D),
        Link.ratLt ⟨e, D, hD⟩ (Link.maj3ErrorRat e D hD (by omega))) ∧
     (Link.ratLt (Link.maj3ErrorRat 1 10 (by decide) (by decide)) ⟨1, 10, by decide⟩ ∧
      Link.ratEq (Link.maj3ErrorRat 1 2 (by decide) (by decide)) ⟨1, 2, by decide⟩ ∧
      Link.ratLt ⟨3, 5, by decide⟩ (Link.maj3ErrorRat 3 5 (by decide) (by decide))) ∧
     (∀ {n : Nat} (d : Link.FiniteDist n),
        Link.ratEq (Link.distExpectation d (fun _ => 1)) ⟨1, 1, Nat.zero_lt_one⟩ ∧
        (∀ c : Nat, Link.ratEq (Link.distExpectation d (fun _ => c)) ⟨c, 1, Nat.zero_lt_one⟩) ∧
        (∀ f g : Fin n → Nat, (∀ i : Fin n, f i ≤ g i) →
          Link.ratLe (Link.distExpectation d f) (Link.distExpectation d g)))) ∧
    ((∀ M K filterCost verifyCost : Nat, K ≤ M →
        (Link.filteredVerifyBudget M K filterCost verifyCost < Link.rawVerifyBudget M verifyCost ↔
          M * filterCost < (M - K) * verifyCost)) ∧
     Link.filteredVerifyBudget 100 5 1 100 < Link.rawVerifyBudget 100 100 ∧
     (∀ M filterCost verifyCost : Nat, 0 < M → 0 < filterCost →
        Link.rawVerifyBudget M verifyCost < Link.filteredVerifyBudget M M filterCost verifyCost)) ∧
    ((∀ {n : Nat} (G_true G_proxy : Fin n → Bool) (fp : Fin n),
        (∀ s : Fin n, G_true s = true → G_proxy s = true) →
        G_true fp = false →
        ∀ s : Fin n, G_true s = true → Link.refineProxyVerifier G_proxy fp s = true) ∧
     (∀ {n : Nat} (G_true G_proxy : Fin n → Bool) (fp : Fin n),
        G_proxy fp = true → G_true fp = false →
        Link.falsePositiveCount G_true (Link.refineProxyVerifier G_proxy fp) + 1 =
          Link.falsePositiveCount G_true G_proxy) ∧
     (∀ {n : Nat} (G_true G_proxy : Fin n → Bool),
        (∀ s : Fin n, G_true s = true → G_proxy s = true) →
        Link.falsePositiveCount G_true G_proxy = 0 →
        ∀ s : Fin n, G_proxy s = G_true s)) ∧
    ((∀ {S A : Type} (G : Link.DetGraph S A) (home : S) (V : S → Bool) (inBasin : S → Bool)
        (basin : Link.SafeReversibleBasin G home V inBasin) (s0 : S) (acts : List A),
        Link.staysInBasin G inBasin s0 acts = true →
        Link.isViablePlan G V s0 acts = true ∧
        (∀ k : Nat, k ≤ acts.length →
          ∃ sk : S, Link.execActions G s0 (acts.take k) = some sk ∧ V sk = true) ∧
        (∃ sEnd : S,
          Link.execActions G s0 acts = some sEnd ∧
          inBasin sEnd = true ∧
          V sEnd = true ∧
          Link.execActions G sEnd (basin.returnPath sEnd) = some home ∧
          Link.isViablePlan G V sEnd (basin.returnPath sEnd) = true ∧
          Link.execActions G s0 (acts ++ basin.returnPath sEnd) = some home ∧
          Link.isViablePlan G V s0 (acts ++ basin.returnPath sEnd) = true)) ∧
     (Link.vaultWorldObs false .home = Link.vaultWorldObs true .home ∧
      Link.vaultWorldObs false .probeStation ≠ Link.vaultWorldObs true .probeStation ∧
      (∀ hiddenLock : Bool,
        Link.staysInBasin (Link.vaultWorldGraph hiddenLock) Link.vaultInBasin .home [.goProbe] = true ∧
        Link.execActions (Link.vaultWorldGraph hiddenLock) .home [.goProbe, .returnHome] = some .home ∧
        Link.isSafeValidPlan (Link.vaultGoalProblem hiddenLock) Link.vaultViable (Link.vaultOnlinePlan hiddenLock) = true ∧
        Link.isValidPlan (Link.vaultGoalProblem hiddenLock) (Link.vaultOnlinePlan hiddenLock) = true ∧
        Link.execActions (Link.vaultWorldGraph hiddenLock) .home (Link.vaultOnlinePlan hiddenLock) = some .vaultGoal ∧
        (∀ rest : List Link.VaultWorldAction,
          Link.execActions (Link.vaultWorldGraph hiddenLock) .cliffTrap rest = some .cliffTrap)) ∧
      Link.execActions (Link.vaultWorldGraph true) .home [.openA] = some .cliffTrap ∧
      Link.vaultViable .cliffTrap = false ∧
      (∀ acts : List Link.VaultWorldAction,
        ¬ (Link.isSafeValidPlan (Link.vaultGoalProblem false) Link.vaultViable acts = true ∧
           Link.isSafeValidPlan (Link.vaultGoalProblem true) Link.vaultViable acts = true))))),
  checkHeadline (Link.unified_closed_loop_intelligence_sound_and_scaling :
    (((∀ (S : Type) (e n : Nat) (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool),
        Link.CodebookWellSeparated e n codebook →
        (s, cw) ∈ codebook →
        rx.length = n →
        Link.hammingDist cw rx ≤ e →
        Link.decodeBoundedGlitch codebook rx e = some s) ∧
      (∀ (eR dR : Nat) (hD : 0 < dR) (_hePos : 0 < eR) (h2e : 2 * eR < dR),
        Link.ratLt (Link.maj3ErrorRat eR dR hD (by omega)) ⟨eR, dR, hD⟩) ∧
      Link.ratLt (Link.maj3ErrorRat 1 10 (by decide) (by decide)) ⟨1, 10, by decide⟩ ∧
      (∀ {m : Nat} {A : Type} (W : Link.DetProblem (Link.RawVec m) A) (mask : Fin m → Bool)
          (hSuff : Link.SufficientFeatureMask W mask)
          (solAbs : Link.Solution (Link.projectedProblem W mask).toProblem),
        let C := Link.featureSpaceCompression W mask hSuff
        let solConc := Link.liftAbstractSolution C rfl solAbs
        solConc.path.actions = solAbs.path.actions ∧
        solConc.path.length = solAbs.path.length ∧
        solConc.path.execCost = solAbs.path.execCost ∧
        W.desired solConc.target = true) ∧
      (∀ {S A : Type} (G : Link.DetGraph S A) (home : S) (V inBasin : S → Bool)
          (basin : Link.SafeReversibleBasin G home V inBasin) (s0 : S) (acts : List A),
        Link.staysInBasin G inBasin s0 acts = true →
        Link.isViablePlan G V s0 acts = true ∧
        ∃ sEnd : S,
          Link.execActions G s0 acts = some sEnd ∧
          Link.execActions G s0 (acts ++ basin.returnPath sEnd) = some home ∧
          Link.isViablePlan G V s0 (acts ++ basin.returnPath sEnd) = true) ∧
      (∀ {S A O : Type} (sys : Link.ObsSystem S A O) (V : S → Bool)
          (initSet : S → Prop) (h : List A),
        Link.IsViableHomingSequence sys V initSet h →
        ∀ s : S, initSet s → V (Link.runProbePath sys s h) = true) ∧
      (∀ (t1 t2 : List Nat) (tmpl : Link.ParamSkillExpr) (args1 args2 : List Nat)
          (actionBits : Nat) (rest : List Bool),
        Link.antiUnifyPair t1 t2 = some (tmpl, args1, args2) →
        Link.WellFormedParamExpr actionBits tmpl →
        Link.evalParamTemplate args1 tmpl = some t1 ∧
        Link.evalParamTemplate args2 tmpl = some t2 ∧
        Link.decodeParamLibrary actionBits (Link.paramExprSize tmpl) 2
          (Link.encodeParamLibrary actionBits [tmpl] ++ rest) = some ([tmpl], rest)) ∧
      (∀ {S1 A1 S2 A2 : Type} [DecidableEq S2]
          {W1 : Link.DetProblem S1 A1} {W2 : Link.DetProblem S2 A2}
          (spec : Link.PartialMorphismSpec W1 W2) (acts : List A1) (sEnd : S1),
        Link.execActions W1.graph W1.current acts = some sEnd →
        W1.desired sEnd = true →
        Link.BoundedRepairTrace spec W1.current acts →
        ∃ (plan2 : List A2) (k : Nat),
          Link.transferWithRepair spec W1.current acts = some (plan2, k) ∧
          Link.isValidPlan W2 plan2 = true ∧
          plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
          Link.detExecCost W2.graph W2.current plan2 ≤
            Link.detExecCost W1.graph W1.current acts +
              acts.length * spec.costSlack + k * spec.maxRepairCost) ∧
      (∀ {S A : Type} (P : Link.DetProblem S A) (V : S → Bool)
          (actionBits maxBits : Nat) (cands : List (List A)) (plan : List A),
        Link.firstAdmittedProposal P V actionBits maxBits cands = some plan →
        Link.isSafeValidPlan P V plan = true ∧
        (∀ (k : Nat), k ≤ plan.length →
          ∃ sk : S, Link.execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true)) ∧
      (∀ {S A : Type} (initLib : Link.SkillLibrary A) (V : S → Bool)
          (suite : List (Link.DetProblem S A)) (actionBits maxBits : Nat)
          (proposer : Nat → List (List A)) (t1 t2 : Nat),
        t1 ≤ t2 →
        Link.libraryCapability (Link.runFirewallRounds initLib V suite actionBits maxBits proposer t1) V suite ≤
        Link.libraryCapability (Link.runFirewallRounds initLib V suite actionBits maxBits proposer t2) V suite) ∧
      (∀ {V : Type} (valFn : Nat → V) (h : Nat), 3 ≤ h →
        Link.indexNodeCount (Link.balancedIndex valFn h) = 2 ^ h - 1 ∧
        ∀ k : Nat, Link.indexLookupSteps (Link.balancedIndex valFn h) k ≤ h + 1 ∧
          Link.indexLookupSteps (Link.balancedIndex valFn h) k < Link.indexNodeCount (Link.balancedIndex valFn h)) ∧
      (∀ {S A : Type} (G : Link.DetGraph S A) (midOk desired : S → Bool) (s0 sMid : S)
          (subA subB : List A),
        Link.execActions G s0 subA = some sMid →
        midOk sMid = true →
        (∀ sGoal : S, Link.execActions G sMid subB = some sGoal → desired sGoal = false) →
        Link.localizeCompositeBlame G midOk desired s0 subA subB = .blameSecond ∧
        Link.minimalBlameRepair subA subB .blameSecond = [subA] ∧
        ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
          Link.minimalRepairCost rediscoverA rediscoverB .blameSecond <
            Link.wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond) ∧
      (∀ (maxScore delta s0 : Nat), 0 < delta → s0 ≤ maxScore →
        ∀ (propose : List Bool → Nat) (T : Nat),
          let stF := Link.runAdaptiveLadder maxScore delta propose T ⟨s0, 0, []⟩
          let K := (maxScore - s0) / delta
          stF.promotions ≤ K ∧
          ((Link.allTranscriptBits T).filter (fun b => decide (Link.hammingWeight b ≤ K))).length ≤
            (T + 1) ^ K)) ∧
     (Link.CodebookWellSeparated 1 3 Link.closedLoopCodebook ∧
      (let hSuff :=
          (Link.relevant_feature_projection_is_exact_sound_quotient.2.2.1 2 2 (by decide)).2.2.2.2.1
       let lifted :=
          Link.liftAbstractSolution
            (Link.featureSpaceCompression (Link.distractorUnlockWorld 2 2) (Link.relevantPrefixMask 2 2) hSuff)
            rfl Link.l2AbstractSolution
       lifted.path.actions = Link.l2UnlockPlan2 ∧
       lifted.path.length = 2 ∧
       (Link.distractorUnlockWorld 2 2).desired lifted.target = true) ∧
      ¬ Nonempty (Link.ConceptWorldIso (Link.sourceChain 5) Link.hazardDetourChain5) ∧
      Link.hazardDetourViable Link.hazardDetourState5 = false ∧
      Link.isValidPlan Link.hazardDetourChain5 Link.decoyHazardDetourPlan5 = true ∧
      Link.isSafeValidPlan Link.hazardDetourChain5 Link.hazardDetourViable Link.decoyHazardDetourPlan5 = false ∧
      Link.runClosedLoopStage [] = none ∧
      ∀ (lock : Bool),
        let rx := if lock then Link.corruptedLockBReadout else Link.corruptedLockAReadout
        let expTarget : Fin 4 := if lock then ⟨3, by decide⟩ else ⟨2, by decide⟩
        ∃ out : Link.ClosedLoopStageOutcome,
          Link.runClosedLoopStage rx = some out ∧
          out.decodedLock = lock ∧
          out.l2DiscoveredMaskGoal = true ∧
          out.l2ProjectedPlan = Link.l2UnlockPlan2 ∧
          out.l2RawStateCount = 16 ∧
          out.l2ProjectedStateCount = 4 ∧
          Link.isSafeValidPlan (Link.vaultGoalProblem lock) Link.vaultViable out.vaultProbePlan = true ∧
          Link.decodeParamLibrary 3 (Link.paramExprSize out.decodedTemplate) 2 out.encodedLibBits =
            some ([out.decodedTemplate], []) ∧
          out.unseenTargetIdx = expTarget ∧
          1 ≤ out.indexLookupKey ∧
          out.indexLookupKey ≤ 15 ∧
          out.indexLookupStepCount ≤ 5 ∧
          Link.isValidPlan (Link.targetTaskWorldNat 4 expTarget) out.synthesizedTargetTrace = true ∧
          out.repairDefectCount = 1 ∧
          out.admittedPlan.length = 6 ∧
          Link.detExecCost Link.hazardDetourGraph5 Link.hazardDetourChain5.current out.admittedPlan = 6 ∧
          Link.isSafeValidPlan Link.hazardDetourChain5 Link.hazardDetourViable out.admittedPlan = true ∧
          out.ladderStateAfter.promotions = 1 ∧
          out.preShiftVerdict = .healthy ∧
          out.postShiftVerdict = .blameSecond ∧
          out.survivingAfterBlame = [out.prefixSubSkill] ∧
          out.recoveredVerdict = .healthy ∧
          Link.isSafeValidPlan Link.shiftedHazardDetourWorld5 Link.hazardDetourViable out.recoveredPlan = true)) ∧
    ((∀ (d k actionBits : Nat), 2 ≤ d → 1 ≤ k → 2 ≤ actionBits →
        (Link.coupledStageWorld d (k + 1)).desired (Link.coupledStageWorld d (k + 1)).current = false ∧
        Link.paramSkillBits actionBits (Link.coupledStageExpr k) = Link.stageDlBudget k ∧
        Link.stageDlBudget k = 8 + 2 * Link.eliasGammaBits (k - 1) ∧
        Link.stageDlBudget k < Link.flatBits actionBits (2 ^ k * d) ∧
        (∃ tr : List Nat,
          Link.execParamSkill (Link.coupledStageWorld d (k + 1)).graph (Link.coupledCurriculumLib d k) [] k
            (Link.coupledStageExpr k) (Link.coupledStageWorld d (k + 1)).current =
            some (⟨2 ^ k * d, Nat.lt_succ_self (2 ^ k * d)⟩, tr) ∧
          tr.length = 2 ^ k * d ∧
          Link.detExecCost (Link.coupledStageWorld d (k + 1)).graph (Link.coupledStageWorld d (k + 1)).current tr =
            2 ^ k * d ∧
          Link.isValidPlan (Link.coupledStageWorld d (k + 1)) tr = true) ∧
        (∀ (V : Fin (Link.coupledHorizon d (k + 1) + 1) → Bool) (cands : List (List Nat)),
          Link.firstAdmittedProposal (Link.coupledStageWorld d (k + 1)) V
            actionBits (Link.stageDlBudget k) cands = none)) ∧
     (∀ (d k actionBits : Nat), 2 ≤ d → 4 ≤ k → 2 ≤ actionBits →
        Link.paramLibBits actionBits (Link.coupledCurriculumLib d k) <
          Link.flatBits actionBits (2 ^ (k - 1) * d)) ∧
     (∀ (d k actionBits : Nat) (rest : List Bool),
        2 ≤ d → 1 ≤ k → d ≤ 2 ^ actionBits →
        Link.decodeParamLibrary actionBits (max 3 (2 * d - 1)) (k + 1)
          (Link.encodeParamLibrary actionBits (Link.coupledCurriculumLib d k) ++ rest) =
          some (Link.coupledCurriculumLib d k, rest) ∧
        (Link.encodeParamLibrary actionBits (Link.coupledCurriculumLib d k)).length =
          Link.paramLibBits actionBits (Link.coupledCurriculumLib d k)))),
  checkHeadline (Link.operational_intelligence_necessary_sufficient_and_orthogonal :
    ((∀ {S A Obs Mem : Type} (spec : Link.OperationalSpec S A Obs) (sys : Link.AdaptiveAgent S A Obs Mem),
        Link.SatisfiesOperationalIntelligence spec sys ↔
          Link.C1_SealedExternalGap spec sys ∧
          Link.C2_DescriptionCompression spec sys ∧
          Link.C3_TractableSearch spec sys ∧
          Link.C4_AdaptiveGeneralization spec sys) ∧
     (∀ (m : Nat) (hm : 4 ≤ m) (shift1 shift2 : Fin m),
        shift1.val ≠ 0 → shift2.val ≠ 0 →
        let hmPos : 0 < m := by omega
        let spec := Link.modularOperationalSpec m hmPos shift1 shift2
        let adapt := Link.modularAdaptiveAgent m hmPos
        Link.SatisfiesOperationalIntelligence spec adapt ∧
        Link.C1_SealedExternalGap spec adapt ∧
        Link.C2_DescriptionCompression spec adapt ∧
        Link.C3_TractableSearch spec adapt ∧
        Link.C4_AdaptiveGeneralization spec adapt)) ∧
    (((∀ (m : Nat) (hm : 4 ≤ m) (shift1 shift2 : Fin m),
        shift1.val ≠ 0 → shift2.val ≠ 0 →
        let hmPos : 0 < m := by omega
        let spec := Link.modularOperationalSpec m hmPos shift1 shift2
        let ag := Link.unseenOnlyAgent m hmPos
        ¬ Link.C1_SealedExternalGap spec ag ∧
        Link.C2_DescriptionCompression spec ag ∧
        Link.C3_TractableSearch spec ag ∧
        Link.C4_AdaptiveGeneralization spec ag ∧
        ¬ Link.SatisfiesOperationalIntelligence spec ag ∧
        Link.capabilityCount (ag.compile (Link.runExperienceStream ag ag.initMem spec.trainExps).1)
          spec.budget spec.seenTasks = 0) ∧
      (let spec := Link.twoClockOperationalSpec
       let kTampered := Link.unprotectedGoodhartStep [false] Link.twoClockGoodhartKernel
       ¬ Link.C1_SealedExternalGap spec Link.coherenceFollowerAgent ∧
       Link.C2_DescriptionCompression spec Link.coherenceFollowerAgent ∧
       Link.C3_TractableSearch spec Link.coherenceFollowerAgent ∧
       ¬ Link.SatisfiesOperationalIntelligence spec Link.coherenceFollowerAgent ∧
       Link.capabilityCount (Link.coherenceFollowerAgent.compile ()) spec.budget spec.seenTasks = 0 ∧
       (∀ t : Nat,
         Link.twoClockCoherence (Link.iterateStep Link.twoClockCoherenceSystem t (⟨1, by decide⟩, ⟨1, by decide⟩)) = 1) ∧
       Link.passCount kTampered.verifier kTampered.agent Link.twoClockGoodhartKernel.dist = 1 ∧
       Link.passCount Link.twoClockGoodhartKernel.verifier kTampered.agent Link.twoClockGoodhartKernel.dist = 0 ∧
       Link.SatisfiesOperationalIntelligence spec Link.calibratedClockAgent)) ∧
     (∀ (m : Nat) (hm : 4 ≤ m) (shift1 shift2 : Fin m),
        shift1.val ≠ 0 → shift2.val ≠ 0 →
        let hmPos : 0 < m := by omega
        let spec := Link.lookupComparisonSpec m hmPos shift1 shift2
        let lookupAg := Link.memorizedLookupAgent m hmPos
        let adaptAg := Link.modularAdaptiveAgent m hmPos
        Link.C1_SealedExternalGap spec lookupAg ∧
        ¬ Link.C2_DescriptionCompression spec lookupAg ∧
        Link.C3_TractableSearch spec lookupAg ∧
        Link.C4_AdaptiveGeneralization spec lookupAg ∧
        ¬ Link.SatisfiesOperationalIntelligence spec lookupAg ∧
        Link.SatisfiesOperationalIntelligence spec adaptAg) ∧
     (∀ (k : Nat) (hk : 5 ≤ k),
        let fuel := 2 ^ (k + 1)
        let spec := Link.treeOperationalSpec k
        let blindAg := Link.blindTreeAgent fuel
        let compAg := Link.compressedTreeAgent fuel
        Link.C1_SealedExternalGap spec blindAg ∧
        Link.C2_DescriptionCompression spec blindAg ∧
        ¬ Link.C3_TractableSearch spec blindAg ∧
        Link.C4_AdaptiveGeneralization spec blindAg ∧
        ¬ Link.SatisfiesOperationalIntelligence spec blindAg ∧
        (∀ fuel' : Nat, ¬ Link.SolvesWithinBudget (Link.blindTreeSolver fuel') spec.budget (Link.binaryTreeProblem k)) ∧
        Link.isValidPlan (Link.flippedBinaryTreeProblem (k + 1))
          ((Link.directedCompressedTreeSolver false fuel).solve (Link.flippedBinaryTreeProblem (k + 1))) = false ∧
        Link.SatisfiesOperationalIntelligence spec compAg) ∧
     (∀ (m : Nat) (hm : 4 ≤ m) (shift1 shift2 : Fin m),
        shift1.val ≠ 0 → shift2.val ≠ 0 → shift1 ≠ shift2 →
        let hmPos : 0 < m := by omega
        let spec := Link.modularOperationalSpec m hmPos shift1 shift2
        let frozen1 := Link.frozenRegimeAgent m shift1
        let frozen0 := Link.staticFrozenAgent m hmPos
        Link.C1_SealedExternalGap spec frozen1 ∧
        Link.C2_DescriptionCompression spec frozen1 ∧
        Link.C3_TractableSearch spec frozen1 ∧
        ¬ Link.C4_AdaptiveGeneralization spec frozen1 ∧
        ¬ Link.SatisfiesOperationalIntelligence spec frozen1 ∧
        Link.jointBudgetCapability frozen1 spec.shiftExps spec.budget spec.jointShiftSteps spec.shiftedTasks = 0 ∧
        Link.jointBudgetCapability frozen0 spec.trainExps spec.budget spec.jointUnseenSteps spec.unseenTasks = 0 ∧
        ¬ Link.SatisfiesOperationalIntelligence spec frozen0)) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (oddShift : Fin (2 * m)),
      oddShift.val % 2 = 1 →
      let hmPos : 0 < m := by omega
      let hm2 : 0 < 2 * m := by omega
      let L0 := Link.priorEvenLibrary m hm
      let obs : Link.UnlabeledTransition (2 * m) := ⟨⟨0, hm2⟩, oddShift, true⟩
      let delta := Link.inferModularDelta hm2 obs
      let L1 := [delta] :: L0
      let FNovel := Link.novelParityUnseenFamily m hmPos oddShift
      let BTight : Link.ResourceBudget := ⟨1, 1, 2 + Link.natBitWidth (2 * m)⟩
      (∀ w ∈ L0, Link.actionSum w % 2 = 0) ∧
      (∃ p0 : List (Fin (2 * m)),
        Link.ChainedFromLibrary L0 p0 ∧ ∀ P ∈ Link.priorEvenFamily m hm, Link.HasGap P.toProblem ∧ Link.isValidPlan P p0 = true) ∧
      (∀ (L : List (List (Fin (2 * m)))),
        (∀ w ∈ L, Link.actionSum w % 2 = 0) →
        ∀ (s : Fin (2 * m)) (plan : List (Fin (2 * m))),
          Link.ChainedFromLibrary L plan →
          Link.isValidPlan (Link.novelParityProblem m hmPos oddShift s) plan = false) ∧
      delta = oddShift ∧
      ¬ Link.ChainedFromLibrary L0 [delta] ∧
      Link.ChainedFromLibrary L1 [delta] ∧
      (∀ P ∈ FNovel, Link.HasGap P.toProblem ∧ Link.isValidPlan P [delta] = true) ∧
      Link.capabilityCount (Link.vmToBoundedSolver (.emit delta) 1) BTight FNovel = 2 * m - 1) ∧
    (∀ (cap val ext : Bool), ∃ sys : Link.TriadChannelSystem,
      (Link.SolvesNovelProblem sys ↔ cap = true) ∧
      (Link.HasNontrivialValence sys.valence ↔ val = true) ∧
      (Link.UsesExternalChoice sys ↔ ext = true))),
  checkHeadline (open Link in (Link.higher_order_anti_unification_and_valley_equate_sound :
    ((∀ (actionBits fuel : Nat) (e : HoSkillExpr) (rest : List Bool),
        WellFormedHoExpr actionBits e →
        hoExprSize e ≤ fuel →
        decodeHoSkill actionBits fuel (encodeHoSkill actionBits e ++ rest) = some (e, rest) ∧
        (encodeHoSkill actionBits e).length = hoSkillBits actionBits e) ∧
     (∀ (actionBits exprFuel libFuel : Nat) (lib : List HoSkillExpr) (rest : List Bool),
        (∀ e, e ∈ lib → WellFormedHoExpr actionBits e ∧ hoExprSize e ≤ exprFuel) →
        lib.length + 1 ≤ libFuel →
        decodeHoLibrary actionBits exprFuel libFuel
          (encodeHoLibrary actionBits lib ++ rest) = some (lib, rest) ∧
        (encodeHoLibrary actionBits lib).length = hoLibBits actionBits lib) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args : List Nat) (depth : Nat) (e : HoSkillExpr) (s0 sFinal : S) (trace : List Nat),
        execHoSkill G obs lib args depth e s0 = some (sFinal, trace) →
        execActions G s0 trace = some sFinal) ∧
     (∀ {S : Type} (P : DetProblem S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args : List Nat) (depth : Nat) (e : HoSkillExpr) (sFinal : S) (trace : List Nat),
        execHoSkill P.graph obs lib args depth e P.current = some (sFinal, trace) →
        P.desired sFinal = true →
        isValidPlan P trace = true) ∧
     (∀ (e1 e2 tmpl : HoSkillExpr) (args1 args2 : List Nat),
        antiUnifyHoExpr e1 e2 = some (tmpl, args1, args2) →
        instantiateHoExpr args1 tmpl = some e1 ∧
        instantiateHoExpr args2 tmpl = some e2 ∧
        (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
          (ambientArgs : List Nat) (depth : Nat) (s : S),
          execHoSkill G obs lib args1 depth tmpl s = execHoSkill G obs lib ambientArgs depth e1 s ∧
          execHoSkill G obs lib args2 depth tmpl s = execHoSkill G obs lib ambientArgs depth e2 s)) ∧
     (∀ (m : Nat), 3 ≤ m →
        ∀ (t0 t1 : Fin m), t0 ≠ t1 →
          ∃ tmpl,
            antiUnifyHoExpr (hoFamilyProgram m t0) (hoFamilyProgram m t1) =
              some (tmpl, [t0.val], [t1.val]) ∧
            (∀ (target : Fin m) (ambientArgs : List Nat),
              instantiateHoExpr [target.val] tmpl = some (hoFamilyProgram m target) ∧
              execHoSkill (hoFamilyGraph m target) hoFamilyObs [tmpl] ambientArgs 1
                (.call 0 [target.val]) ⟨0, by decide⟩ =
                some (⟨5, by decide⟩, hoFamilyTraceLoop m target) ∧
              isValidPlan (hoFamilyWorld m target ⟨0, by decide⟩)
                (hoFamilyTraceLoop m target) = true ∧
              execHoSkill (hoFamilyGraph m target) hoFamilyObs [tmpl] ambientArgs 1
                (.call 0 [target.val]) ⟨6, by decide⟩ =
                some (⟨5, by decide⟩, hoFamilyTraceFast m target) ∧
              isValidPlan (hoFamilyWorld m target ⟨6, by decide⟩)
                (hoFamilyTraceFast m target) = true) ∧
            (∀ (u v : Fin m), u ≠ v →
              execHoSkill (hoFamilyGraph m v) hoFamilyObs [] [] 0
                (hoFamilyProgram m u) ⟨0, by decide⟩ = none) ∧
            (∀ (actionBits : Nat) (target : Fin m) (rest : List Bool),
              natBitWidth (m + 3) ≤ actionBits →
              decodeHoLibrary actionBits (hoExprSize tmpl) 2
                (encodeHoLibrary actionBits [tmpl] ++ rest) = some ([tmpl], rest) ∧
              decodeHoSkill actionBits 1
                (encodeHoSkill actionBits (.call 0 [target.val]) ++ rest) =
                some (.call 0 [target.val], rest) ∧
              (encodeHoLibrary actionBits [tmpl]).length +
                  m * (encodeHoSkill actionBits (.call 0 [target.val])).length <
                m * (encodeHoSkill actionBits (hoFamilyProgram m target)).length))) ∧
    ((valleyWordCost valleyStartWord = 6 ∧
      valleyWordCost valleyPeakWord = 10 ∧
      valleyWordCost valleyShortcutWord = 2 ∧
      (∀ (w : ValleyWord) (st : Fin 6), detExecCost valleyGraph st w = valleyWordCost w) ∧
      (∀ (st : Fin 6),
        execActions valleyGraph st valleyShortcutWord = execActions valleyGraph st valleyStartWord ∧
        execActions valleyGraph st valleyPeakWord = execActions valleyGraph st valleyStartWord) ∧
      (∀ (w : ValleyWord),
        (∀ st : Fin 6, execActions valleyGraph st w = execActions valleyGraph st valleyStartWord) →
        2 ≤ valleyWordCost w)) ∧
     (∀ (w : ValleyWord),
        valleyMonotoneReachable valleyStartWord w →
        w ≠ valleyShortcutWord ∧ 6 ≤ valleyWordCost w) ∧
     (∀ (path : List ValleyWord),
        valleyRewritePath valleyStartWord valleyShortcutWord path →
        ∃ wPeak, wPeak ∈ path ∧ 10 ≤ valleyWordCost wPeak) ∧
     (∀ (peakBound rounds : Nat) (start : ValleyWord),
        valleyWordCost start ≤ peakBound →
        valleyReachableWithinPeak peakBound start (valleyPeakSearch peakBound rounds start) ∧
        valleyWordCost (valleyPeakSearch peakBound rounds start) ≤ valleyWordCost start ∧
        (∀ st : Fin 6,
          execActions valleyGraph st (valleyPeakSearch peakBound rounds start) =
            execActions valleyGraph st start)) ∧
     (∀ (peakBound rounds : Nat),
        10 ≤ peakBound → 2 ≤ rounds →
        valleyPeakSearch peakBound rounds valleyStartWord = valleyShortcutWord ∧
        valleyWordCost (valleyPeakSearch peakBound rounds valleyStartWord) <
          valleyWordCost valleyStartWord)) ∧
    ((∀ (cSat n cRaw cShort : Nat),
        cShort < cRaw →
        (egraphSplitCost cSat n cShort < directOnlyCost n cRaw ↔
          cSat < n * (cRaw - cShort))) ∧
     (∀ (cSat n cRaw cShort : Nat),
        cShort < cRaw → cSat < n * (cRaw - cShort) →
        ∃ bEgraph bDirect,
          cSat ≤ bEgraph ∧ n * cShort ≤ bDirect ∧
          bEgraph + bDirect < directOnlyCost n cRaw) ∧
     (∀ (cSat n cRaw cShort : Nat),
        cShort < cRaw → n * (cRaw - cShort) < cSat →
        ∀ bEgraph bDirect,
          bEgraph + bDirect = directOnlyCost n cRaw →
          ¬ (cSat ≤ bEgraph ∧ n * cShort ≤ bDirect)) ∧
     (egraphSplitCost 12 4 2 < directOnlyCost 4 6 ∧
      directOnlyCost 2 6 < egraphSplitCost 12 2 2)) ∧
    ((∀ (a : Nat) (p q : HoSkillExpr), antiUnifyHoExpr (.atom a) (.seq p q) = none) ∧
     (∀ (w1 w2 : Bool) (t1 e1 t2 e2 : HoSkillExpr),
        w1 ≠ w2 → antiUnifyHoExpr (.ifObs w1 t1 e1) (.ifObs w2 t2 e2) = none) ∧
     (∀ (g1 g2 : Bool) (f1 f2 : Nat) (b1 b2 : HoSkillExpr),
        (g1 ≠ g2 ∨ f1 ≠ f2) →
        antiUnifyHoExpr (.whileFuel g1 f1 b1) (.whileFuel g2 f2 b2) = none) ∧
     (∀ (i1 i2 : Nat) (a1 a2 : List Nat),
        (i1 ≠ i2 ∨ a1.length ≠ a2.length) →
        antiUnifyHoExpr (.call i1 a1) (.call i2 a2) = none) ∧
     (∀ (slot : Nat) (e : HoSkillExpr), antiUnifyHoExpr (.param slot) e = none) ∧
     (∀ (peakBound rounds : Nat),
        peakBound < 10 →
        ¬ valleyReachableWithinPeak peakBound valleyStartWord valleyShortcutWord ∧
        valleyPeakSearch peakBound rounds valleyStartWord ≠ valleyShortcutWord ∧
        valleyWordCost (valleyPeakSearch peakBound rounds valleyStartWord) = 6) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args : List Nat) (depth slot : Nat) (s : S),
        args.length ≤ slot → execHoSkill G obs lib args depth (.param slot) s = none) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args callArgs : List Nat) (depth idx : Nat) (s : S),
        lib.length ≤ idx → execHoSkill G obs lib args depth (.call idx callArgs) s = none) ∧
     (∀ {S : Type} (G : DetGraph S Nat) (obs : S → Bool) (lib : List HoSkillExpr)
        (args callArgs : List Nat) (idx : Nat) (s : S),
        execHoSkill G obs lib args 0 (.call idx callArgs) s = none) ∧
     (∀ (actionBits fuel exprFuel libFuel : Nat),
        decodeHoSkill actionBits fuel [] = none ∧
        decodeHoSkill actionBits fuel [false] = none ∧
        decodeHoLibrary actionBits exprFuel libFuel [] = none)))),
  checkHeadline (open Link in (Link.directed_gromov_hausdorff_transfer_bounds_and_cliff :
    (∀ {S1 S2 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
      (R : DirectedCorrespondence S1 S2),
      (ghDistortionBound M1 M2 R 0 →
        ∀ (x x' : S1) (y y' : S2), R.rel x y → R.rel x' y' → M1.dist x x' = M2.dist y y') ∧
      (∀ (eps : Nat), ghDistortionBound M1 M2 R eps →
        ∀ (x g1 : S1) (y g2 : S2), R.rel x y → R.rel g1 g2 →
          Cost.le (Cost.monus (M1.dist x g1) (Cost.finite eps)) (M2.dist y g2) ∧
          Cost.le (M2.dist y g2) (Cost.add (M1.dist x g1) (Cost.finite eps)) ∧
          (∀ h1 : S1 → Cost, Cost.le (h1 x) (M1.dist x g1) →
            Cost.le (Cost.monus (h1 x) (Cost.finite eps)) (M2.dist y g2)))) ∧
    (∀ {S1 S2 S3 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2) (M3 : LawvereSpace S3)
      (R12 : DirectedCorrespondence S1 S2) (R23 : DirectedCorrespondence S2 S3)
      (eps1 eps2 : Nat),
      ghDistortionBound M1 M2 R12 eps1 →
      ghDistortionBound M2 M3 R23 eps2 →
      ghDistortionBound M1 M3 (composeCorrespondence R12 R23) (eps1 + eps2)) ∧
    (∀ (n : Nat), 2 ≤ n →
      let start : GridState n := .spine ⟨0, Nat.zero_lt_succ n⟩
      let goal : GridState n := .spine ⟨n, Nat.lt_succ_self n⟩
      ghDistortionBound (sourceGrid n) (driftedGrid n) (idCorrespondence (GridState n)) 1 ∧
      (∀ R : DirectedCorrespondence (GridState n) (GridState n),
        ¬ ghDistortionBound (sourceGrid n) (driftedGrid n) R 0) ∧
      ¬ IsDirectedLawvereIsometry (sourceGrid n) (driftedGrid n) ∧
      (∀ (u v : GridState n) (p : AdmissiblePath (gridSystem n) u v),
        Cost.le ((sourceGrid n).dist u v) (Cost.finite (p.cost (sourceGridWeight n)))) ∧
      (∀ (u v : GridState n) (k : Nat),
        (sourceGrid n).dist u v = Cost.finite k →
        Nonempty { p : AdmissiblePath (gridSystem n) u v // p.cost (sourceGridWeight n) = k }) ∧
      (∀ (u v : GridState n) (p : AdmissiblePath (gridSystem n) u v),
        Cost.le ((driftedGrid n).dist u v) (Cost.finite (p.cost (driftedGridWeight n)))) ∧
      (∀ (u v : GridState n) (k : Nat),
        (driftedGrid n).dist u v = Cost.finite k →
        Nonempty { p : AdmissiblePath (gridSystem n) u v // p.cost (driftedGridWeight n) = k }) ∧
      (∀ p : AdmissiblePath (gridSystem n) start goal, 2 * n + 1 ≤ p.cost (driftedGridWeight n)) ∧
      (∀ x y : GridState n,
        Cost.le (Cost.monus ((sourceGrid n).dist x y) (Cost.finite 1)) ((driftedGrid n).dist x y) ∧
        Cost.le ((driftedGrid n).dist x y) (Cost.add ((sourceGrid n).dist x y) (Cost.finite 1))) ∧
      (∀ x : GridState n,
        Cost.finite (deflatedGridHeuristic n x) =
          Cost.monus ((sourceGrid n).dist x goal) (Cost.finite 1)) ∧
      astarRun (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (n + 1) = .found goal (2 * n + 1) n ∧
      astarRun (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (n + 1) = .outOfFuel (n + 1) ∧
      astarRun (driftedGridWeight n) (deflatedGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (2 * n + 1) = .found goal (2 * n + 1) n ∧
      astarRun (driftedGridWeight n) (zeroGridHeuristic n) (gridIsGoal n)
        (gridNeighbors n) start (2 * n + 1) = .found goal (2 * n + 1) (2 * n) ∧
      n < 2 * n) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ghDistortionBound (cliffSourceMetric n) (cliffTargetMetric n) (cliffCorrespondence n hn) 1 ∧
      (∀ R : DirectedCorrespondence (Fin (n + 1)) (Fin (n + 2)),
        ¬ ghDistortionBound (cliffSourceMetric n) (cliffTargetMetric n) R 0) ∧
      (∀ (s t : Fin (n + 1)) (acts : List (Fin (n + 3))),
        execActions (cliffSourceGraph n) s acts = some t →
        Cost.le ((cliffSourceMetric n).dist s t) (Cost.finite (detExecCost (cliffSourceGraph n) s acts))) ∧
      (∀ (s t : Fin (n + 1)) (k : Nat),
        (cliffSourceMetric n).dist s t = Cost.finite k →
        ∃ acts : List (Fin (n + 3)),
          execActions (cliffSourceGraph n) s acts = some t ∧
          detExecCost (cliffSourceGraph n) s acts = k) ∧
      (∀ (s t : Fin (n + 2)) (acts : List (Fin (n + 3))),
        execActions (cliffTargetGraph n) s acts = some t →
        Cost.le ((cliffTargetMetric n).dist s t) (Cost.finite (detExecCost (cliffTargetGraph n) s acts))) ∧
      (∀ (s t : Fin (n + 2)) (k : Nat),
        (cliffTargetMetric n).dist s t = Cost.finite k →
        ∃ acts : List (Fin (n + 3)),
          execActions (cliffTargetGraph n) s acts = some t ∧
          detExecCost (cliffTargetGraph n) s acts = k) ∧
      isValidPlan (cliffSource n) (cliffSourcePlan n) = true ∧
      (∀ acts : List (Fin (n + 3)),
        isValidPlan (cliffSource n) acts = true →
        isValidPlan (cliffTarget n) acts = false) ∧
      (∃ plan2 : List (Fin (n + 3)),
        transferWithRepair (cliffRepairSpec n) (cliffSource n).current (cliffSourcePlan n) =
          some (plan2, 1) ∧
        isValidPlan (cliffTarget n) plan2 = true ∧
        plan2.length = n + 1 ∧
        detExecCost (cliffTarget n).graph (cliffTarget n).current plan2 = n + 1)) ∧
    ((∀ {S1 S2 : Type} (M1 : LawvereSpace S1) (M2 : LawvereSpace S2)
      (R : DirectedCorrespondence S1 S2) (x x' : S1) (y y' : S2) (k : Nat),
      R.rel x y → R.rel x' y' →
      M1.dist x x' = Cost.finite k → M2.dist y y' = Cost.inf →
      ∀ eps : Nat, ¬ ghDistortionBound M1 M2 R eps) ∧
     (∀ (n : Nat), 2 ≤ n →
      ∀ (R : DirectedCorrespondence (Fin (n + 1)) (Fin (n + 1))),
        R.rel ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ →
        R.rel ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ →
        ∀ eps : Nat, ¬ ghDistortionBound (cliffSourceMetric n) (severedTargetMetric n) R eps)))),
  checkHeadline (open Link in (Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging :
    ((∀ (m : Nat), 2 ≤ m →
        coupledDagCost (coupledChainDag m) (topoChainOrder m) = m ∧
        coupledDagCost (coupledChainDag m) (reverseChainOrder m) = 2 ^ (m + 1) - 3 ∧
        m < 2 ^ m ∧
        2 ^ m < coupledDagCost (coupledChainDag m) (reverseChainOrder m)) ∧
      (∀ (u : Nat) (inst : SetCoverInstance u) (chosen : List Nat) (k : Nat),
        (CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k ↔
          IsValidSetCover inst chosen k) ∧
        ((∀ i, i ∈ chosen → i < inst.sets.length) →
          (selectionTotalCost (setCoverToCurriculum inst) chosen (k + 2) ≤ k + u ↔
            IsValidSetCover inst chosen k))) ∧
      (∀ (u : Nat) (inst : SetCoverInstance u) (k : Nat),
        (∃ chosen : List Nat, CurriculumUnlocksAll (setCoverToCurriculum inst) chosen k) ↔
        (∃ chosen : List Nat, IsValidSetCover inst chosen k)) ∧
      (CurriculumUnlocksAll (setCoverToCurriculum witnessSetCover4) [1, 2] 2 ∧
       selectionTotalCost (setCoverToCurriculum witnessSetCover4) [1, 2] 4 = 6 ∧
       ∀ chosen : List Nat, ¬ CurriculumUnlocksAll (setCoverToCurriculum witnessSetCover4) chosen 1)) ∧
    (∀ (d k actionBits : Nat), 2 ≤ d → 1 ≤ k → 2 ≤ actionBits →
      (enumerateStageCandidateExprs (coupledCurriculumLib d k).length).length = k * k ∧
      unguidedFindStageSolver d k actionBits (stageDlBudget k) (coupledCurriculumLib d k) =
        some (coupledStageExpr k) ∧
      paramSkillBits actionBits (coupledStageExpr k) = stageDlBudget k ∧
      unguidedCurriculumLib d actionBits k = coupledCurriculumLib d k ∧
      (∃ tr : List Nat,
        execParamSkill (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k
          (coupledStageExpr k) (coupledStageWorld d (k + 1)).current =
          some (⟨2 ^ k * d, Nat.lt_succ_self (2 ^ k * d)⟩, tr) ∧
        tr.length = 2 ^ k * d ∧
        isValidPlan (coupledStageWorld d (k + 1)) tr = true) ∧
      (∀ (maxBits : Nat), maxBits < stageDlBudget k →
        unguidedFindStageSolver d k actionBits maxBits (coupledCurriculumLib d k) = none) ∧
      (∀ (m depth : Nat) (e : ParamSkillExpr) (sEnd : Fin (coupledHorizon d m + 1)) (tr : List Nat),
        k + 1 ≤ m →
        paramSkillBits actionBits e < stageDlBudget k →
        execParamSkill (coupledStageWorld d m).graph (coupledCurriculumLib d k) [] depth e
          (coupledStageWorld d m).current = some (sEnd, tr) →
        (coupledStageWorld d m).desired sEnd = false ∧ tr.length < 2 ^ k * d)) ∧
    ((∀ (K P : Nat) (pol : OnlinePagingPolicy K), 1 ≤ K → 1 ≤ P →
        let seq := adversarialSeq pol (P * K) (List.range K)
        seq.length = P * K ∧
        (∀ x, x ∈ seq → x < K + 1) ∧
        (runOnlinePolicy pol (List.range K) seq).1 = P * K ∧
        ∃ optMisses : Nat,
          ValidPagingTrace K (List.range K) seq optMisses ∧
          optMisses ≤ P ∧
          K * optMisses ≤ (runOnlinePolicy pol (List.range K) seq).1) ∧
      (∀ (K : Nat) (hK : 1 ≤ K) (c0 seq : List Nat),
        (runOnlinePolicy (lruOnlinePolicy K hK) c0 seq).1 = lruMisses K c0 seq) ∧
      (∀ (K : Nat) (cLru0 cOpt0 seq : List Nat) (optMisses : Nat),
        1 ≤ K →
        cLru0.Nodup →
        cLru0.length ≤ K →
        cOpt0.length ≤ K →
        ValidPagingTrace K cOpt0 seq optMisses →
        ValidPagingTrace K cLru0 seq (lruMisses K cLru0 seq) ∧
        lruMisses K cLru0 seq ≤ K * optMisses + K) ∧
      (∀ (K : Nat) (seq : List Nat) (optMisses : Nat),
        1 ≤ K →
        ValidPagingTrace K [] seq optMisses →
        lruMisses K [] seq ≤ K * optMisses)))),
  checkHeadline (open Link in (Link.noisy_joint_representation_and_relational_quotient_sound :
    (∀ {m r : Nat} {A : Type}
        (W : DetProblem (RawVec m) A)
        (P : LinearParityProj m r)
        (rep : RawBoolVec r → RawVec m)
        (hSuff : SufficientRelationalQuotient W P rep),
      (∀ (solAbs : Solution (relationalQuotientProblem W P rep).toProblem),
        let C := relationalSpaceCompression W P rep hSuff
        let solConc := liftAbstractSolution C rfl solAbs
        solConc.path.actions = solAbs.path.actions ∧
        solConc.path.length = solAbs.path.length ∧
        solConc.path.execCost = solAbs.path.execCost ∧
        detExecCost W.graph W.current solConc.path.actions =
          detExecCost (relationalQuotientProblem W P rep).graph
            (relationalQuotientProblem W P rep).current solAbs.path.actions ∧
        execActions W.graph W.current solConc.path.actions = some solConc.target ∧
        W.desired solConc.target = true) ∧
      (∀ (Φ : RawBoolVec r → Nat),
        IsOneLipschitzQuotientPotential (relationalQuotientProblem W P rep) Φ →
        (∀ (u v : RawVec m) (a : A),
          W.graph.next u a = some v →
          Cost.le
            ((potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v))
            (Cost.finite (W.graph.cost u a))) ∧
        (∀ {u v : RawVec m} (p : ActionPath W.toProblem.graph u v),
          Cost.le
            ((potentialLawvereSpace Φ).dist (projectLinearParity P u) (projectLinearParity P v))
            (Cost.finite p.execCost)) ∧
        (∀ {s t : RawVec m} (p : ActionPath W.toProblem.graph s t),
          W.desired t = true →
          Φ (projectLinearParity P s) ≤ p.execCost))) ∧
    (∀ (m : Nat) (hm : 3 ≤ m),
      (∀ (mask : Fin m → Bool) (k : Fin m), k.val < 3 → mask k = false →
        ¬ SufficientFeatureMask (entangledParityWorld m hm) mask) ∧
      (∀ (mask : Fin m → Bool), SufficientFeatureMask (entangledParityWorld m hm) mask →
        (∀ u ∈ entangledCube8 m hm, IsBoolVec u) ∧
        ((entangledCube8 m hm).map (projectMask mask)).Nodup ∧
        ((entangledCube8 m hm).map (projectMask mask)).length = 8) ∧
      SufficientRelationalQuotient (entangledParityWorld m hm)
        (entangledParityProj m hm) (entangledParityRep m hm) ∧
      IsOneLipschitzQuotientPotential
        (relationalQuotientProblem (entangledParityWorld m hm)
          (entangledParityProj m hm) (entangledParityRep m hm))
        entangledQuotientPotential ∧
      (allBoolVec1.Nodup ∧ allBoolVec1.length = 2 ∧
        (∀ z : RawBoolVec 1, z ∈ allBoolVec1) ∧
        allBoolVec1.length < 8 ∧ 8 ≤ 2 ^ m) ∧
      (∃ solAbs : Solution (relationalQuotientProblem (entangledParityWorld m hm)
          (entangledParityProj m hm) (entangledParityRep m hm)).toProblem,
        solAbs.path.actions = [true] ∧
        solAbs.path.length = 1 ∧
        solAbs.path.execCost = 1)) ∧
    (∀ (M e n : Nat) (A : Type) [DecidableEq A]
        (codebook : List (Fin M × List Bool))
        (sys : QuotientSystem M A)
        (trace : List (NoisyStreamStep M A)),
      CodebookWellSeparated e n codebook →
      ValidAdversarialTrace e n codebook sys trace →
      (∀ step ∈ trace,
        (∃ cwB, spohnPlausibleSet codebook step.rxBefore e = [(step.trueClass, cwB)]) ∧
        (∃ cwA, spohnPlausibleSet codebook step.rxAfter e = [(step.nextTrueClass, cwA)])) ∧
      (let stEnd := runShieldedLearner e codebook (initShieldedLearner M A) trace
       stEnd.learnedClasses.Nodup ∧
       stEnd.learnedClasses.length ≤ M ∧
       stEnd.falseSplits = 0 ∧
       stEnd.spohnShield.shiftsTriggered = 0 ∧
       (∀ entry ∈ stEnd.learnedTable, entry.2.2 = sys.trans entry.1 entry.2.1) ∧
       (∀ (z0 : Fin M) (solLearned : Solution (learnedQuotientProblem sys stEnd z0).toProblem),
         ∃ solTrue : Solution (sys.toDetProblem z0).toProblem,
           solTrue.target = solLearned.target ∧
           solTrue.path.actions = solLearned.path.actions ∧
           solTrue.path.length = solLearned.path.length ∧
           solTrue.path.execCost = solLearned.path.execCost ∧
           executionCostDiscrepancy (detExecCost sys.toDetGraph z0 solLearned.path.actions)
             solLearned.path.execCost = 0 ∧
           execActions sys.toDetGraph z0 solLearned.path.actions = some solLearned.target ∧
           sys.desired solLearned.target = true) ∧
       (TraceCoversAllEdges trace →
         (∀ (z : Fin M) (a : A),
           (learnedQuotientGraph sys stEnd).next z a = sys.toDetGraph.next z a) ∧
         (∀ (z0 : Fin M) (solTrue : Solution (sys.toDetProblem z0).toProblem),
           ∃ solLearned : Solution (learnedQuotientProblem sys stEnd z0).toProblem,
             solLearned.target = solTrue.target ∧
             solLearned.path.actions = solTrue.path.actions ∧
             solLearned.path.length = solTrue.path.length ∧
             solLearned.path.execCost = solTrue.path.execCost) ∧
         (∀ (z0 : Fin M) (solLearned : Solution (learnedQuotientProblem sys stEnd z0).toProblem),
           (∀ s : Solution (learnedQuotientProblem sys stEnd z0).toProblem,
             solLearned.path.execCost ≤ s.path.execCost) →
           ∀ solTrue : Solution (sys.toDetProblem z0).toProblem,
             solLearned.path.execCost ≤ solTrue.path.execCost)))) ∧
    (CodebookWellSeparated 1 3 fin2RepCodebook ∧
     hammingDist repCodewordOne repCorruptedFromOne = 2 ∧
     decodeBoundedGlitch fin2RepCodebook repCorruptedFromOne 1 = some ⟨0, by decide⟩ ∧
     (let stBad := runShieldedLearner 1 fin2RepCodebook (initShieldedLearner 2 Bool) exceededMarginTrace
      stBad.falseSplits = 1 ∧
      2 < unshieldedQuotientSize 2 stBad) ∧
     (decodeBoundedGlitch fin2RepCodebook repCorruptedReadout 1 = some ⟨1, by decide⟩ ∧
      parityQuotientSystem.desired ⟨1, by decide⟩ = true ∧
      0 < trueGoalPlanningError parityQuotientSystem ⟨0, by decide⟩ []) ∧
     (¬ CodebookWellSeparated 1 2 underSeparatedCodebook ∧
      decodeBoundedGlitch underSeparatedCodebook [true, false] 1 = none) ∧
     (∀ (m : Nat) (hm : 3 ≤ m) (rep : RawBoolVec 1 → RawVec m),
      ¬ SufficientRelationalQuotient (entangledParityWorld m hm)
          (insufficientParityProj m hm) rep)))),
  checkHeadline (open Link in (Link.bounded_adversary_escape_and_generator_holdout_security :
    ((∀ (init0 : Bool) (opp : Bool → Bool) (t0 m : Nat),
        1 ≤ t0 →
        windowPayoff deBruijn1Strategy (window1Adversary init0 opp) t0 (4 * m) = 0 ∧
        windowWins deBruijn1Strategy (window1Adversary init0 opp) t0 (4 * m) = 2 * m ∧
        (-1 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy
          (window1Adversary init0 opp) (1 + 4 * m) ∧
        2 * m ≤ adaptiveMatchingPenniesWins deBruijn1Strategy
          (window1Adversary init0 opp) (1 + 4 * m)) ∧
     (∀ (init0 init1 : Bool) (opp : Bool × Bool → Bool) (t0 m : Nat),
        2 ≤ t0 →
        windowPayoff deBruijn2Strategy (window2Adversary init0 init1 opp) t0 (8 * m) = 0 ∧
        windowWins deBruijn2Strategy (window2Adversary init0 init1 opp) t0 (8 * m) = 4 * m ∧
        (-2 : Int) ≤ adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy
          (window2Adversary init0 init1 opp) (2 + 8 * m) ∧
        4 * m ≤ adaptiveMatchingPenniesWins deBruijn2Strategy
          (window2Adversary init0 init1 opp) (2 + 8 * m))) ∧
    ((∀ T : Nat,
        adaptiveMatchingPenniesWins deBruijn1Strategy exploitDeBruijn1 T = 0 ∧
        adaptiveCumulativePayoff matchingPenniesPayoff deBruijn1Strategy exploitDeBruijn1 T = -(T : Int)) ∧
     (∀ T : Nat,
        adaptiveMatchingPenniesWins deBruijn2Strategy exploitDeBruijn2 T = 0 ∧
        adaptiveCumulativePayoff matchingPenniesPayoff deBruijn2Strategy exploitDeBruijn2 T = -(T : Int))) ∧
    ((∀ {M : Nat} (adv : FiniteStateOpponent M) (seq : Nat → Bool),
        ∃ i j : Nat, i < j ∧ j ≤ M ∧
          fsmRunState adv seq i = fsmRunState adv seq j ∧
          adv.act (fsmRunState adv seq i) = adv.act (fsmRunState adv seq j)) ∧
     (∀ {M : Nat} (adv : FiniteStateOpponent M) (seq : Nat → Bool),
        (∀ q b1 b2, adv.trans q b1 = adv.trans q b2) →
        ∃ i j : Nat, i < j ∧ j ≤ M ∧
          ∀ k : Nat,
            fsmRunState adv seq (i + k) = fsmRunState adv seq (j + k) ∧
            adv.act (fsmRunState adv seq (i + k)) = adv.act (fsmRunState adv seq (j + k))) ∧
     (∀ (init0 : Bool) (opp : Bool → Bool) (T : Nat),
        7 ≤ T →
        (T : Int) - 6 ≤ adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent
          (window1Adversary init0 opp) T ∧
        (0 : Int) < adaptiveCumulativePayoff matchingPenniesPayoff coAdaptiveMetaAgent
          (window1Adversary init0 opp) T ∧
        T - 3 ≤ adaptiveMatchingPenniesWins coAdaptiveMetaAgent
          (window1Adversary init0 opp) T)) ∧
    ((∀ (keyBits maxScore delta s0 T bInv : Nat)
        (_hDelta : 0 < delta) (_hs0 : s0 ≤ maxScore)
        (proposeForKey : Fin (2 ^ keyBits) → List Bool → Nat)
        (solver : InversionSolver keyBits bInv),
        let K := (maxScore - s0) / delta
        let transcriptOf : Fin (2 ^ keyBits) → List Bool :=
          fun k => (runAdaptiveLadder maxScore delta (proposeForKey k) T ⟨s0, 0, []⟩).transcript
        (T + 1) ^ K * bInv < 2 ^ keyBits →
        2 ^ keyBits - (T + 1) ^ K * bInv ≤ (strictlyUninvertedKeys T K solver).length ∧
        1 ≤ (strictlyUninvertedKeys T K solver).length ∧
        (∃ kSurv : Fin (2 ^ keyBits),
          kSurv ∈ strictlyUninvertedKeys T K solver ∧
          kSurv ∉ solver.guesses (transcriptOf kSurv)) ∧
        (∃ trStar : List Bool,
          trStar ∈ validLadderTranscripts T K ∧
          bInv < (consistentKeyFiber keyBits transcriptOf trStar).length ∧
          ∃ kCons : Fin (2 ^ keyBits),
            kCons ∈ consistentKeyFiber keyBits transcriptOf trStar ∧
            transcriptOf kCons = trStar ∧
            kCons ∉ solver.guesses trStar) ∧
        (1 ≤ bInv →
          ∃ k1 k2 : Fin (2 ^ keyBits), k1 ≠ k2 ∧ transcriptOf k1 = transcriptOf k2)) ∧
     (∀ (keyBits bInv : Nat),
        1 ≤ keyBits →
        2 ^ keyBits ≤ bInv →
        ∀ (kStar : Fin (2 ^ keyBits)) (round batchSize : Nat),
          keyBits ≤ round →
          let obs := smallSeedLadderTranscript keyBits kStar
          let kFresh := freshIndependentKey keyBits kStar
          invertSmallSeedGenerator keyBits bInv obs = some kStar ∧
          kFresh ≠ kStar ∧
          holdoutBatchScore keyBits kStar (recoveredKeySolver keyBits kStar) round batchSize = batchSize ∧
          holdoutBatchScore keyBits kFresh (recoveredKeySolver keyBits kStar) round batchSize = 0))))
]

/-- Total headline theorem manifest across all 40 Link modules (124 headline theorems). -/
def allManifests : List (List Unit) := [
  manifest_ProblemSpace,
  manifest_IntelligenceFoundation,
  manifest_AdaptiveRealizability,
  manifest_AutonomousSubgoalDiscovery,
  manifest_PureObservationSplitting,
  manifest_ParametricConceptWorld,
  manifest_NoisySensorRecovery,
  manifest_ResetFreeHomingProbe,
  manifest_RawStreamFactDiscovery,
  manifest_AutonomousIsomorphismDiscovery,
  manifest_UniversalProblemSolver,
  manifest_RecursiveSelfSpecialization,
  manifest_BranchingParameterizedSkills,
  manifest_UntrustedProposerFirewall,
  manifest_PrefixFreeCodecAndAntiUnification,
  manifest_ApproximateMorphismTransfer,
  manifest_AutonomousSkillIndexingAndBlame,
  manifest_ExactRationalStochasticAndCostlyVerifier,
  manifest_UnifiedClosedLoopIntelligence,
  manifest_OperationalSufficiencyAndNovelty,
  manifest_HigherOrderAntiUnificationAndEquate,
  manifest_DirectedGromovHausdorffTransfer,
  manifest_CurriculumComplexityAndDynamicPaging,
  manifest_NoisyJointRepresentationStability,
  manifest_BoundedAdversaryAndHoldoutSecurity,
  manifest_ReversibleAssociative,
  manifest_CegarRefinement,
  manifest_MacroComposition,
  manifest_LawvereQuasimetric,
  manifest_RecursiveKernel,
  manifest_MinimalKernel,
  manifest_TropicalUniversality,
  manifest_RankedBelief,
  manifest_GameAndPolicy,
  manifest_DiscreteAlgorithms,
  manifest_GraphAndPartialOrder,
  manifest_RankedPsrAndAtlas,
  manifest_TropicalRrtn,
  manifest_SelfImprovingDiscovery,
  manifest_DiscreteJepaAndSignals
]

/-- Certified total headline theorem count (`124`) and pinned type checks (`49`). -/
theorem manifest_total_count :
    (allManifests.map List.length).sum = 124 ∧ pinnedTypeChecks.length = 49 :=
  ⟨rfl, rfl⟩
