import Lean
import Link
import Statements

/-!
# Link: Committed Kernel Axiom Audit (`Axioms.lean`)

Prints `#print axioms` for EVERY single one of the 124 public headline theorems in `Link.*`
plus `manifest_total_count`, and executes a fail-closed `MetaM` kernel check asserting that
every headline theorem depends strictly on a subset of `{propext, Quot.sound}`
(zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
-/

set_option autoImplicit false

-- Link.ProblemSpace (6)
#print axioms Link.path_append_length
#print axioms Link.path_append_assoc
#print axioms Link.path_triangle_inequality
#print axioms Link.admissible_heuristic_lower_bound
#print axioms Link.three_distance_strict_separation
#print axioms Link.astar_consistent_optimal

-- Link.IntelligenceFoundation (9)
#print axioms Link.problem_solution_isomorphism_invariance
#print axioms Link.lookup_table_dl_obstruction_vs_compact_solver
#print axioms Link.blind_traversal_exponential_vs_compressed_linear
#print axioms Link.coherence_ascent_without_problem_zero_intelligence
#print axioms Link.dynamic_space_reconstruction_recovers_after_shift
#print axioms Link.quotient_macro_lift_soundness_and_monotone_budget
#print axioms Link.interactive_feedback_policy_strictly_stronger_than_open_loop
#print axioms Link.directed_graph_subsumes_undirected_and_cycles
#print axioms Link.experience_driven_skill_acquisition_generalizes

-- Link.AdaptiveRealizability (6)
#print axioms Link.machine_metered_solver_soundness_and_dl_separation
#print axioms Link.adaptive_learning_capability_strictly_beats_static_under_joint_budget
#print axioms Link.online_alias_split_vs_shift_reset_finite_mistake_bound
#print axioms Link.hierarchical_subgoal_decomposition_exponential_horizon_escape
#print axioms Link.bounded_skill_eviction_prevents_lifelong_capacity_lockup
#print axioms Link.anytime_monotone_planner_and_safe_exploration_viability

-- Link.AutonomousSubgoalDiscovery (2)
#print axioms Link.autonomous_causal_subgoal_discovery_soundness
#print axioms Link.dependency_cycle_obstruction_for_monotone_unlock

-- Link.PureObservationSplitting (2)
#print axioms Link.active_probe_disambiguates_aliased_states_without_state_oracle
#print axioms Link.bisimilar_states_inseparable_by_any_probe

-- Link.ParametricConceptWorld (1)
#print axioms Link.schema_isomorphic_concept_world_transfer

-- Link.NoisySensorRecovery (1)
#print axioms Link.bounded_glitch_majority_sensor_recovery

-- Link.ResetFreeHomingProbe (1)
#print axioms Link.reset_free_viable_homing_identifies_live_state

-- Link.RawStreamFactDiscovery (1)
#print axioms Link.relevant_feature_projection_is_exact_sound_quotient

-- Link.AutonomousIsomorphismDiscovery (1)
#print axioms Link.autonomous_isomorphism_discovery_sound_and_complete

-- Link.UniversalProblemSolver (1)
#print axioms Link.universal_solver_self_specializes_across_every_scale

-- Link.RecursiveSelfSpecialization (1)
#print axioms Link.recursive_self_specialization_curriculum_scaling

-- Link.BranchingParameterizedSkills (1)
#print axioms Link.branching_parameterized_skills_sound_and_compress

-- Link.UntrustedProposerFirewall (1)
#print axioms Link.untrusted_proposer_firewall_sound_monotone_and_oracle_free

-- Link.PrefixFreeCodecAndAntiUnification (1)
#print axioms Link.prefix_free_codec_call_args_and_anti_unification

-- Link.ApproximateMorphismTransfer (1)
#print axioms Link.approximate_morphism_transfer_bounded_repair

-- Link.AutonomousSkillIndexingAndBlame (1)
#print axioms Link.autonomous_skill_indexing_multislot_and_blame_sound

-- Link.ExactRationalStochasticAndCostlyVerifier (1)
#print axioms Link.exact_rational_stochastic_verifier_and_safe_basin

-- Link.UnifiedClosedLoopIntelligence (1)
#print axioms Link.unified_closed_loop_intelligence_sound_and_scaling

-- Link.OperationalSufficiencyAndNovelty (1)
#print axioms Link.operational_intelligence_necessary_sufficient_and_orthogonal

-- Link.HigherOrderAntiUnificationAndEquate (1)
#print axioms Link.higher_order_anti_unification_and_valley_equate_sound

-- Link.DirectedGromovHausdorffTransfer (1)
#print axioms Link.directed_gromov_hausdorff_transfer_bounds_and_cliff

-- Link.CurriculumComplexityAndDynamicPaging (1)
#print axioms Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging

-- Link.NoisyJointRepresentationStability (1)
#print axioms Link.noisy_joint_representation_and_relational_quotient_sound

-- Link.BoundedAdversaryAndHoldoutSecurity (1)
#print axioms Link.bounded_adversary_escape_and_generator_holdout_security

-- Link.ReversibleAssociative (7)
#print axioms Link.reversibleEmbed_left_inverse
#print axioms Link.reversibleEmbed_right_inverse
#print axioms Link.reversibleEmbed_order_three
#print axioms Link.reversibleEmbed_bijective_for_noninjective_R
#print axioms Link.fixedLaw_tripartite_bijective
#print axioms Link.fixedLaw_tripartite_realizes_distinct_behaviors
#print axioms Link.deterministic_global_partial_observation_branching

-- Link.CegarRefinement (4)
#print axioms Link.classCount_le_card
#print axioms Link.splitMap_strictly_refines
#print axioms Link.cegar_split_terminates
#print axioms Link.behavioral_merge_preserves_transitions

-- Link.MacroComposition (4)
#print axioms Link.macro_edge_preserves_reachability
#print axioms Link.macro_edge_depth_compression
#print axioms Link.equivariant_analogy_transfers_paths
#print axioms Link.orthogonal_triad_independence

-- Link.LawvereQuasimetric (6)
#print axioms Link.lawvere_monus_adjunction
#print axioms Link.lawvere_yoneda_lower_bound
#print axioms Link.lawvere_yoneda_exact_attainment
#print axioms Link.additive_potential_quasimetric
#print axioms Link.additive_potential_strict_asymmetry
#print axioms Link.lipschitz_functor_admissible_and_unreachability

-- Link.RecursiveKernel (11)
#print axioms Link.bicost_macro_preserves_exec_reduces_dl
#print axioms Link.acyclic_macro_dag_bicost_and_kraft
#print axioms Link.commuting_abstraction_preserves_rollout
#print axioms Link.delta_commuting_rollout_linear_bound
#print axioms Link.delta_commuting_rollout_geometric_bound
#print axioms Link.rational_contraction_rollout_bound
#print axioms Link.discrete_contraction_impossibility
#print axioms Link.protected_kernel_promotion_monotone
#print axioms Link.unprotected_verifier_goodhart_collapse
#print axioms Link.adaptive_holdout_overfitting_obstruction
#print axioms Link.blum_hardt_ladder_promotion_bound

-- Link.MinimalKernel (5)
#print axioms Link.break_even_abstraction_exact
#print axioms Link.greedy_width_one_trapped_vs_frontier_two
#print axioms Link.finite_no_free_lunch_conservation
#print axioms Link.morphism_equate_strict_execution_shortcut
#print axioms Link.meta_category_lawvere_self_application

-- Link.TropicalUniversality (5)
#print axioms Link.additive_l1_zero_curl_obstruction
#print axioms Link.tropical_linf_universality_and_goal_admissibility
#print axioms Link.tropical_linf_cycle_dimension_lower_bound
#print axioms Link.cyclic_coordinate_lawvere_and_exact_cycle
#print axioms Link.cost32_overflow_and_guarded_homomorphism

-- Link.RankedBelief (4)
#print axioms Link.ranked_belief_recovers_powerset_and_normalizes
#print axioms Link.ranked_belief_non_collapse
#print axioms Link.ranked_belief_true_state_bound
#print axioms Link.ranked_belief_safe_planning_soundness

-- Link.GameAndPolicy (7)
#print axioms Link.active_sensing_two_curtain_separation
#print axioms Link.adversarial_determinism_matching_pennies_obstruction
#print axioms Link.finite_game_saddle_free_minimax_obstruction
#print axioms Link.lex_pareto_quantale_strict_partial_order
#print axioms Link.pareto_antichain_quantale_soundness
#print axioms Link.viability_gfp_soundness
#print axioms Link.bitmask_pareto_frontier_dominance

-- Link.DiscreteAlgorithms (4)
#print axioms Link.coinductive_moore_coarsest_bisimulation
#print axioms Link.egraph_congruence_and_extraction_soundness
#print axioms Link.adaptive_query_tree_nfl_conservation
#print axioms Link.deterministic_ski_rental_two_competitive

-- Link.GraphAndPartialOrder (4)
#print axioms Link.dpo_independent_commutation
#print axioms Link.partial_order_depth_le_work_and_critical_path
#print axioms Link.cospan_composition_associative
#print axioms Link.provenance_quantale_residuation

-- Link.RankedPsrAndAtlas (4)
#print axioms Link.minimax_probe_partition_elimination_bound
#print axioms Link.ranked_psr_separation_margin_glitch_safety
#print axioms Link.multi_step_hamming_spohn_exact
#print axioms Link.algebraic_conservation_unreachability_sound

-- Link.TropicalRrtn (4)
#print axioms Link.tropical_affine_one_lipschitz
#print axioms Link.tropical_rrtn_arbitrary_depth_one_lipschitz
#print axioms Link.tropical_scale_floor_residue_admissibility
#print axioms Link.tropical_skill_index_asymmetric_pruning_sound

-- Link.SelfImprovingDiscovery (5)
#print axioms Link.scale_separable_linear_vs_exponential_climb
#print axioms Link.k_xor_balanced_marginal_barrier
#print axioms Link.yield_weighted_dovetailed_overhead_bound
#print axioms Link.lazy_unpack_finite_convergence
#print axioms Link.levin_mdl_bicost_anti_frog_boiling

-- Link.DiscreteJepaAndSignals (5)
#print axioms Link.lifting_53_exact_integer_invertible
#print axioms Link.census_monotone_gain_invariance
#print axioms Link.discrete_jepa_dispersion_prevents_collapse
#print axioms Link.tropical_jepa_spohn_uncertainty_sound
#print axioms Link.multi_rate_causal_delay_identifiability

-- Manifest count check (1)
#print axioms manifest_total_count

open Lean in
#eval show MetaM Unit from do
  let headlines : List Name := [
    ``Link.path_append_length,
    ``Link.path_append_assoc,
    ``Link.path_triangle_inequality,
    ``Link.admissible_heuristic_lower_bound,
    ``Link.three_distance_strict_separation,
    ``Link.astar_consistent_optimal,
    ``Link.problem_solution_isomorphism_invariance,
    ``Link.lookup_table_dl_obstruction_vs_compact_solver,
    ``Link.blind_traversal_exponential_vs_compressed_linear,
    ``Link.coherence_ascent_without_problem_zero_intelligence,
    ``Link.dynamic_space_reconstruction_recovers_after_shift,
    ``Link.quotient_macro_lift_soundness_and_monotone_budget,
    ``Link.interactive_feedback_policy_strictly_stronger_than_open_loop,
    ``Link.directed_graph_subsumes_undirected_and_cycles,
    ``Link.experience_driven_skill_acquisition_generalizes,
    ``Link.machine_metered_solver_soundness_and_dl_separation,
    ``Link.adaptive_learning_capability_strictly_beats_static_under_joint_budget,
    ``Link.online_alias_split_vs_shift_reset_finite_mistake_bound,
    ``Link.hierarchical_subgoal_decomposition_exponential_horizon_escape,
    ``Link.bounded_skill_eviction_prevents_lifelong_capacity_lockup,
    ``Link.anytime_monotone_planner_and_safe_exploration_viability,
    ``Link.autonomous_causal_subgoal_discovery_soundness,
    ``Link.dependency_cycle_obstruction_for_monotone_unlock,
    ``Link.active_probe_disambiguates_aliased_states_without_state_oracle,
    ``Link.bisimilar_states_inseparable_by_any_probe,
    ``Link.schema_isomorphic_concept_world_transfer,
    ``Link.bounded_glitch_majority_sensor_recovery,
    ``Link.reset_free_viable_homing_identifies_live_state,
    ``Link.relevant_feature_projection_is_exact_sound_quotient,
    ``Link.autonomous_isomorphism_discovery_sound_and_complete,
    ``Link.universal_solver_self_specializes_across_every_scale,
    ``Link.recursive_self_specialization_curriculum_scaling,
    ``Link.branching_parameterized_skills_sound_and_compress,
    ``Link.untrusted_proposer_firewall_sound_monotone_and_oracle_free,
    ``Link.prefix_free_codec_call_args_and_anti_unification,
    ``Link.approximate_morphism_transfer_bounded_repair,
    ``Link.autonomous_skill_indexing_multislot_and_blame_sound,
    ``Link.exact_rational_stochastic_verifier_and_safe_basin,
    ``Link.unified_closed_loop_intelligence_sound_and_scaling,
    ``Link.operational_intelligence_necessary_sufficient_and_orthogonal,
    ``Link.higher_order_anti_unification_and_valley_equate_sound,
    ``Link.directed_gromov_hausdorff_transfer_bounds_and_cliff,
    ``Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging,
    ``Link.noisy_joint_representation_and_relational_quotient_sound,
    ``Link.bounded_adversary_escape_and_generator_holdout_security,
    ``Link.reversibleEmbed_left_inverse,
    ``Link.reversibleEmbed_right_inverse,
    ``Link.reversibleEmbed_order_three,
    ``Link.reversibleEmbed_bijective_for_noninjective_R,
    ``Link.fixedLaw_tripartite_bijective,
    ``Link.fixedLaw_tripartite_realizes_distinct_behaviors,
    ``Link.deterministic_global_partial_observation_branching,
    ``Link.classCount_le_card,
    ``Link.splitMap_strictly_refines,
    ``Link.cegar_split_terminates,
    ``Link.behavioral_merge_preserves_transitions,
    ``Link.macro_edge_preserves_reachability,
    ``Link.macro_edge_depth_compression,
    ``Link.equivariant_analogy_transfers_paths,
    ``Link.orthogonal_triad_independence,
    ``Link.lawvere_monus_adjunction,
    ``Link.lawvere_yoneda_lower_bound,
    ``Link.lawvere_yoneda_exact_attainment,
    ``Link.additive_potential_quasimetric,
    ``Link.additive_potential_strict_asymmetry,
    ``Link.lipschitz_functor_admissible_and_unreachability,
    ``Link.bicost_macro_preserves_exec_reduces_dl,
    ``Link.acyclic_macro_dag_bicost_and_kraft,
    ``Link.commuting_abstraction_preserves_rollout,
    ``Link.delta_commuting_rollout_linear_bound,
    ``Link.delta_commuting_rollout_geometric_bound,
    ``Link.rational_contraction_rollout_bound,
    ``Link.discrete_contraction_impossibility,
    ``Link.protected_kernel_promotion_monotone,
    ``Link.unprotected_verifier_goodhart_collapse,
    ``Link.adaptive_holdout_overfitting_obstruction,
    ``Link.blum_hardt_ladder_promotion_bound,
    ``Link.break_even_abstraction_exact,
    ``Link.greedy_width_one_trapped_vs_frontier_two,
    ``Link.finite_no_free_lunch_conservation,
    ``Link.morphism_equate_strict_execution_shortcut,
    ``Link.meta_category_lawvere_self_application,
    ``Link.additive_l1_zero_curl_obstruction,
    ``Link.tropical_linf_universality_and_goal_admissibility,
    ``Link.tropical_linf_cycle_dimension_lower_bound,
    ``Link.cyclic_coordinate_lawvere_and_exact_cycle,
    ``Link.cost32_overflow_and_guarded_homomorphism,
    ``Link.ranked_belief_recovers_powerset_and_normalizes,
    ``Link.ranked_belief_non_collapse,
    ``Link.ranked_belief_true_state_bound,
    ``Link.ranked_belief_safe_planning_soundness,
    ``Link.active_sensing_two_curtain_separation,
    ``Link.adversarial_determinism_matching_pennies_obstruction,
    ``Link.finite_game_saddle_free_minimax_obstruction,
    ``Link.lex_pareto_quantale_strict_partial_order,
    ``Link.pareto_antichain_quantale_soundness,
    ``Link.viability_gfp_soundness,
    ``Link.bitmask_pareto_frontier_dominance,
    ``Link.coinductive_moore_coarsest_bisimulation,
    ``Link.egraph_congruence_and_extraction_soundness,
    ``Link.adaptive_query_tree_nfl_conservation,
    ``Link.deterministic_ski_rental_two_competitive,
    ``Link.dpo_independent_commutation,
    ``Link.partial_order_depth_le_work_and_critical_path,
    ``Link.cospan_composition_associative,
    ``Link.provenance_quantale_residuation,
    ``Link.minimax_probe_partition_elimination_bound,
    ``Link.ranked_psr_separation_margin_glitch_safety,
    ``Link.multi_step_hamming_spohn_exact,
    ``Link.algebraic_conservation_unreachability_sound,
    ``Link.tropical_affine_one_lipschitz,
    ``Link.tropical_rrtn_arbitrary_depth_one_lipschitz,
    ``Link.tropical_scale_floor_residue_admissibility,
    ``Link.tropical_skill_index_asymmetric_pruning_sound,
    ``Link.scale_separable_linear_vs_exponential_climb,
    ``Link.k_xor_balanced_marginal_barrier,
    ``Link.yield_weighted_dovetailed_overhead_bound,
    ``Link.lazy_unpack_finite_convergence,
    ``Link.levin_mdl_bicost_anti_frog_boiling,
    ``Link.lifting_53_exact_integer_invertible,
    ``Link.census_monotone_gain_invariance,
    ``Link.discrete_jepa_dispersion_prevents_collapse,
    ``Link.tropical_jepa_spohn_uncertainty_sound,
    ``Link.multi_rate_causal_delay_identifiability
  ]
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut emptyCount := 0
  let mut propextCount := 0
  let mut propextQuotCount := 0
  let mut violations : List String := []
  for thm in headlines do
    let axs ← Lean.collectAxioms thm
    let bad := axs.toList.filter (fun a => !allowed.contains a)
    if !bad.isEmpty then
      violations := s!"{thm}: forbidden axioms {bad}" :: violations
    else if axs.isEmpty then
      emptyCount := emptyCount + 1
    else if axs.toList == [``propext] then
      propextCount := propextCount + 1
    else
      propextQuotCount := propextQuotCount + 1
  let manifestAxs ← Lean.collectAxioms ``manifest_total_count
  let manifestBad := manifestAxs.toList.filter (fun a => !allowed.contains a)
  if !manifestBad.isEmpty then
    violations := s!"manifest_total_count: forbidden axioms {manifestBad}" :: violations
  if !violations.isEmpty then
    throwError s!"AXIOM AUDIT FAILED:\n{String.intercalate "\n" violations.reverse}"
  IO.println s!"PASS AXIOM AUDIT | total={headlines.length} | zero_axioms={emptyCount} | propext_only={propextCount} | propext_quot={propextQuotCount} | classical_choice=0 | sorryAx=0 | ofReduceBool=0 | custom=0"
