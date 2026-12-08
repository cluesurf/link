import Link

/-!
# Link: Frozen Headline Theorem Manifest (`Statements.lean`)

Referee-auditable manifest referencing all public headline theorems exported by the
`Link` Lean `4.35.0` formal proof suite across all theorem-bearing library modules.

Compiling this file (`lake build Statements`) verifies inside the Lean `4.35.0` kernel that
every listed headline theorem identifier is publicly exported by `Link` and inhabits `Prop`.
-/

set_option autoImplicit false

private def checkHeadline {P : Prop} (_ : P) : Unit := ()

/-- `Link.ProblemSpace` (5 headline theorems). -/
private def manifest_ProblemSpace : List Unit := [
  checkHeadline (@Link.path_append_length),
  checkHeadline (@Link.path_append_assoc),
  checkHeadline (@Link.path_triangle_inequality),
  checkHeadline (@Link.admissible_heuristic_lower_bound),
  checkHeadline (@Link.three_distance_strict_separation)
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

/-- `Link.RecursiveKernel` (6 headline theorems). -/
private def manifest_RecursiveKernel : List Unit := [
  checkHeadline (@Link.bicost_macro_preserves_exec_reduces_dl),
  checkHeadline (@Link.commuting_abstraction_preserves_rollout),
  checkHeadline (@Link.delta_commuting_rollout_linear_bound),
  checkHeadline (@Link.delta_commuting_rollout_geometric_bound),
  checkHeadline (@Link.protected_kernel_promotion_monotone),
  checkHeadline (@Link.unprotected_verifier_goodhart_collapse)
]

/-- `Link.MinimalKernel` (5 headline theorems). -/
private def manifest_MinimalKernel : List Unit := [
  checkHeadline (@Link.break_even_abstraction_exact),
  checkHeadline (@Link.greedy_width_one_trapped_vs_frontier_two),
  checkHeadline (@Link.finite_no_free_lunch_conservation),
  checkHeadline (@Link.morphism_equate_strict_execution_shortcut),
  checkHeadline (@Link.meta_category_lawvere_self_application)
]

/-- Total headline theorem manifest across all Link modules (37 headline theorems). -/
def allManifests : List (List Unit) := [
  manifest_ProblemSpace,
  manifest_ReversibleAssociative,
  manifest_CegarRefinement,
  manifest_MacroComposition,
  manifest_LawvereQuasimetric,
  manifest_RecursiveKernel,
  manifest_MinimalKernel
]
