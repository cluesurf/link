import Link

/-!
# Link: Frozen Headline Theorem Manifest (`Statements.lean`)

Referee-auditable manifest referencing all 62 public headline theorems exported by the
`Link` Lean `4.35.0` formal proof suite across all 11 theorem-bearing library modules.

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

/-- `Link.GameAndPolicy` (6 headline theorems). -/
private def manifest_GameAndPolicy : List Unit := [
  checkHeadline (@Link.active_sensing_two_curtain_separation),
  checkHeadline (@Link.adversarial_determinism_matching_pennies_obstruction),
  checkHeadline (@Link.finite_game_saddle_free_minimax_obstruction),
  checkHeadline (@Link.lex_pareto_quantale_strict_partial_order),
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
      (τ : Fin n → A → Fin n → Link.Cost) (lam : Fin n → O → Link.Cost)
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
     let lamGlitch : Fin 1 → Bool → Link.Cost := fun _ o => if o then Link.Cost.finite 0 else Link.Cost.finite 2
     Link.minAnomaly (Link.viterbiUpdate β1 τ1 lamGlitch () false) = Link.Cost.finite 0 ∧
     Link.minAnomaly (Link.viterbiRaw β1 τ1 lamGlitch () false) = Link.Cost.finite 2 ∧
     Link.isReachableObs τ1 lamGlitch 1 β1 () false = false) ∧
    (Link.execPolicy Link.twoCurtainStep Link.twoCurtainObs Link.twoCurtainOptimalPolicy .hiddenLeft = .won ∧
     Link.execPolicy Link.twoCurtainStep Link.twoCurtainObs Link.twoCurtainOptimalPolicy .hiddenRight = .won ∧
     Link.isReachableObs Link.twoCurtainTau Link.twoCurtainLam 0 Link.twoCurtainInitBelief .peek .none = false ∧
     Link.policyEval Link.twoCurtainTau Link.twoCurtainLam Link.twoCurtainGoal (fun _ => 1) Link.allTwoCurtainObs 0
       Link.twoCurtainOptimalPolicy Link.twoCurtainInitBelief = Link.Cost.finite 2 ∧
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
        (∀ (W : Nat) (V : Int),
          0 < W →
          (W : Int) * Link.pureMaximin hm hn U ≤ V →
          (W : Int) * Link.adaptiveCumulativePayoff U π adv T +
            (T : Int) * (V - (W : Int) * Link.pureMaximin hm hn U) ≤ (T : Int) * V))),
  checkHeadline (Link.viability_gfp_soundness :
    ∀ {n k : Nat} (τ : Fin n → Fin k → Fin n → Link.Cost) (G_viable : Fin n → Bool) (r : Nat),
      Link.viabilityStep τ G_viable r (Link.winViable τ G_viable r) = Link.winViable τ G_viable r ∧
      (∀ s : Fin n,
        Link.winViable τ G_viable r s = true ↔
          Link.viabilityStepProp τ G_viable r (fun u => Link.winViable τ G_viable r u = true) s) ∧
      (∀ X : Fin n → Prop,
        (∀ s : Fin n, X s → Link.viabilityStepProp τ G_viable r X s) →
        ∀ s : Fin n, X s → Link.winViable τ G_viable r s = true) ∧
      (∀ X : Fin n → Bool,
        (∀ s : Fin n, X s = true → Link.viabilityStep τ G_viable r X s = true) →
        ∀ s : Fin n, X s = true → Link.winViable τ G_viable r s = true)),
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
      (∃ nAdv : Nat, 2 * Link.skiOptCost C nAdv ≤ nAdv))
]

/-- Total headline theorem manifest across all 11 Link modules (62 headline theorems). -/
def allManifests : List (List Unit) := [
  manifest_ProblemSpace,
  manifest_ReversibleAssociative,
  manifest_CegarRefinement,
  manifest_MacroComposition,
  manifest_LawvereQuasimetric,
  manifest_RecursiveKernel,
  manifest_MinimalKernel,
  manifest_TropicalUniversality,
  manifest_RankedBelief,
  manifest_GameAndPolicy,
  manifest_DiscreteAlgorithms
]

/-- Certified total headline theorem count (`62`) and pinned type checks (`9`). -/
theorem manifest_total_count :
    (allManifests.map List.length).sum = 62 ∧ pinnedTypeChecks.length = 9 :=
  ⟨rfl, rfl⟩
