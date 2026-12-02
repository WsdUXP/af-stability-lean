import AFStability
import Lean.Util.CollectAxioms

open AFPart2.Geometry AFStability MeasureTheory
-- Confirm the public proposition against its full mathematical statement.
example : ∀ (k : ℕ) (C : Refs k), Critical C →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : Virtual (k+2), form C f (atom (ball _)) = 0 →
      ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ),
        (∀ a, Degenerate C a (χ a)) ∧ ∀ X : TestBody (k+2), ∀ μ : Area (k+2),
          IsArea C X.val μ →
            (∫ u, |eval f u - linearFn s u - ∑ a, χ a u| ∂(μ : Measure (Dir (k+2)))) ≤
              K * Real.sqrt (-form C f f) := AFStability.theoremOne

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names : List Name := [
    ``MixedVolume.existsUnique_mixedAreaMeasure,
    ``MixedVolume.continuous_mixedAreaMeasure,
    ``AFStability.weighted_body_volume_polynomial,
    ``AFStability.mixedVolume_independent_smul,
    ``AFStability.mixedVolume_cons_add,
    ``AFStability.hasDerivWithinAt_volume_minkowski,
    ``AFStability.radical_summand_outside_blocks,
    ``AFStability.stability_full_references,
    ``AFStability.PartI.polytopal_equality,
    ``AFStability.PartI.polytopal_equality_spatial,
    ``AFStability.two_block_partition_equality,
    ``AFStability.PartI.polyhedral_area,
    ``AFStability.PartI.critical_volume_density_4_1,
    ``AFStability.PartI.body_AF,
    ``AFStability.PartI.exists_area,
    ``AFStability.PartI.weak_area,
    ``AFStability.PartI.dimension_criterion,
    ``AFStability.PartI.monotone,
    ``AFStability.PartI.locality,
    ``AFStability.PartI.maximal_support,
    ``AFStability.PartI.saturated_projection,
    ``AFStability.PartI.intrinsic_area_exists,
    ``AFStability.PartI.intrinsic_area_finite_of_polytopes,
    ``AFStability.PartI.minkowski_intrinsic,
    ``AFStability.PartI.finite_surface_polytope,
    ``AFStability.PartI.expression_kernel,
    ``AFStability.PartI.support_of_compatible,
    ``AFStability.PartI.convex_face_law,
    ``AFStability.PartI.face_volume_laws,
    ``AFStability.theoremOne,
    ``AFStability.propositionOneOne,
    ``AFStability.lemmaOneEight,
    ``AFStability.oneBlockCharts,
    ``AFStability.oneBlockNetworks,
    ``AFStability.canonicalFanExistence,
    ``AFStability.Graph.PolytopeVertices.all_direction_graphs,
    ``AFStability.OneBlock.canonical_graph_energy,
    ``AFStability.OneBlock.canonical_equatorial_bound_of_weights,
    ``AFStability.polytopal_stability,
    ``AFStability.stable_of_polytopal_blocks,
    ``AFStability.supercritical_stability,
    ``AFStability.planar_stability,
    ``AFStability.propositionOneNine,
    ``AFStability.equalitySevenOne,
    ``AFStability.intrinsic_duality,
    ``AFStability.Quadrature.barycentricQuadrature,
    ``AFStability.Gluing.twoBlockStep_from_partI,
    ``AFStability.OneBlock.stable_of_selected,
    ``AFStability.OneBlock.selected_of_polytopal_outside,
    ``AFStability.Graph.finite_intrinsic_fiber_cover,
    ``AFStability.Graph.fiber_partition,
    ``AFStability.Graph.projected_fiber_mass_normalized,
    ``AFStability.Graph.Directions.mixedVolume_pairing,
    ``AFStability.Graph.Directions.ball_area_eq,
    ``AFStability.OneBlock.lemmaOneEight_of_atlas,
    ``AFStability.OneBlock.finite_transverse_support,
    ``AFStability.theoremOne_of_polytopal_outside_selection,
    ``AFStability.theoremOne_of_charts,
    ``AFStability.theoremOne_of_networks,
    ``AFStability.Graph.actual_polyhedral_refinements,
    ``AFStability.Graph.polytopal_arc_formula,
    ``AFStability.Graph.replacement_chart_weight,
    ``AFStability.Graph.chart_weight_all_local,
    ``AFStability.Graph.Directions.polyhedral_of_marked_arcs,
    ``AFStability.Graph.positive_ray_marked,
    ``AFStability.Graph.PolytopeVertices.positiveNetworkBounds,
    ``AFStability.Graph.Directions.endpoint_centered ]
  for n in names do
    unless (env.find? n).any (·.isTheorem) do
      throwError "Missing theorem {n}"
    let deps ← Lean.collectAxioms n
    for dep in deps do
      unless [`propext,`Classical.choice,`Quot.sound].contains dep do
        throwError "Unlisted axiom {dep} in {n}"
    logInfo m!"{n}: {deps}"
