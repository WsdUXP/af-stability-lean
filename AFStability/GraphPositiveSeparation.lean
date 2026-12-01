import AFStability.GraphNetworkSeparation
import AFStability.GraphPositiveNetworks
import AFStability.GraphMarkedWeights

/-! Spherical interiors uniquely label the geometric edges in the selected
positive transverse networks, including networks over different intrinsic atoms. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2 AFPart2.Geometry Set
open scoped Classical
variable {k m : ℕ} {C : Fin m → Body (k+2)} (P : PolytopeVertices C)
variable {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))}
    (inside : ∀ i ∈ atoms, i.val ∈ E)

theorem positiveNetworks_disjointInteriors (a : Finset (Fin k)) (ξ : Area (k+2)) :
    ((P.positiveNetworks inside a).directions ξ).disjointInteriors := by
  intro i j x _ _ xi _ xj _
  exact P.labelled_cone_owner inside (fun i => P.allOneFaces Eᗮ i.val) (fun i => P.weightedPieces E i.val)
    (fun _ _ hp => ((P.weighted_mem _ _ _).mp hp).1) (fun i p => p.actualWeight Eᗮ C i.val / chartBinomial a)
    (fun _ _ hp => div_pos ((P.weighted_mem _ _ _).mp hp).2 (chartBinomial_pos a)) ξ i j x xi xj

end AFStability.Graph.PolytopeVertices
