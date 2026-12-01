import AFStability.GraphSplitIncidence
import AFStability.GraphNetworkConnectivity
import AFStability.GraphPositiveNetworks

/-! Connectivity of the actual finite graph of positive mixed-volume
pieces, including the removal of zero-weight faces and split entire lines. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2 AFPart2.Geometry Set MeasureTheory
open scoped Classical
variable {k m : ℕ} {C : Fin m → Body (k+2)} (P : PolytopeVertices C)
variable {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))} {I : Type*} [Fintype I]

theorem positiveNetworks_connected (inside : ∀ i∈atoms,i.val∈E) (a : Finset (Fin k))
    {T : Refs k} (b : MaxBlock T) (hc : Critical T) (poly : ∀ j, isPoly (T j))
    (space : blockSpace T b.val = E) (Q : Directions (k+2) I) (pos : ∀ j, 0 ≤ Q.weight j)
    (equator : ∀ j t, (Q.unitArc j t).val ∈ Eᗮ) (ξ : Area (k+2))
    (intrinsic : IsIntrinsicArea T b.val E ξ) (covers : ∀ v∈supp ξ, v∈atoms)
    (realized : (Q.append ((P.positiveNetworks inside a).directions ξ)).PolyhedralRefinements T)
    (balance : ∀ i, ((P.positiveNetworks inside a).net i).Balanced)
    (i : atoms) (mass : 0 < (ξ : Measure _).real {i.val}) :
    ((P.positiveNetworks inside a).net i).vertices.Connected := by
  let N := P.positiveNetworks inside a
  have conn := N.connected_pieces b hc poly space Q pos equator ξ intrinsic covers realized balance i mass
  exact (P.allOneFaces Eᗮ i.val).connected_vertices (P.weightedPieces E i.val)
    (fun p h => ((P.weighted_mem _ _ _).mp h).1)
    (fun p => p.actualWeight Eᗮ C i.val / chartBinomial a)
    (fun _ hp => div_pos ((P.weighted_mem _ _ _).mp hp).2 (chartBinomial_pos a)) conn

end AFStability.Graph.PolytopeVertices
