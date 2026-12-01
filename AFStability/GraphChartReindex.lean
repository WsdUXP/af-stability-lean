import AFStability.GraphEquatorialWeight
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory
def edgeVolumeIn {n m : ℕ} (S : Submodule ℝ (Space n)) (F : Fin m → Body n) : ℝ :=
  polarization volume (List.ofFn fun i => S.orthogonalProjection '' (F i).carrier)

theorem projectedEdgeVolume_perp {k : ℕ} (S : Submodule ℝ (Space (k+2))) (F : Refs k) :
    projectedEdgeVolume Sᗮ F = edgeVolumeIn S F :=
  congrArg (fun T => edgeVolumeIn T F) (Submodule.orthogonal_orthogonal S)
end AFStability.Graph
