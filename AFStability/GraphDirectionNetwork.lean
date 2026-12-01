import AFStability.GraphPositiveNetworks

/-! The actual unscaled graph assigned to an arbitrary affine fiber,
before introducing any intrinsic area measure. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry
open scoped Classical
variable {k m : ℕ} {D : Fin m → Body (k+2)} (P : PolytopeVertices D)

/-- The affine graph in direction v has the raw mixed volumes m_e as its
weights. Its finite vertices are the distinct endpoints of the pieces. -/
def directionGraph (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) :
    ChartNetwork (k+2) (ChartNetwork.endpoints (P.weightedPieces E v))
      (ChartNetwork.boundedPieces (P.weightedPieces E v)) (ChartNetwork.rayPieces (P.weightedPieces E v)) :=
  ChartNetwork.fromPieces _ (fun p h => (P.allOneFaces Eᗮ v).unit ((P.weighted_mem E v p).mp h).1)
    (fun p => p.actualWeight Eᗮ D v) (fun p h => ((P.weighted_mem E v p).mp h).2)

end AFStability.Graph.PolytopeVertices
