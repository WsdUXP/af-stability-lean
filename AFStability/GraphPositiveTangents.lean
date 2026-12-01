import AFStability.GraphTangentIncidence
import AFStability.GraphFaceGerm
import AFStability.GraphArcPlanes
import AFStability.GraphVanishing

/-! Positive mixed-face atoms force an actual neighboring two-cone.
This is the remaining support direction in the tangential face law. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Filter Set
open scoped Topology
variable {k : ℕ}

theorem neighbor_of_nonzero_face {R : Body (k+2)} (hr : simple R) (C : Refs k)
    (poly : ∀ i, isPoly (C i)) (ref : ∀ i, refines R (C i))
    (u : Dir (k+2)) (hu : u ∈ facetNormals R) (a : TangentDir u) (nz : secondFaceVolume C u a ≠ 0) :
    ∃ v, IncidentPair R u v ∧ ∃ q : MinorArc u v, q.tangent = a := by
  apply incident_of_skeleton_germ hr u hu a
  have germ := Filter.eventually_all.mpr fun i => exposed_face_germ (C i) (poly i) u a
  filter_upwards [germ] with t ht
  by_contra off
  obtain ⟨N,rank,faces⟩ := off_skeleton_normal_span hr off
  apply nz
  rw [secondFaceVolume_eq_projectedEdgeVolume]
  apply projectedEdgeVolume_zero_of_three_normals _ (arcPlane_rank _ _) _ N rank
  intro i
  rw [← ht i]
  exact faces (C i) (ref i)

end AFStability.Graph
