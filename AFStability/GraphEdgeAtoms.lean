import AFStability.GraphRegularAtoms
import AFStability.GraphEdgeSpace

/-! Identification of each intrinsic polytopal vertex-face mass with the
ordinary codimension-two face volume of the outgoing spherical edge. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
variable {n k : ℕ}

def ambientTangent {u : Dir n} (a : TangentDir u) : Dir n :=
  ⟨a.val.val,by simpa only [Metric.mem_sphere,dist_zero_right] using (show ‖a.val‖ = 1 by simp)⟩

/-- Spherical exposure in the intrinsic hyperplane amounts to taking the
two successive ordinary exposed faces in the same ambient tangent direction. -/
theorem projected_face_test (K : Body n) (u : Dir n) (a : TangentDir u) :
    faceSupport (projectedFace K u) a = supportFn (exposedBody K u) (ambientTangent a) := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,((faceSpace u).inner_orthogonalProjection_eq_of_mem_right a.val x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(faceSpace u).orthogonalProjection x,⟨x,hx,rfl⟩,(faceSpace u).inner_orthogonalProjection_eq_of_mem_right a.val x⟩

theorem nested_face (K : Body n) (u : Dir n) (a : TangentDir u) :
    (nestedPlaneEquiv u a) '' secondFace (projectedFace K u) a =
      (arcPlane u a)ᗮ.orthogonalProjection '' (exposedBody (exposedBody K u) (ambientTangent a)).carrier := by
  ext t
  constructor
  · rintro ⟨_,⟨_,⟨⟨x,hx,rfl⟩,hm⟩,rfl⟩,rfl⟩
    refine ⟨x,⟨hx,?_⟩,(nested_projection u a x).symm⟩
    change inner ℝ x a.val.val = supportFn _ _
    rw [← projected_face_test,← hm]
    exact ((faceSpace u).inner_orthogonalProjection_eq_of_mem_right a.val x).symm
  · rintro ⟨x,⟨hx,hm⟩,rfl⟩
    refine ⟨(secondPlane a).orthogonalProjection ((faceSpace u).orthogonalProjection x),
      ⟨_,⟨⟨x,hx,rfl⟩,?_⟩,rfl⟩,nested_projection u a x⟩
    rw [projected_face_test]
    exact ((faceSpace u).inner_orthogonalProjection_eq_of_mem_right a.val x).trans hm

/-- This needs no regularity or simplicity of the vertex: every positive,
zero, or identically degenerate edge volume has the same formula. -/
theorem secondFaceVolume_eq_projectedEdgeVolume (C : Refs k) (u : Dir (k+2)) (a : TangentDir u) :
    secondFaceVolume C u a = projectedEdgeVolume (arcPlane u a)
      (fun i => exposedBody (exposedBody (C i) u) (ambientTangent a)) := by
  let e := nestedPlaneEquiv u a
  let s (i : Fin k) := secondFace (projectedFace (C i) u) a
  have H := @AFStability.polarization_isometry (secondPlane a) (arcPlane u a)ᗮ _ (secondPlane a).innerProductSpace _ _
    _ (arcPlane u a)ᗮ.innerProductSpace _ _ _ _ e (List.ofFn s)
  rw [List.map_ofFn] at H
  refine H.symm.trans ?_
  unfold projectedEdgeVolume
  apply congrArg (polarization volume)
  apply congrArg List.ofFn
  funext i
  exact nested_face _ _ _

/-- If the entire first face is parallel to the orthogonal complement of
the great-circle plane, further exposure along its tangent fixes the face.
This is the actual codimension-two coefficient on the open spherical arc. -/
theorem secondFaceVolume_regular (C : Refs k) (u : Dir (k+2)) (a : TangentDir u)
    (parallel : ∀ i, ∀ x ∈ (exposedBody (C i) u).carrier, ∀ y ∈ (exposedBody (C i) u).carrier,
      inner ℝ (x-y) a.val.val = 0) :
    secondFaceVolume C u a = projectedEdgeVolume (arcPlane u a) (fun i => exposedBody (C i) u) := by
  rw [secondFaceVolume_eq_projectedEdgeVolume]
  congr 1
  funext i
  let K := exposedBody (C i) u
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    obtain ⟨p,hp,hm⟩ := exists_supportPoint K (ambientTangent a)
    refine ⟨hx,?_⟩
    have H := parallel i x hx p hp
    rw [inner_sub_left,sub_eq_zero] at H
    exact H.trans hm

end AFStability.Graph
