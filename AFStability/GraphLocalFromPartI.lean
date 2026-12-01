import AFStability.GraphPartIFaceLaws
import AFStability.GraphAtomicRepresentation
import AFStability.GraphFacePatterns

/-! Classical polytope area measures discharge both the ambient and
vertex-local area hypotheses of a realized spherical fan. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Filter Set MeasureTheory
open scoped Classical
variable {k n : ℕ}

theorem ambient_polytopal_atoms (C : Refs k) (poly : ∀ i, isPoly (C i)) (X : Body (k+2))
    (hX : isPoly X) : PolytopeAtomFormula C X (PartI.area C X) ∧ (supp (PartI.area C X)).Finite := by
  let K : Fin (k+1) → Body (k+2) := Fin.cons X C
  have hp (i : Fin (k+1)) : isPoly (K i) := Fin.cases hX (fun j => poly j) i
  obtain ⟨σ,rep,finite,atoms⟩ := PartI.polyhedral_area (V := Space (k+2)) (r := k+1)
    (Nat.succ_pos _) (finrank_euclideanSpace_fin) K hp
  have hσ : IsArea C X σ := by
    intro Y
    have H := rep Y
    change (∫ u, supportFn Y u ∂(σ : Measure _)) = _
    rw [List.ofFn_succ] at H
    simpa [K,Fin.cons_zero,Fin.cons_succ,mv,PartI.normalSupport,supportFn,add_assoc,show (1:ℝ)+1=2 by norm_num] using H
  have eq := isArea_unique hσ (PartI.area_spec C X)
  rw [← eq]
  refine ⟨?_,finite⟩
  intro u
  have H := atoms u
  rw [List.ofFn_succ] at H
  simpa only [K,Fin.cons_zero,Fin.cons_succ] using H

theorem projectedFaces_poly (C : Refs k) (poly : ∀ i, isPoly (C i)) (u : Dir (k+2)) (i : Fin k) :
    ∃ s : Finset (faceSpace u), (projectedFace (C i) u).carrier = convexHull ℝ (s : Set (faceSpace u)) := by
  classical
  let P := verticesOfPoly C poly
  let L := (faceSpace u).orthogonalProjection.toLinearMap
  refine ⟨(P.activeNodes i u).image L,?_⟩
  change L '' (exposedBody (C i) u).carrier = _
  rw [P.exposed_hull_active,Finset.coe_image,LinearMap.image_convexHull]

theorem tangent_classical_area (C : Refs k) (hk : 0 < k) (poly : ∀ i, isPoly (C i)) (u : Dir (k+2)) :
    ∃ σ : FiniteMeasure (TangentDir u), TangentAreaRep C u σ ∧
      (σ : Measure (TangentDir u)).support.Finite ∧ TangentAtomFormula C u σ := by
  have hn : u.val ≠ 0 := by
    intro h
    have normu : ‖u.val‖ = 1 := by simp
    rw [h,norm_zero] at normu
    exact zero_ne_one normu
  have rank := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn, finrank_euclideanSpace_fin] at rank
  have dim : Module.finrank ℝ (faceSpace u) = k+1 := by change Module.finrank ℝ (ℝ ∙ u.val)ᗮ = k+1; omega
  obtain ⟨σ,H,finite,atoms⟩ := PartI.polyhedral_area (V := faceSpace u) hk dim
    (fun i => projectedFace (C i) u) (projectedFaces_poly C poly u)
  exact ⟨σ,H,finite,atoms⟩

/-- Only geometric matching of the scalar codimension-two face volumes is
required for the local area law. All mixed-area measures and their finite
atom laws are furnished by Part I (2.2), (5.2). -/
theorem localArea_of_incident_volumes {I : Type*} [Fintype I] (C : Refs k) (hk : 0 < k)
    (poly : ∀ i, isPoly (C i)) (u : Dir (k+2)) (loc : I → TangentDir u) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (incidence : ∀ a, projectedEdgeVolume (arcPlane u a)
      (fun i => exposedBody (exposedBody (C i) u) (ambientTangent a)) =
        ∑ i, if loc i = a then w i else 0) :
    TangentAreaRep C u (∑ i, ENNReal.ofReal (w i) • Measure.dirac (loc i)) := by
  obtain ⟨σ,rep,finite,atoms⟩ := tangent_classical_area C hk poly u
  exact tangentArea_of_projected_edges C u σ rep finite atoms loc w hn incidence

end AFStability.Graph
