import AFStability.GraphTiltVolume
import AFStability.GraphFiniteWeights
import AFPart2.Recentering

/-! Projection of affine exposed faces to the transverse planes of an edge. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
open scoped Pointwise
variable {n m : ℕ}

/-- On the hyperplane perpendicular to the chart normal, orthogonal projection
onto the tilted transverse plane is precisely graph lift after projection. -/
theorem project_tilted_perpendicular (H : Submodule ℝ (Space n)) (x₀ : H) (v : Space n)
    (hv : v ∈ Hᗮ) (unit : ‖v‖ = 1) (z : Space n) (hz : inner ℝ z (v + (x₀ : Space n)) = 0) :
    (tiltLift H x₀ v).range.orthogonalProjection z =
      (tiltLift H x₀ v).rangeRestrict (H.orthogonalProjection z) := by
  let h := H.orthogonalProjection z
  have zh (y : H) : inner ℝ (h : Space n) (y : Space n) = inner ℝ z (y : Space n) :=
    Submodule.inner_orthogonalProjection_eq_of_mem_right y z
  have vh (y : H) : inner ℝ (y : Space n) v = 0 := (Submodule.mem_orthogonal H v).mp hv _ y.property
  have vh' (y : H) : inner ℝ v (y : Space n) = 0 := (real_inner_comm _ _).trans (vh y)
  have hz' : inner ℝ z v + inner ℝ z (x₀ : Space n) = 0 := by simpa [inner_add_right] using hz
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjection_apply]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := (tiltLift H x₀ v).range) (v := tiltLift H x₀ v h) ⟨_,rfl⟩
  rintro _ ⟨y,rfl⟩
  change inner ℝ (z - tiltLift H x₀ v h) (tiltLift H x₀ v y) = 0
  rw [tiltLift_apply,tiltLift_apply]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    vh,vh',real_inner_self_eq_norm_sq,unit,one_pow,mul_one,mul_zero,sub_zero,zh]
  have hh : inner ℝ h x₀ = inner ℝ z (x₀ : Space n) := zh x₀
  rw [hh]
  linear_combination -(inner ℝ y x₀) * hz'

/-- Each face in an affine hyperplane can be translated independently. -/
theorem translated_tilted_projection (H : Submodule ℝ (Space n)) (x₀ : H) (v : Space n)
    (hv : v ∈ Hᗮ) (unit : ‖v‖ = 1) (F : Body n)
    (flat : ∀ x ∈ F.carrier, ∀ y ∈ F.carrier, inner ℝ (x-y) (v + (x₀ : Space n)) = 0) :
    Translated ((tiltLift H x₀ v).rangeRestrict '' (H.orthogonalProjection '' F.carrier))
      ((tiltLift H x₀ v).range.orthogonalProjection '' F.carrier) := by
  obtain ⟨p,hp⟩ := F.nonempty
  let A := (tiltLift H x₀ v).range.orthogonalProjection
  let B := (tiltLift H x₀ v).rangeRestrict.comp H.orthogonalProjection.toLinearMap
  have h (x) (hx : x ∈ F.carrier) : A x = (A p - B p) + B x := by
    have e := project_tilted_perpendicular H x₀ v hv unit (x-p) (flat _ hx _ hp)
    change A (x-p) = B (x-p) at e
    rw [map_sub,map_sub] at e
    calc
      A x = (A x - A p) + A p := by abel
      _ = _ := by rw [e]; abel
  refine ⟨A p - B p,?_⟩
  rw [Set.singleton_add]
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨B x,⟨_,⟨x,hx,rfl⟩,rfl⟩,(h x hx).symm⟩
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,hx,h x hx⟩

/-- The complementary factor in the saturated projection formula is the
actual projected-face mixed volume of the chart times its volume Jacobian. -/
theorem tilted_complement_eq_fiberEdgeWeight (W : Submodule ℝ (Space n)) (d : Space n)
    (x₀ : ↥(W ⊓ (ℝ ∙ d)ᗮ)) (v : Space n) (unit : ‖v‖ = 1)
    (hv : v ∈ (W ⊓ (ℝ ∙ d)ᗮ)ᗮ) (F : Fin m → Body n)
    (flat : ∀ i, ∀ x ∈ (F i).carrier, ∀ y ∈ (F i).carrier,
      inner ℝ (x-y) (v + (x₀ : Space n)) = 0) :
    polarization volume (List.ofFn fun i =>
      (tiltLift (W ⊓ (ℝ ∙ d)ᗮ) x₀ v).range.orthogonalProjection '' (F i).carrier) =
      Real.sqrt (1 + ‖x₀‖ ^ 2) * fiberEdgeWeight W d F := by
  let H := W ⊓ (ℝ ∙ d)ᗮ
  let L := List.ofFn fun i => H.orthogonalProjection '' (F i).carrier
  change _ = _ * polarization volume L
  refine Eq.trans ?_ (polarization_tilted_faces H x₀ v hv unit L)
  symm
  apply polarization_of_translated
  apply List.forall₂_of_length_eq_of_get (by simp [L])
  intro i hi _
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn,L]
  exact translated_tilted_projection H x₀ v hv unit _ (flat _)

end AFStability.Graph
