import AFStability.GraphTiltVolume

/-! The two orthogonal summands of the face plane of a non-equatorial chart line. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry
variable {n : ℕ}

def lineFacePlane (p d : Space n) : Submodule ℝ (Space n) :=
  (ℝ ∙ p)ᗮ ⊓ (ℝ ∙ d)ᗮ

def blockFacetPlane (L : Submodule ℝ (Space n)) (v : Space n) :=
  L ⊓ (ℝ ∙ v)ᗮ

/-- After removal of the local facet plane the face plane is the graph
over the transverse hyperplane. This is an orthogonal direct sum. -/
theorem chart_face_plane (L : Submodule ℝ (Space n)) (v d : Space n) (hv : v ∈ L)
    (unit : ‖v‖ = 1) (hd : d ∈ Lᗮ) (x₀ : ↥(Lᗮ ⊓ (ℝ ∙ d)ᗮ)) :
    lineFacePlane (v+(x₀ : Space n)) d =
      blockFacetPlane L v ⊔ (tiltLift (Lᗮ ⊓ (ℝ ∙ d)ᗮ) x₀ v).range ∧
    (tiltLift (Lᗮ ⊓ (ℝ ∙ d)ᗮ) x₀ v).range ≤ (blockFacetPlane L v)ᗮ := by
  let H := Lᗮ ⊓ (ℝ ∙ d)ᗮ
  have ortho (p : Space n) (hp : p ∈ L) (q : Space n) (hq : q ∈ Lᗮ) :
      inner ℝ p q = 0 := (Submodule.mem_orthogonal L _).mp hq p hp
  have left : blockFacetPlane L v ≤ lineFacePlane (v+(x₀ : Space n)) d := by
    intro w hw
    rcases (show w ∈ L ∧ w ∈ (ℝ ∙ v)ᗮ from hw) with ⟨hl,hwv⟩
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (ortho _ hl _ hd)⟩
    rw [inner_add_right,ortho _ hl _ x₀.property.1,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hwv,zero_add]
  have right : (tiltLift H x₀ v).range ≤ lineFacePlane (v+(x₀ : Space n)) d := by
    rintro _ ⟨y,rfl⟩
    rw [tiltLift_apply]
    have hy : inner ℝ (y : Space n) v = 0 := (real_inner_comm _ _).trans (ortho _ hv _ y.property.1)
    have hdy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property.2
    constructor
    · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simp only [inner_sub_left,inner_add_right,real_inner_smul_left,hy,ortho _ hv _ x₀.property.1,
        real_inner_self_eq_norm_sq,unit,one_pow,mul_one,mul_zero,sub_zero]
      change 0 - inner ℝ y x₀ + inner ℝ y x₀ = 0
      ring
    · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simp [inner_sub_left,real_inner_smul_left,hdy,ortho _ hv _ hd]
  refine ⟨le_antisymm ?_ (sup_le left right),?_⟩
  · intro z hz
    let w := Lᗮ.orthogonalProjection z
    have hzv := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz.1
    have hzd := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz.2
    have hz0 : inner ℝ z v + inner ℝ z (x₀ : Space n) = 0 := by simpa [inner_add_right] using hzv
    have wd : inner ℝ w.val d = 0 := (Submodule.inner_orthogonalProjection_eq_of_mem_right (⟨d,hd⟩ : Lᗮ) z).trans hzd
    let w' : H := ⟨w.val,w.property,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr wd⟩
    let y := tiltLift H x₀ v w'
    have hlocal : z-y ∈ blockFacetPlane L v := by
      have hzw : z - w.val ∈ L := by
        have h := Lᗮ.sub_starProjection_mem_orthogonal z
        rw [Submodule.orthogonal_orthogonal] at h
        exact h
      have hwv : inner ℝ (w' : Space n) v = 0 := (real_inner_comm _ _).trans (ortho _ hv _ w.property)
      have hxx : inner ℝ w' x₀ = inner ℝ z (x₀ : Space n) :=
        Submodule.inner_orthogonalProjection_eq_of_mem_right (⟨x₀.val,x₀.property.1⟩ : Lᗮ) z
      constructor
      · change z - tiltLift H x₀ v w' ∈ L
        rw [tiltLift_apply,sub_sub_eq_add_sub]
        convert L.add_mem hzw (L.smul_mem (inner ℝ w' x₀) hv) using 1 <;> abel
      · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        change inner ℝ (z - tiltLift H x₀ v w') v = 0
        rw [tiltLift_apply,inner_sub_left,inner_sub_left,real_inner_smul_left,
          hwv,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,hxx]
        linarith
    exact Submodule.mem_sup.mpr ⟨z-y,hlocal,y,⟨w',rfl⟩,by abel⟩
  · rintro _ ⟨y,rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    rw [tiltLift_apply,inner_sub_right,real_inner_smul_right,
      ortho _ hw.1 _ y.property.1,Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw.2]
    ring

end AFStability.Graph
