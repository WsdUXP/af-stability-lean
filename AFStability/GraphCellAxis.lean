import AFStability.GraphPositiveCell
import AFStability.GraphChartWeight

/-! The affine line of a rank-one transverse pattern has the same normal
two-plane as the spherical edge, for either unit orientation of the cell. -/
noncomputable section
namespace AFStability.Graph.EdgeArc
open AFPart2.Geometry Set
open scoped Pointwise
variable {k : ℕ} {J : Type*} {R : Body (k+2)} {g : FanEdge R} (G : EdgeArc R g)

theorem cell_axis_coordinates {B : J → Body (k+2)} (P : PolytopeVertices B)
    (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (hv : v.val ∈ E)
    (ref : ∀ j, refines R (B j)) (fiber : ∀ w ∈ openTwoCone G.src G.dst, w ∈ sphericalFiber E v)
    (a : Space (k+2)) (unit : ‖a‖ = 1) :
    let F := P.chartFace Eᗮ v.val (P.maximumPattern G.arc.midpoint.val)
    let D := Submodule.span ℝ (F-F)
    Module.finrank ℝ D = 1 → a ∈ D →
    a ∈ Eᗮ ∧ (∀ z ∈ F, v.val+z ∈ arcPlane G.src G.arc.tangent) ∧
    ∃ (x₀ : ↥(Eᗮ ⊓ (ℝ ∙ a)ᗮ)) (t c : ℝ), 0 < c ∧
      G.arc.midpoint.val = c • (v.val+(x₀ : Space (k+2))+t•a) ∧
      (lineFacePlane (v.val+(x₀ : Space (k+2))) a)ᗮ = arcPlane G.src G.arc.tangent := by
  intro F D rank ha
  let M := arcPlane G.src G.arc.tangent
  have DE : D ≤ Eᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    exact Eᗮ.sub_mem hp.1 hq.1
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := G.transverse_cell_chord P E v hv ref fiber
  have vx : v.val+x ∈ M := ex ▸ M.smul_mem _ (G.arc.point_in_plane _)
  have diff : y-x ∈ D := Submodule.subset_span ⟨y,hy,x,hx,rfl⟩
  have DM : D ≤ M := by
    intro z hz
    have nd : (⟨y-x,diff⟩ : D) ≠ 0 := fun h => sub_ne_zero.mpr ne (congrArg Subtype.val h)
    obtain ⟨r,h⟩ := exists_smul_eq_of_finrank_eq_one rank nd (⟨z,hz⟩ : D)
    have h' : r • (y-x) = z := congrArg Subtype.val h
    rw [← h']
    apply M.smul_mem
    simpa only [add_sub_add_left_eq_sub] using M.sub_mem ey vx
  refine ⟨DE ha,?_,?_⟩
  · intro z hz
    have h := DM (Submodule.subset_span (show z-x ∈ F-F from ⟨z,hz,x,hx,rfl⟩))
    exact (show v.val+z = (v.val+x)+(z-x) by abel) ▸ M.add_mem vx h
  · let t := inner ℝ x a
    let x₀ := x - t • a
    have ax : inner ℝ x₀ a = 0 := by simp [x₀,t,inner_sub_left,real_inner_smul_left,unit]
    have hx₀ : x₀ ∈ Eᗮ ⊓ (ℝ ∙ a)ᗮ := ⟨Eᗮ.sub_mem hx.1 (Eᗮ.smul_mem t (DE ha)),Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ax⟩
    have he : v.val+x = v.val+x₀+t•a := by dsimp [x₀]; abel
    let b := v.val+x₀
    have mb : b ∈ M := (show b = (v.val+x)-t•a by dsimp [b,x₀]; abel) ▸ M.sub_mem vx (M.smul_mem t (DM ha))
    have nz : 0 < Real.sqrt (1+‖x‖^2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨⟨x₀,hx₀⟩,t,(Real.sqrt (1+‖x‖^2))⁻¹,inv_pos.mpr nz,?_,?_⟩
    · rw [←he,←ex,smul_smul,inv_mul_cancel₀ nz.ne',one_smul]
    · have hba : inner ℝ b a = 0 := by rw [show b = v.val+x₀ from rfl,inner_add_left,(Submodule.mem_orthogonal E a).mp (DE ha) v.val hv,ax,add_zero]
      have hbn : b ≠ 0 := by
        intro hb
        have h := congrArg (inner ℝ v.val) hb
        change inner ℝ v.val (v.val+x₀) = inner ℝ v.val 0 at h
        simp [inner_add_right,(Submodule.mem_orthogonal E x₀).mp hx₀.1 v.val hv] at h
      have han : a ≠ 0 := by intro h; simp [h] at unit
      have eq : Mᗮ = lineFacePlane b a := by
        apply Submodule.eq_of_le_of_finrank_le
        · exact le_inf (Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mb))
            (Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (DM ha)))
        · have dim := lineFacePlane_rank b a hbn han hba
          have dim' := M.finrank_add_finrank_orthogonal
          rw [show Module.finrank ℝ M = 2 from arcPlane_rank _ _,finrank_euclideanSpace_fin] at dim'
          omega
      change (lineFacePlane b a)ᗮ = M
      rw [←eq,Submodule.orthogonal_orthogonal]

end AFStability.Graph.EdgeArc
