import AFStability.GenericOffsets
import AFStability.PolytopeGeometryHalfspaces
import AFPart2.CommonFan
import AFPart2.InnerPolytope

noncomputable section
namespace AFStability
open AFPart2.Geometry Set Topology
variable {n : ℕ}

/-- Adjoining a full-dimensional inner polytope, translating and scaling
reduces the refinement problem to polytopes between two concentric balls. -/
theorem bounded_refinement_input (W : Body n) (hp : isPoly W) :
    ∃ V : Body n, isPoly V ∧ 0 ∈ interior V.carrier ∧ V ≤ ball n ∧ refines V W := by
  obtain ⟨P,hP,_,_,hd,_⟩ := innerPolytopeApproximation (ball n)
    (show (0 : Space n) ∈ (ball n).carrier from Metric.mem_closedBall_self zero_le_one)
  obtain ⟨o,r,hr,hball⟩ := Polar.interior_ball P (hd.trans (direction_ball n))
  obtain ⟨w,hw⟩ := W.nonempty'
  let z := -(w+o)
  let A := pointBody z + (W+P)
  have pz : isPoly (pointBody z) := ⟨{z},by simp [pointBody]⟩
  have pA : isPoly A := poly_add pz (poly_add hp hP)
  have ballA : Metric.closedBall (0 : Space n) r ⊆ A.carrier := by
    intro x hx
    refine ⟨z,by simp [pointBody],w+(o+x),⟨w,hw,o+x,?_,rfl⟩,?_⟩
    · apply hball
      simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    · dsimp [z]; abel
  obtain ⟨M,hM⟩ := A.isCompact'.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let c := (1+|M|)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c • A,poly_smul pA c,?_,?_,?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨c*r,mul_pos hc hr,fun x hx => ?_⟩
    refine ⟨c⁻¹ • x,ballA ?_,smul_inv_smul₀ hc.ne' _⟩
    have hh : ‖x‖ < c*r := by simpa [Metric.mem_ball] using hx
    change dist (c⁻¹ • x) 0 ≤ r
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).mpr hh.le
  · rintro x ⟨y,hy,rfl⟩
    change dist (c • y) 0 ≤ 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    apply (inv_mul_le_iff₀ (by positivity : 0 < 1+|M|)).mpr
    have hh := hM y hy
    change ‖y‖ ≤ M at hh
    linarith [le_abs_self M]
  · exact refines_trans (refines_scale_both A hc).2
      (refines_trans (sum_refines_right _ _) (sum_refines_left _ _))

/-- The actual convex body cut out by inward perturbations. -/
def cutBody (W : Body n) (H : FacetHalfspaces W) (b : H.rays → ℝ)
    (hb : ∀ i, 0 < b i ∧ b i < supportFn W i.val) : Body n where
  carrier := {x | ∀ i, inner ℝ (i.val : Space n) x ≤ b i}
  nonempty' := ⟨0,fun i => by simpa using (hb i).1.le⟩
  isCompact' := by
    apply W.isCompact'.of_isClosed_subset
    · have he : {x : Space n | ∀ i, inner ℝ (i.val : Space n) x ≤ b i} =
          ⋂ i, {x : Space n | inner ℝ (i.val : Space n) x ≤ b i} := by ext; simp
      rw [he]
      exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
    · intro x hx
      exact (H.intersects x).2 fun i => (real_inner_comm x _ ▸ hx i).trans (hb i).2.le
  convex' := by
    have he : {x : Space n | ∀ i, inner ℝ (i.val : Space n) x ≤ b i} =
          ⋂ i, {x : Space n | inner ℝ (i.val : Space n) x ≤ b i} := by ext; simp
    rw [he]
    exact convex_iInter fun i => convex_halfSpace_le (innerSL ℝ (i.val : Space n)).toLinearMap.isLinear _

theorem cutBody_interior (W : Body n) (H : FacetHalfspaces W) (b : H.rays → ℝ)
    (hb : ∀ i, 0 < b i ∧ b i < supportFn W i.val) :
    0 ∈ interior (cutBody W H b hb).carrier := by
  let G := ⋂ i : H.rays, {x : Space n | inner ℝ (i.val : Space n) x < b i}
  have hg : IsOpen G := isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_const.inner continuous_id) continuous_const
  have hz : (0 : Space n) ∈ G := mem_iInter.mpr fun i => by simpa using (hb i).1
  have hsub : G ⊆ (cutBody W H b hb).carrier := by
    intro x hx i
    exact (show inner ℝ (i.val : Space n) x < b i from mem_iInter.mp hx i).le
  exact interior_maximal hsub hg hz

theorem full_of_origin_interior (Q : Body n) (h0 : 0 ∈ interior Q.carrier) : direction Q = ⊤ := by
  rw [← AffineSubspace.direction_top (k:=ℝ) (V:=Space n) (P:=Space n)]
  have he : affineSpan ℝ Q.carrier = ⊤ := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    rw [Q.convex'.convexHull_eq]
    exact ⟨0,h0⟩
  rw [←he,direction_affineSpan]
  rfl

end AFStability
