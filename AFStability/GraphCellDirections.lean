import AFStability.GraphFacePatterns

/-! The direction of a chart face is fixed by the labels of its maximizing
vertices. The numerical offsets and the intrinsic chart direction may vary. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ} {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

def pairRows (A : ∀ j, Finset (↥(P.nodes j))) : Finset (Space n) := by
  classical
  exact Finset.univ.biUnion (fun j => (A j).biUnion (fun p => (A j).image (fun q => q.val-p.val)))

def maximumPattern (y : Space n) (j : J) : Finset (↥(P.nodes j)) := by
  classical
  exact Finset.univ.filter (fun p => inner ℝ p.val y = homogeneousSupport (C j) y)

theorem activeRow_pattern {A : ∀ j, Finset (↥(P.nodes j))} {y : Space n}
    (exactPattern : A = P.maximumPattern y) (r : Space n) :
    r ∈ P.pairRows A ↔ r ∈ chartFaceRows P A ∧ inner ℝ r y = 0 := by
  classical
  have active (j) (a : ↥(P.nodes j)) : a ∈ A j ↔ inner ℝ a.val y = homogeneousSupport (C j) y := by
    simp [exactPattern,maximumPattern]
  constructor
  · intro h
    simp only [pairRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image] at h
    obtain ⟨j,p,hp,q,hq,rfl⟩ := h
    constructor
    · simp only [chartFaceRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
      exact ⟨j,p,hp,q.val,q.property,rfl⟩
    · rw [inner_sub_left,(active j p).mp hp,(active j q).mp hq,sub_self]
  · rintro ⟨h,hh⟩
    simp only [chartFaceRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image] at h
    obtain ⟨j,p,hp,q,hq,rfl⟩ := h
    simp only [pairRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
    rw [inner_sub_left,(active j p).mp hp,sub_eq_zero] at hh
    exact ⟨j,p,hp,⟨q,hq⟩,(active j ⟨q,hq⟩).mpr hh,rfl⟩

/-- The tangent direction space is the common kernel of the active projected
vertex differences within `W`. Feasible short displacements prove the reverse
inclusion without imposing a rank or simplicity condition. -/
theorem chartFace_direction (W : Submodule ℝ (Space n)) (v x : Space n) (hx : x ∈ W)
    (A : ∀ j, Finset (↥(P.nodes j))) (exactPattern : A = P.maximumPattern (v+x)) :
    Submodule.span ℝ (P.chartFace W v A - P.chartFace W v A) =
      W ⊓ (Submodule.span ℝ (P.pairRows A : Set (Space n)))ᗮ := by
  classical
  let F := P.chartFace W v A
  let D := Submodule.span ℝ (F-F)
  let U := Submodule.span ℝ (P.pairRows A : Set (Space n))
  have face_test (z : Space n) : z ∈ F ↔ z ∈ W ∧ ∀ r ∈ chartFaceRows P A, inner ℝ r (v+z) ≤ 0 := by
    change z ∈ P.chartFace W v A ↔ _
    rw [P.chartFace_eq_loss]; exact and_congr_right (fun _ => rowLoss_zero)
  have xF : x ∈ F := by
    refine ⟨hx,fun j p hp => ?_⟩
    simpa [exactPattern,maximumPattern] using hp
  have rowZero (z : Space n) (hz : z ∈ F) {r : Space n} (hr : r ∈ P.pairRows A) :
      inner ℝ r (v+z) = 0 := by
    simp only [pairRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image] at hr
    obtain ⟨j,p,hp,q,hq,rfl⟩ := hr
    rw [inner_sub_left,hz.2 j p hp,hz.2 j q hq,sub_self]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,z,hz,rfl⟩
    refine ⟨W.sub_mem hy.1 hz.1,?_⟩
    apply (U.mem_orthogonal' _).mpr
    have ker : U ≤ (innerSL ℝ (y-z)).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      intro r hr
      change inner ℝ (y-z) r = 0
      rw [real_inner_comm,inner_sub_right]
      have a := rowZero y hy hr
      have b := rowZero z hz hr
      simp only [inner_add_right] at a b
      linarith
    exact fun r hr => ker hr
  intro d hd
  have dx : ∀ r ∈ P.pairRows A, inner ℝ r d = 0 := fun r hr =>
    (U.mem_orthogonal d).mp hd.2 r (Submodule.subset_span hr)
  let B := (chartFaceRows P A).filter (fun r => inner ℝ r (v+x) < 0)
  let O := ⋂ r : ↥B, {t : ℝ | inner ℝ r.val (v+(x+t•d)) < 0}
  have op : IsOpen O := isOpen_iInter_of_finite fun r => isOpen_lt
    (continuous_const.inner (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
  have hz : (0:ℝ) ∈ O := mem_iInter.mpr fun r => by
    simpa using (Finset.mem_filter.mp r.property).2
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hz)
  let t := e/2
  have ht : 0 < t := half_pos he
  have htO : t ∈ O := hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using (half_lt_self he))
  have result : x+t•d ∈ F := by
    apply (face_test _).mpr
    refine ⟨W.add_mem hx (W.smul_mem t hd.1),fun r hr => ?_⟩
    by_cases h : inner ℝ r (v+x) = 0
    · have hrow := (P.activeRow_pattern exactPattern r).mpr ⟨hr,h⟩
      simpa only [←add_assoc,inner_add_right,real_inner_smul_right,dx r hrow,mul_zero,add_zero] using
        (show inner ℝ r (v+x) + t * inner ℝ r d ≤ 0 by rw [h,dx r hrow]; simp)
    · have hlt : inner ℝ r (v+x) < 0 := lt_of_le_of_ne (((face_test x).mp xF).2 r hr) h
      exact (show inner ℝ r (v+(x+t•d)) < 0 from mem_iInter.mp htO ⟨r,Finset.mem_filter.mpr ⟨hr,hlt⟩⟩).le
  have hre : x+t•d-x ∈ D := Submodule.subset_span ⟨_,result,_,xF,rfl⟩
  have hscale := D.smul_mem t⁻¹ hre
  simpa only [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using hscale

end AFStability.Graph.PolytopeVertices
