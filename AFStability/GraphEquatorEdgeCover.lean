import AFStability.GraphEquatorCircleCover
import AFStability.GraphArcEquatorCuts
import AFStability.GraphWeightedSubdivision

/-! A true positive edge contained in the equator is in one of the
listed two-planes. Testing two interior normals identifies that plane
from the unchanged outside faces. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {k n d : ℕ}

namespace MinorArc
variable {u v : Dir n} (q : MinorArc u v)

theorem point_open (t : ℝ) (ht : t ∈ Ioo 0 q.length) : q.point t ∈ openTwoCone u v := by
  simpa only [q.point_zero,q.point_last] using
    (q.point_mem_open_subcone le_rfl le_rfl q.positive (show t∈Icc 0 q.length from ⟨ht.1.le,ht.2.le⟩)).mpr ht

theorem twoNormalPlane_interior {r s : ℝ} (hr : 0<r) (hrs : r<s) (hs : s<q.length) :
    twoNormalPlane (q.point r) (q.point s) = arcPlane u q.tangent := by
  let P := twoNormalPlane (q.point r) (q.point s)
  have pr : (q.point r).val ∈ P := Submodule.subset_span (mem_insert _ _)
  have ps : (q.point s).val ∈ P := Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
  have all := circle_contained_of_two_points P u.val q.tangent.val.val hr hrs (hs.trans q.short) pr ps
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x h
    rcases (show x=(q.point r).val ∨ x=(q.point s).val by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h) with e|e
    · exact e ▸ q.point_in_plane r
    · exact e ▸ q.point_in_plane s
  · apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      simpa only [circle,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using all 0
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      simpa only [circle,Real.cos_pi_div_two,Real.sin_pi_div_two,one_smul,zero_smul,zero_add] using all (Real.pi/2)

end MinorArc
namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)
variable {R : Body (k+2)} {i : FanEdge R} (B : EdgeArc R i)

theorem plane_of_positive_edge (A : Body d) (ref : ∀ j, refines R (intrinsicReplacement C a e A j))
    (nz : 0 < B.weight (intrinsicReplacement C a e A))
    (eqtor : ∀ s, (B.arc.point s).val ∈ (blockSpace C a.val)ᗮ) : arcPlane B.src B.arc.tangent ∈ H.planes := by
  let q := B.arc
  let r := q.length/3
  let s := 2*q.length/3
  have p := q.positive
  have hr : r ∈ Ioo 0 q.length := ⟨by dsimp [r];linarith,by dsimp [r];linarith⟩
  have hs : s ∈ Ioo 0 q.length := ⟨by dsimp [s];linarith,by dsimp [s];linarith⟩
  have rs : r<s := by dsimp [r,s]; linarith
  have plane := q.twoNormalPlane_interior hr.1 rs hs.2
  have faces : outsideFaces a (q.point r)=outsideFaces a (q.point s) := by
    funext j
    have ref' : refines R (C j.val) := by simpa [intrinsicReplacement,j.property] using ref j.val
    obtain ⟨y,hy,hu,hv⟩ := B.supporting_point ref'
    apply SetLike.coe_injective
    exact (face_open_twoCone hy hu hv (q.point_open r hr)).trans (face_open_twoCone hy hu hv (q.point_open s hs)).symm
  have pos := B.weight_at (intrinsicReplacement C a e A) ref (q.point_open r hr)
  have nz' : projectedEdgeVolume (twoNormalPlane (q.point r) (q.point s))
      (fun j => exposedBody (intrinsicReplacement C a e A j) (q.point r)) ≠ 0 := by
    rw [plane,←pos]
    exact nz.ne'
  rw [←plane]
  exact H.complete _ _ (eqtor r) (eqtor s) faces (plane ▸ arcPlane_rank _ _) A nz'

theorem cover_equatorial_edge (A : Body d) (ref : ∀ j, refines R (intrinsicReplacement C a e A j))
    (nz : 0<B.weight (intrinsicReplacement C a e A)) (eqtor : ∀ s, (B.arc.point s).val ∈ (blockSpace C a.val)ᗮ)
    (t : ℝ) : ∃ f : H.Edge, ∃ s ∈ Icc 0 ((H.directions A).len f), (H.directions A).unitArc f s = B.arc.point t :=
  H.circle_covered A ⟨_,H.plane_of_positive_edge B A ref nz eqtor⟩ _ (B.arc.point_in_plane t)

end EquatorialSubdivision
end AFStability.Graph
