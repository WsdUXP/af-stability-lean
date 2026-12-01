import AFStability.GraphEquatorSupportCover
import AFStability.GraphEquatorialSplit
import AFStability.GraphMarkedArcs

/-! Coverage in the exact finite-cone form required by the marked spherical
refinement. The transverse test only concerns open edges off the equator. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {k d n : ℕ}

namespace Directions
variable {I : Type*} (K : Directions n I)

theorem closed_twoCone (i : I) (short : K.len i<Real.pi) : IsClosed (twoCone (K.sourceDir i) (K.targetDir i)) := by
  let q := K.minor i short
  have eq : twoCone (K.sourceDir i) (K.targetDir i) = K.unitArc i '' Icc 0 (K.len i) := by
    ext z
    constructor
    · exact q.point_of_cone
    · rintro ⟨s,hs,rfl⟩
      exact q.positive_combination s hs
  rw [eq]
  exact (isCompact_Icc.image (K.continuous_unitArc i)).isClosed

end Directions
namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

include H in
/-- If the transverse space is a line then a spherical edge contained in
the equator has zero weight. Equatorial endpoints are covered by closure
of the positive transverse arcs. -/
theorem contained_weight_zero_of_rank_le_one (A : Body d) (hk : 0<k)
    {R : Body (k+2)} (ref : ∀ j, refines R (intrinsicReplacement C a e A j)) {i : FanEdge R} (B : EdgeArc R i)
    (rank : Module.finrank ℝ (blockSpace C a.val)ᗮ ≤ 1) (equator : ∀ t, (B.arc.point t).val ∈ (blockSpace C a.val)ᗮ) :
    B.weight (intrinsicReplacement C a e A) = 0 := by
  apply le_antisymm _ (B.weight_nonneg _ ⟨0,hk⟩)
  apply le_of_not_gt
  intro pos
  have hm := H.plane_of_positive_edge B A ref pos equator
  have := Submodule.finrank_mono (H.equatorial _ hm)
  rw [arcPlane_rank] at this
  omega

theorem append_support_covered {J : Type*} [Fintype J] (A : Body d) (hk : 0<k)
    (poly : ∀ j, isPoly (intrinsicReplacement C a e A j)) (R : Body (k+2)) (hr : simple R)
    (ref : ∀ j, refines R (intrinsicReplacement C a e A j)) (B : Directions (k+2) J)
    (short : ∀ i, ((H.directions A).append B).len i<Real.pi)
    (trans : ∀ (i : FanEdge R) (G : EdgeArc R i), 0<G.weight (intrinsicReplacement C a e A) →
      ∀ t ∈ Ioo 0 G.arc.length, (G.arc.point t).val ∉ (blockSpace C a.val)ᗮ →
        ∃ j, G.arc.point t ∈ twoCone (B.sourceDir j) (B.targetDir j)) :
    ∀ w ∈ supp (PartI.area (intrinsicReplacement C a e A) (ball _)),
      ∃ i, w ∈ twoCone (((H.directions A).append B).sourceDir i) (((H.directions A).append B).targetDir i) := by
  let K := (H.directions A).append B
  let T := ⋃ i, twoCone (K.sourceDir i) (K.targetDir i)
  have closed : IsClosed T := isClosed_iUnion_of_finite (fun i => K.closed_twoCone i (short i))
  have cov := H.support_subset_of_transverse A hk poly R hr ref T closed (fun i t ht =>
    mem_iUnion.mpr ⟨Sum.inl i,(K.minor (.inl i) (short _)).positive_combination t ht⟩)
    (fun i G pos t ht off => by
      obtain ⟨j,hj⟩ := trans i G pos t ht off
      exact mem_iUnion.mpr ⟨Sum.inr j,hj⟩)
  exact fun w hw => mem_iUnion.mp (cov hw)

end EquatorialSubdivision
end AFStability.Graph
