import AFStability.GraphEquatorEdgeCover
import AFStability.GraphPositiveArcCover
import AFStability.GraphRealizedRefinement

/-! The finite closed candidate graph covers the actual mixed area support.
Equatorial intersections of transverse edges are obtained by continuity;
they need not themselves lie on an equatorial edge. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory Filter Topology
variable {k d : ℕ}

private theorem fill_finite_marks {X : Type*} [TopologicalSpace X] (g : ℝ → X) (cont : Continuous g)
    {S : Set X} (closed : IsClosed S) (B : Finset ℝ) (L : ℝ)
    (inside : ∀ t ∈ Ioo 0 L, t ∉ B → g t ∈ S) : ∀ t ∈ Ioo 0 L, g t ∈ S := by
  intro t ht
  by_contra hn
  let U := Ioo 0 L ∩ g ⁻¹' Sᶜ
  have op : IsOpen U := isOpen_Ioo.inter (closed.isOpen_compl.preimage cont)
  have infinite := infinite_of_mem_nhds t (op.mem_nhds (show t∈U from ⟨ht,hn⟩))
  apply infinite
  apply B.finite_toSet.subset
  rintro r ⟨hi,ho⟩
  by_contra hb
  exact ho (inside r hi hb)

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

/-- For an actual common fan, it suffices to check only open true-edge
points off the equator and the already enumerated fixed equatorial arcs. -/
theorem support_subset_of_transverse (A : Body d) (hk : 0<k)
    (poly : ∀ j, isPoly (intrinsicReplacement C a e A j)) (R : Body (k+2)) (hr : simple R)
    (ref : ∀ j, refines R (intrinsicReplacement C a e A j)) (S : Set (Dir (k+2))) (closed : IsClosed S)
    (equator : ∀ i t, t ∈ Icc 0 ((H.directions A).len i) → (H.directions A).unitArc i t ∈ S)
    (trans : ∀ (i : FanEdge R) (B : EdgeArc R i), 0 < B.weight (intrinsicReplacement C a e A) →
      ∀ t ∈ Ioo 0 B.arc.length, (B.arc.point t).val ∉ (blockSpace C a.val)ᗮ → B.arc.point t ∈ S) :
    supp (PartI.area (intrinsicReplacement C a e A) (ball _)) ⊆ S := by
  classical
  let D := intrinsicReplacement C a e A
  letI : Fintype (FanEdge R) := (edgeSet_finite hr).fintype
  let O := orientFan R
  let B := O.edgeArc hr
  let G := EdgeArc.directions B (fun i => (B i).weight D)
  have weights (i) : 0 ≤ G.weight i := (B i).weight_nonneg D ⟨0,hk⟩
  have ar := G.ball_area_eq D (actual_polyhedral_refinements D hk poly hr ref O) (PartI.exists_area D)
    weights (PartI.area D (ball _)) (PartI.area_spec _ _)
  change ((PartI.area D (ball _) : Measure (Dir (k+2))).support) ⊆ S
  rw [ar]
  apply G.support_subset_of_positive_interiors weights S closed
  intro i pos
  obtain ⟨marks,_,_,all | rare⟩ := arc_subspace_marks G i (blockSpace C a.val)ᗮ (B i).arc.short
  · intro t _
    obtain ⟨j,s,hs,eq⟩ := H.cover_equatorial_edge (B i) A ref pos all t
    change (B i).arc.point t ∈ S
    rw [←eq]; exact equator j s hs
  · apply fill_finite_marks (G.unitArc i) (G.continuous_unitArc i) closed marks
    intro t ht hm
    exact trans i (B i) pos t ht (fun w => hm ((rare t ht).mp w))

end EquatorialSubdivision
end AFStability.Graph
