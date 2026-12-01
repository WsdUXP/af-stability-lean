import AFStability.GraphEquatorCandidateCover
import AFStability.GraphJoinedRealization

/-! Spherical refinement of the joined chart graph, using open affine
charts to check its transverse part and the actual equatorial candidates. -/
noncomputable section
namespace AFStability.Graph.EquatorialSubdivision
open AFPart2 AFPart2.Geometry Set
variable {k d : ℕ} {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
variable (H : EquatorialSubdivision C a e) (A : Body d) {atoms : Finset (Dir (k+2))}
variable (N : AffineFiberNetworks (blockSpace C a.val) atoms) (ξ : Area (k+2))

theorem joined_refinement_of_transverse (poly : ∀ i ∉ a.val, isPoly (C i)) (hp : isPoly A)
    (sep : (N.directions ξ).disjointInteriors)
    (weights : ∀ i t, t ∈ Ioo 0 ((N.directions ξ).len i) →
      (N.directions ξ).faceWeight (intrinsicReplacement C a e A) i t = (N.directions ξ).weight i)
    (trans : ∀ (R : Body (k+2)), simple R → (∀ j, refines R (intrinsicReplacement C a e A j)) →
      ∀ (i : FanEdge R) (G : EdgeArc R i), 0 < G.weight (intrinsicReplacement C a e A) →
      ∀ t ∈ Ioo 0 G.arc.length, (G.arc.point t).val ∉ (blockSpace C a.val)ᗮ →
      ∃ j, G.arc.point t ∈ twoCone ((N.directions ξ).sourceDir j) ((N.directions ξ).targetDir j)) :
    ((H.directions A).append (N.directions ξ)).PolyhedralRefinements (intrinsicReplacement C a e A) := by
  obtain ⟨j,_⟩ := a.property.1.1
  have hpoly (i : Fin k) : isPoly (intrinsicReplacement C a e A i) := by
    by_cases hi : i ∈ a.val
    · simpa only [intrinsicReplacement,if_pos hi] using Gluing.embeddedBody_poly e A hp
    · simpa only [intrinsicReplacement,if_neg hi] using poly i hi
  obtain ⟨R,hr,_,_,ref⟩ := Quantitative.finiteRefinement (regular_refinements _) _ hpoly
  apply H.joined_refinement A N ξ poly hp sep weights
  apply H.append_support_covered A (Nat.zero_lt_of_lt j.isLt) hpoly R hr ref (N.directions ξ) _ (trans R hr ref)
  rintro (i|i)
  · exact H.directions_short A i
  · exact N.short ξ i

end AFStability.Graph.EquatorialSubdivision
