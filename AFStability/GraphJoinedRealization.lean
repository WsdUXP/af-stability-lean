import AFStability.GraphMarkedEquatorial
import AFStability.GraphMarkedRealization
import AFStability.GraphActualNetworks
import AFStability.GraphEquatorialSplit

/-! The mixed spherical graph is a genuine polytopal refinement once its
transverse positive edge weights and support coverage have been identified.
Separation across the equator is automatic. -/
noncomputable section
namespace AFStability.Graph.EquatorialSubdivision
open AFPart2.Geometry Set
variable {k d : ℕ} {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
variable (H : EquatorialSubdivision C a e) (A : Body d) {atoms : Finset (Dir (k+2))}
variable (N : AffineFiberNetworks (blockSpace C a.val) atoms) (ξ : Area (k+2))

theorem joined_separation (sep : (N.directions ξ).disjointInteriors) :
    ((H.directions A).append (N.directions ξ)).disjointInteriors := by
  let Q := H.directions A
  let B := N.directions ξ
  have far (i : H.Edge) (j : N.Ind) (u : Dir (k+2))
      (hq : u ∈ openTwoCone (Q.sourceDir i) (Q.targetDir i)) (hb : u ∈ openTwoCone (B.sourceDir j) (B.targetDir j)) : False := by
    obtain ⟨s,_,he⟩ := (Q.mem_openCone_iff_parameter i (H.directions_short A i) u).mp hq
    obtain ⟨t,ht,he'⟩ := (B.mem_openCone_iff_parameter j (N.short ξ j) u).mp hb
    have hu : u.val ∈ (blockSpace C a.val)ᗮ := by
      rw [←he,show Q = H.directions A from rfl,H.directions_arc]
      exact H.arc_mem_equator _ _
    have hf := N.owner ξ j t ht
    rw [he'] at hf
    exact Set.disjoint_left.mp (equator_disjoint_fiber _ _) hu hf
  intro i j x y ne xi yi xj yj
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (H.directions_disjointInteriors A i j x y ne xi yi xj yj)
    | inr j => exact False.elim (far i j x xi xj)
  | inr i =>
    cases j with
    | inl j => exact False.elim (far j i x xj xi)
    | inr j => exact congrArg Sum.inr (sep i j x y ne xi yi xj yj)

theorem joined_refinement (hp : ∀ i ∉ a.val, isPoly (C i)) (hA : isPoly A)
    (sep : (N.directions ξ).disjointInteriors)
    (weights : ∀ i t, t ∈ Ioo 0 ((N.directions ξ).len i) →
      (N.directions ξ).faceWeight (intrinsicReplacement C a e A) i t = (N.directions ξ).weight i)
    (cover : ∀ w ∈ supp (PartI.area (intrinsicReplacement C a e A) (ball _)), ∃ i,
      w ∈ twoCone (((H.directions A).append (N.directions ξ)).sourceDir i)
        (((H.directions A).append (N.directions ξ)).targetDir i)) :
    ((H.directions A).append (N.directions ξ)).PolyhedralRefinements (intrinsicReplacement C a e A) := by
  obtain ⟨j,_⟩ := a.property.1.1
  apply Directions.polyhedral_of_marked_arcs _ _ (Nat.zero_lt_of_lt j.isLt) _ _ (H.joined_separation A N ξ sep) _ cover
  · intro i
    by_cases h : i ∈ a.val
    · simpa only [intrinsicReplacement,if_pos h] using Gluing.embeddedBody_poly e A hA
    · simpa only [intrinsicReplacement,if_neg h] using hp i h
  · rintro (i|i)
    · exact H.directions_short A i
    · exact N.short ξ i
  · rintro (i|i) t ht
    · exact H.directions_faceWeight A i t ht
    · exact weights i t ht

end AFStability.Graph.EquatorialSubdivision
