import AFStability.GraphCanonicalAtlas
import AFStability.GraphCanonicalTransverseCover
import AFStability.GraphJoinedCoverage
import AFStability.GraphNetworkFaceWeights
import AFStability.GraphPositiveBalance
import AFStability.GraphPositiveSeparation

/-! The canonical spherical chart graph satisfies both the mixed-area
refinement and the Kirchhoff balance used in the one-block estimate. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Gluing Graph Set MeasureTheory
open scoped Classical
variable {k d : ℕ}

theorem canonicalFanComparison {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d)
    (P : PolytopeVertices (outerSlots C a.val).get) : CanonicalFanComparison hc a poly e ξ P := by
  let E := blockSpace C a.val
  let U := (finite_transverse_support hc a poly).toFinset
  let H := equatorialSubdivision a e poly U
  refine fun A ν full surf hA _ data => ?_
  let N := P.positiveNetworks (intrinsicAtoms_inside e data.1) a.val
  let η := ambientMeasure e ν
  let T := intrinsicReplacement C a e A
  let Q := H.directions A
  have polyT (i : Fin k) : isPoly (T i) := by
    by_cases hi : i ∈ a.val
    · simpa only [T,intrinsicReplacement,if_pos hi] using embeddedBody_poly e A hA
    · simpa only [T,intrinsicReplacement,if_neg hi] using poly i hi
  have realized : (Q.append (N.directions η)).PolyhedralRefinements T := by
    apply H.joined_refinement_of_transverse A N η poly hA
      (P.positiveNetworks_disjointInteriors (intrinsicAtoms_inside e data.1) a.val η)
      (PolytopeVertices.positiveNetworks_faceWeight C a e P A hA ν surf data.1)
    intro R hr ref i G pos t ht off
    exact G.canonical_transverse_cover C hc a e A full hA ν surf data.1 P polyT hr ref pos t ht off
  refine ⟨realized,fun i => ?_⟩
  have orth (j t) : (Q.unitArc j t).val ∈ Eᗮ := by
    rw [show Q.unitArc j t = _ from H.directions_arc A j t]
    exact H.arc_mem_equator _ _
  exact P.positiveNetworks_balanced (intrinsicAtoms_inside e data.1) a.val T Q orth η realized i
    (intrinsicAtoms_positive e data.1 i.val i.property)

end AFStability.OneBlock
namespace AFStability

theorem canonicalFanExistence : CanonicalFanExistence :=
  fun _ _ _ a hc _ poly e ξ _ => OneBlock.canonicalFanComparison hc a poly e ξ _

end AFStability
