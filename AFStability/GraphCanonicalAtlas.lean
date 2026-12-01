import AFStability.GraphAtlas
import AFStability.GraphPositiveConnectivity
import AFStability.GraphNetworkMarks
import AFStability.GraphCanonicalData

/-! Theorem 1 reduced to ordinary spherical refinement and Kirchhoff
balance of the explicit positive-face graphs. Every vertex, edge,
coefficient, intrinsic atom and constant is determined by the bodies. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Gluing Graph Set MeasureTheory
open scoped Classical
variable {k d : ℕ}

theorem realization_of_canonical_fans {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d)
    (P : PolytopeVertices (outerSlots C a.val).get) (model : CanonicalFanComparison hc a poly e ξ P) :
    PolytopalNetworkRealization hc a poly e ξ := by
  let E := blockSpace C a.val
  let U := (finite_transverse_support hc a poly).toFinset
  let H := equatorialSubdivision a e poly U
  obtain ⟨c,bounded⟩ := P.positiveNetworkBounds E a.val
  refine ⟨c,fun A ν full surf hpoly center data => ?_⟩
  let N := canonicalNetworks a P e ν data.1
  let T := intrinsicReplacement C a e A
  let J : LocalBody C a := ⟨embeddedBody e A,embeddedBody_inside e _,embeddedBody_full e A full⟩
  let b := replaceLabel hc a J a
  let η := ambientMeasure e ν
  let Q := H.directions A
  let I := intrinsicAtoms e ν data.1
  have ht : Critical T := label_critical hc a J
  have hp (j : Fin k) : isPoly (T j) := by
    by_cases h : j ∈ a.val
    · simpa [T,intrinsicReplacement,h] using embeddedBody_poly e A hpoly
    · simpa [T,intrinsicReplacement,h] using poly j h
  have space : blockSpace T b.val = E := label_space hc a J a
  have intrinsic : IsIntrinsicArea T b.val E η := by
    rw [show b.val = a.val from label_val _ _ _ _]
    exact ambient_repeated a A surf (fun i hi => by simp [T,intrinsicReplacement,hi])
  have qpos (j) : 0 ≤ Q.weight j := mul_nonneg (by positivity) (H.coefficient_nonneg A j)
  have qeq (j t) : (Q.unitArc j t).val ∈ Eᗮ := by
    rw [show Q.unitArc j t = _ from H.directions_arc A j t];exact H.arc_mem_equator _ _
  have ⟨fan,balanced⟩ := model A ν full surf hpoly center data
  have ⟨count,rad,lower⟩ := bounded I (intrinsicAtoms_inside e data.1)
  have cover : ∀ u ∈ supp η, u ∈ I := fun _ h => intrinsicAtoms_covers e data.1 h
  have conn (i : I) := P.positiveNetworks_connected (intrinsicAtoms_inside e data.1) a.val b ht hp space Q qpos qeq
    η intrinsic cover fan balanced i (intrinsicAtoms_positive e data.1 i.val i.property)
  exact ⟨⟨I,cover,N,count,rad,lower,conn,balanced,
    P.positiveNetworks_marked hc a poly (intrinsicAtoms_inside e data.1),fan⟩⟩

end AFStability.OneBlock
namespace AFStability
open AFPart2.Geometry OneBlock

def CanonicalFanExistence : Prop := ∀ (k d : ℕ) (C : Refs k) (a : MaxBlock C) (hc : Critical C)
    (_ : centeredRefs C) (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (ξ : Area d), PartI.IsCoordinateArea C a e ξ → CanonicalFanComparison hc a poly e ξ (outerVertices a poly)

theorem theoremOne_of_canonical_fans (geometry : CanonicalFanExistence) : TheoremOne := by
  apply theoremOne_of_networks
  intro k d C a hc center poly e ξ source
  exact realization_of_canonical_fans hc a poly e ξ _ (geometry k d C a hc center poly e ξ source)

end AFStability
