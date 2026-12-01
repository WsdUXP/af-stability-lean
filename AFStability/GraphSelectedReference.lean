import AFStability.GraphEquatorialBound
import AFStability.GraphReferenceSample
import AFStability.OneBlockTraceComparison

/-! Fix the edge-test list first, then choose the polytopal reference,
then use the matching signature for every later replacement. -/
noncomputable section
namespace AFStability.Graph.EquatorialSubdivision
open AFPart2 AFPart2.Geometry Gluing OneBlock MeasureTheory Set
variable {k d : ℕ} {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
variable (H : EquatorialSubdivision C a e)

theorem select_reference (hc : Critical C) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ) :
    ∃ (m : ℕ) (g : Fin m → C(Dir d,ℝ)) (A₁ : Body d) (ν₁ : Area d),
      direction A₁ = ⊤ ∧ IsSurfaceArea A₁ ν₁ ∧ isPoly A₁ ∧ (0 : Space d) ∈ A₁.carrier ∧
      SampleData ξ ν₁ ∧ (∀ j, moment ν₁ (g j) = moment ξ (g j)) ∧
      ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν →
        (∀ j, moment ν (g j) = moment ξ (g j)) →
        H.arclength A = H.arclength A₁ ∧ ∀ z, H.angularEnergy A z = H.angularEnergy A₁ z := by
  obtain ⟨m,g,control⟩ := H.matching hc
  obtain ⟨A,ν,full,surf,hp,h0,data,exactness⟩ := polytopal_reference_for_tests hc a e ξ source m g
  exact ⟨m,g,A,ν,full,surf,hp,h0,data,exactness,fun B η hB hη h =>
    control B A hB full η ν hη surf (fun j => (h j).trans (exactness j).symm)⟩

/-- All trace-comparison and normalization inputs for the selected
polytopal reference follow from its actual sample data. -/
theorem reference_control_for_sample {J : Type*} [Fintype J] (hc : Critical C) (outside : ∀ i ∉ a.val, isPoly (C i))
    (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ) (A : Body d) (ν : Area d)
    (full : direction A = ⊤) (surf : IsSurfaceArea A ν) (poly : isPoly A) (data : SampleData ξ ν)
    (B : Directions (k+2) J) (real : ((H.directions A).append B).PolyhedralRefinements (intrinsicReplacement C a e A))
    (pos : ∀ i, 0 ≤ B.weight i) (U : Set (Dir (k+2)))
    (base : supp (PartI.area C (subspaceBall (blockSpace C a.val))) ⊆ U)
    (R : ℝ) (foot : B.ChartFootprints (blockSpace C a.val) U R) :
    ∃ K ≥ (0:ℝ), ∀ z : Virtual (k+2), (∀ u ∈ U, eval z u = 0) →
      0 ≤ H.angularEnergy A z ∧ absIntegral (H.area A) (virtualTrace _ z) ≤ K * Real.sqrt (H.angularEnergy A z) := by
  let T := intrinsicReplacement C a e A
  let X : LocalBody C a := ⟨embeddedBody e A,embeddedBody_inside e _,embeddedBody_full e A full⟩
  let b := replaceLabel hc a X a
  have ht : Critical T := label_critical hc a X
  have hp (j : Fin k) : isPoly (T j) := by
    by_cases h : j ∈ a.val
    · simpa [T,intrinsicReplacement,h] using embeddedBody_poly e A poly
    · simpa [T,intrinsicReplacement,h] using outside j h
  have he : blockSpace T b.val = blockSpace C a.val := label_space hc a X a
  have hν : supp (PartI.area T (subspaceBall (blockSpace T b.val))) ⊆ U := by
    rw [he,repeated_area_eq e source A full surf data.2.1]; exact base
  obtain ⟨L,hL,hc'⟩ := one_block_trace_comparison ht b
  exact H.reference_control A T ht hp b he B real pos U hν R foot hL hc'

end AFStability.Graph.EquatorialSubdivision
