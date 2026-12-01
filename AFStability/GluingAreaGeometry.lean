import AFStability.GluingCharts
import AFStability.GluingMass

/-! The area, projection, and duality data for the three chosen corners
are consequences of the Part I classical geometry. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
open scoped RealInnerProductSpace
namespace AFStability.Gluing
variable {k n d : ℕ}

theorem ambient_centered {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    {ξ : Area d} (h : normalMean ξ = 0) (v : Space n) :
    (∫ u, linearFn v u ∂(ambientMeasure e ξ : Measure (Dir n))) = 0 := by
  let L : Space d →L[ℝ] ℝ := ((innerSL ℝ) v).comp (E.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have he : (∫ u, linearFn v u ∂(ambientMeasure e ξ : Measure (Dir n))) =
      ∫ u : Dir d, L (u : Space d) ∂(ξ : Measure (Dir d)) := moment_ambient e ξ (lin n v)
  have hI : Integrable (fun u : Dir d => (u : Space d)) (ξ : Measure (Dir d)) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,L.integral_comp_comm hI]
  change L (normalMean ξ) = 0
  rw [h,map_zero]

theorem exists_unchanged_areas {C : Refs k} (hc : Critical C) (a b : MaxBlock C) :
    ∃ ξ : Unchanged a b → Area (k+2),
      (∀ j, IsIntrinsicArea C j.val.val (blockSpace C j.val.val) (ξ j)) ∧
      ∀ j (v : Space (k+2)), (∫ x, linearFn v x ∂(ξ j : Measure (Dir (k+2)))) = 0 := by
  have h (j : Unchanged a b) := PartI.intrinsic_area_exists C hc j.val (intrinsicCoordinates C j.val)
  choose μ hμ using h
  exact ⟨fun j => ambientMeasure (intrinsicCoordinates C j.val) (μ j),
    fun j => ambient_original j.val (hμ j),
    fun j => ambient_centered (intrinsicCoordinates C j.val) (PartI.intrinsic_area_centered hc _ _ (hμ j))⟩

theorem sampleGeometry_from_partI {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (ξ : Unchanged a b → Area (k+2)) (hi : ∀ t, IsIntrinsicArea C t.val.val (blockSpace C t.val.val) (ξ t))
    (cent : ∀ t (v : Space (k+2)), (∫ x, linearFn v x ∂(ξ t : Measure (Dir (k+2)))) = 0)
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : PolytopalLaw C a Ω) (Q : PolytopalLaw C b Λ) (x : Ω) (y : Λ) :
    Nonempty (SampleGeometry C a b ξ (P.body x) (Q.body y)) := by
  let A := P.body x
  let B := Q.body y
  have corner (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :=
    cornerFromCharts hc a b hab ξ hi i j (cornerCharts_at hc a b hab i j).some (unchangedProjection_of_intrinsic hc a b ξ hi)
      (pair_orthogonalSupport hc a b i j a) (pair_orthogonalSupport hc a b i j b)
  have comp (c d : MaxBlock C) (hc' : ∀ u : Unchanged a b, c ≠ u.val) (hd' : ∀ u : Unchanged a b, d ≠ u.val)
      (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :=
    comparisonFromCharts a b ξ (blockSpace C d.val) C (pairRefs C a b i j) (ballOf C c) (ballOf C d)
      (pairBlock_measure_span hc a b i j d) cent (fun t => projection_ratio hc a b ξ hi i j c d t (hc' t) (hd' t))
      (comparisonCharts_at hc a b ξ hi i j (ballOf C d))
  obtain ⟨e,f,g,h⟩ := corner_area_identities hc a b hab P Q x y
  exact ⟨⟨(corner (some A) none).some,(corner none (some B)).some,(corner (some A) (some B)).some,
    comp a b (fun t => t.property.1.symm) (fun t => t.property.2.symm) (some A) none,
    comp b a (fun t => t.property.2.symm) (fun t => t.property.1.symm) none (some B),e,f,g,h⟩⟩

end AFStability.Gluing
