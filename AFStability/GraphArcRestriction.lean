import AFStability.GraphFiberPartition
import AFStability.GraphMeasuredArcs

/-! Restrict a global spherical arclength density to any union of arcs.
Endpoint memberships are immaterial to the restriction. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2.Geometry Set MeasureTheory
variable {k n : ℕ} {ι : Type*} [Fintype ι]

def keepArcs (A : Directions n ι) (I : Finset ι) : Directions n ι := by
  classical
  exact {A with weight := fun e => if e ∈ I then A.weight e else 0}

/-- On each positive arc, classification of almost every parameter is enough
to restrict the actual measure. No disjointness among endpoints is required. -/
theorem restrict_arcMeasure (A : Directions (k+2) ι) (I : Finset ι)
    (s : Set (Dir (k+2))) (hs : MeasurableSet s) (positive : ∀ e, 0 ≤ A.weight e)
    (classified : ∀ e, 0 < A.weight e → ∀ᵐ t ∂volume.restrict (Ioc 0 (A.len e)),
      A.unitArc e t ∈ s ↔ e ∈ I) : A.arcMeasure.restrict s = (A.keepArcs I).arcMeasure := by
  classical
  apply Measure.ext
  intro Z hZ
  rw [Measure.restrict_apply hZ]
  simp only [arcMeasure,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e _
  let σ := volume.restrict (Ioc 0 (A.len e))
  change ENNReal.ofReal (A.weight e/(k+1:ℝ)) * (Measure.map (A.unitArc e) σ) (Z∩s) =
    ENNReal.ofReal ((if e ∈ I then A.weight e else 0)/(k+1:ℝ)) * (Measure.map (A.unitArc e) σ) Z
  rw [Measure.map_apply (A.continuous_unitArc _).measurable (hZ.inter hs),Measure.map_apply (A.continuous_unitArc _).measurable hZ]
  by_cases zero : A.weight e = 0
  · simp [zero]
  have he := classified e (lt_of_le_of_ne (positive e) (Ne.symm zero))
  by_cases kept : e ∈ I
  · rw [if_pos kept]
    congr 1
    apply measure_congr
    filter_upwards [he] with t ht
    exact propext ⟨And.left,fun hh => ⟨hh,ht.mpr kept⟩⟩
  · have eq : (A.unitArc e ⁻¹' (Z∩s)) =ᵐ[σ] (∅ : Set ℝ) := by
      filter_upwards [he] with t ht
      exact propext ⟨fun h => (kept (ht.mp h.2)).elim,False.elim⟩
    rw [measure_congr eq,measure_empty,mul_zero]
    simp [kept]

/-- A global representation of the ambient mixed area by arcs yields the
precise restricted density needed by `chart_mass_of_bounded_endpoints`. -/
theorem restrict_to_fiber (A : Directions (k+2) ι) (I : Finset ι) (E : Submodule ℝ (Space (k+2)))
    (v : Dir (k+2)) (μ : Area (k+2)) (density : (μ : Measure (Dir (k+2))) = A.arcMeasure)
    (positive : ∀ e, 0 ≤ A.weight e)
    (classified : ∀ e, 0 < A.weight e → ∀ᵐ t ∂volume.restrict (Ioc 0 (A.len e)),
      A.unitArc e t ∈ sphericalFiber E v ↔ e ∈ I) :
    (μ.restrict (sphericalFiber E v) : Measure (Dir (k+2))) = (A.keepArcs I).arcMeasure := by
  rw [FiniteMeasure.restrict_measure_eq,density]
  exact A.restrict_arcMeasure I _ (measurable_sphericalFiber E v) positive classified

end AFStability.Graph.Directions
