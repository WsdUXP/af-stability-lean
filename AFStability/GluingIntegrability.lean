import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! No continuous choice of Minkowski solutions is needed for the random
two-block estimate. The quadratic deficit is separately continuous on
the intrinsic rules. Its slices have a nonnegative integrable mean. -/
noncomputable section
open MeasureTheory Set Topology
namespace AFStability.Gluing
variable {Ω Λ : Type*} [TopologicalSpace Ω] [TopologicalSpace Λ]
  [MeasurableSpace Ω] [MeasurableSpace Λ] [BorelSpace Ω] [BorelSpace Λ]
  [TopologicalSpace.MetrizableSpace Ω] [SecondCountableTopology Ω] [CompactSpace Λ]

theorem integrable_separate_nonneg (μ : Measure Ω) (ν : Measure Λ) [IsFiniteMeasure ν]
    (a : Ω → ℝ) (c : Ω × Λ → ℝ) (ha : Integrable a μ) (hc : ∀ z, 0 ≤ c z)
    (left : ∀ y, Continuous fun x => c (x,y)) (right : ∀ x, Continuous fun y => c (x,y))
    (mean : ∀ x, (∫ y, c (x,y) ∂ν) = a x) : Integrable c (μ.prod ν) := by
  have hm : Measurable c := measurable_uncurry_of_continuous_of_measurable (u := fun x y => c (x,y))
    left (fun x => (right x).measurable)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun x => (right x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),?_⟩
  have hr (x : Ω) : (∫ y, ‖c (x,y)‖ ∂ν) = a x := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hc _)] using mean x
  simpa only [hr] using ha

end AFStability.Gluing
