import AFStability.GraphEquatorialDirections
import AFStability.GraphEquatorialArea
import AFStability.GraphFiberPartition

/-! Identification of the fixed equatorial measure and energy as the
equatorial terms of the ambient mixed-area and mixed-volume identities.
The realization hypothesis is the ordinary polytopal refinement from the
spherical pairing theorem. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k n d : ℕ} {I J : Type*}

namespace Directions

def append (A : Directions n I) (B : Directions n J) : Directions n (I ⊕ J) where
  start := Sum.elim A.start B.start
  tangent := Sum.elim A.tangent B.tangent
  unitStart := Sum.rec A.unitStart B.unitStart
  unitTangent := Sum.rec A.unitTangent B.unitTangent
  orthogonal := Sum.rec A.orthogonal B.orthogonal
  len := Sum.elim A.len B.len
  lengthPos := Sum.rec A.lengthPos B.lengthPos
  weight := Sum.elim A.weight B.weight

variable [Fintype I] [Fintype J]

theorem append_arcMeasure (A : Directions (k+2) I) (B : Directions (k+2) J) :
    (A.append B).arcMeasure = A.arcMeasure + B.arcMeasure := by
  unfold arcMeasure; rw [Fintype.sum_sum_type]; rfl

/-- Spherical arc endpoints have zero arclength measure. -/
theorem arcMeasure_equator_zero (A : Directions (k+2) I) (E : Submodule ℝ (Space (k+2)))
    (avoid : ∀ i, A.weight i ≠ 0 → ∀ t ∈ Ioo 0 (A.len i), A.unitArc i t ∉ sphericalEquator E) :
    A.arcMeasure (sphericalEquator E) = 0 := by
  unfold arcMeasure
  rw [Measure.finset_sum_apply]; apply Finset.sum_eq_zero
  intro i _
  by_cases h : A.weight i = 0
  · simp [h]
  rw [Measure.smul_apply,Measure.map_apply (A.continuous_unitArc i).measurable (measurable_sphericalEquator E),
    Measure.restrict_apply ((measurable_sphericalEquator E).preimage (A.continuous_unitArc i).measurable)]
  have he : A.unitArc i ⁻¹' sphericalEquator E ∩ Ioc 0 (A.len i) ⊆ {A.len i} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    by_contra hn
    exact avoid i h x ⟨hx.2.1,lt_of_le_of_ne hx.2.2 hn⟩ hx.1
  rw [measure_mono_null he (measure_singleton _),smul_zero]

end Directions

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)
variable [Fintype J]

/-- Restricting the actual mixed area measure to the equator yields the
finite positive arclength measure with the previously derived coefficients. -/
theorem restrict_area_of_refinements (A : Body d) (D : Refs k) (B : Directions (k+2) J)
    (realized : ((H.directions A).append B).PolyhedralRefinements D)
    (positive : ∀ i, 0 ≤ B.weight i)
    (avoid : ∀ i, B.weight i ≠ 0 → ∀ t ∈ Ioo 0 (B.len i), B.unitArc i t ∉ sphericalEquator (blockSpace C a.val)) :
    (PartI.area D (ball _)).restrict (sphericalEquator (blockSpace C a.val)) = H.area A := by
  let E := blockSpace C a.val
  let S := sphericalEquator E
  let μ := PartI.area D (ball _)
  have heq := ((H.directions A).append B).ball_area_eq D realized (PartI.exists_area D)
    (fun x => by
      cases x with
      | inl i => exact mul_nonneg (by positivity) (H.coefficient_nonneg A i)
      | inr i => exact positive i) μ (PartI.area_spec _ _)
  rw [Directions.append_arcMeasure,H.directions_arclength] at heq
  have heq' : ∀ᵐ u : Dir (k+2) ∂(H.area A : Measure _), u ∈ S :=
    (ae_mem_supp (H.area A)).mono fun u hu => H.area_support A hu
  have hex : (B.arcMeasure).restrict S = 0 := (Measure.restrict_eq_zero.mpr (B.arcMeasure_equator_zero E avoid))
  apply FiniteMeasure.toMeasure_injective
  change (μ.restrict S : Measure (Dir (k+2))) = (H.area A : Measure _)
  rw [FiniteMeasure.restrict_measure_eq,heq,Measure.restrict_add,hex,add_zero]
  exact Measure.restrict_eq_self_of_ae_mem heq'

/-- The angular energy of the fixed equatorial subdivision plus the
ordinary angular terms of all transverse arcs equals the actual ambient
mixed-volume deficit with dimensional normalization n. -/
theorem energy_of_refinements (A : Body d) (D : Refs k) (B : Directions (k+2) J)
    (realized : ((H.directions A).append B).PolyhedralRefinements D) (z : Virtual (k+2)) :
    -(k+2:ℝ) * form D z z = H.angularEnergy A z + (∑ i, B.weight i *
      (let f := fun t => homogeneousEval z (B.arc i t)
       ∫ t in (0:ℝ)..B.len i, deriv f t^2-f t^2)) / (k+1:ℝ) := by
  let f (i : J) (t : ℝ) := homogeneousEval z (B.arc i t)
  let F (i : H.Edge) (t : ℝ) := homogeneousEval z ((H.directions A).arc i t)
  have he := ((H.directions A).append B).mixedVolume_pairing D realized (PartI.exists_area D) z z
  rw [Fintype.sum_sum_type] at he
  change _ = (∑ i, (H.directions A).weight i * ∫ t in (0:ℝ)..(H.directions A).len i,
    F i t*F i t-deriv (F i) t*deriv (F i) t) +
    ∑ i, B.weight i * ∫ t in (0:ℝ)..B.len i, f i t*f i t-deriv (f i) t*deriv (f i) t at he
  simp only [←sq] at he
  rw [show (∑ i, (H.directions A).weight i * ∫ t in (0:ℝ)..(H.directions A).len i,
    F i t ^ 2 - deriv (F i) t ^ 2) = _ from H.directions_energy A z] at he
  have neg (i : J) : (∫ t in (0:ℝ)..B.len i, f i t^2-deriv (f i) t^2) =
      -(∫ t in (0:ℝ)..B.len i, deriv (f i) t^2-f i t^2) := by rw [←intervalIntegral.integral_neg]; simp only [neg_sub]
  simp only [neg,mul_neg,Finset.sum_neg_distrib] at he
  have hn : (k+1:ℝ) ≠ 0 := by positivity
  change _ = H.angularEnergy A z + (∑ i, B.weight i * ∫ t in (0:ℝ)..B.len i, deriv (f i) t^2-f i t^2) / _
  apply (mul_left_cancel₀ hn)
  rw [mul_add,mul_div_cancel₀ _ hn]
  linarith only [he]

end EquatorialSubdivision
end AFStability.Graph
