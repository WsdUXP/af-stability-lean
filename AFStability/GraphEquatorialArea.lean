import AFStability.GraphEquatorialMeasure
import AFStability.GraphEquatorialPositive

/-! The finite equatorial arclength measure as an ambient finite measure,
with actual equatorial support. -/
noncomputable section
namespace AFStability.Graph.EquatorialSubdivision
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k d : ℕ} {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
variable (H : EquatorialSubdivision C a e)

theorem coefficient_nonneg (A : Body d) (i : H.Edge) : 0 ≤ H.coefficient A i := by
  obtain ⟨j,_⟩ := a.property.1.1
  exact div_nonneg (projectedEdgeVolume_nonneg i.1.val (H.rank _ i.1.property) _ j) (by positivity)

theorem continuous_arcp (i : H.Edge) : Continuous (H.arcp i) := by
  apply Continuous.subtype_mk
  unfold circle
  fun_prop

theorem arclength_mass (A : Body d) :
    H.arclength A univ = ∑ i : H.Edge, ENNReal.ofReal (H.coefficient A i) * ENNReal.ofReal (H.right i-H.left i) := by
  rw [arclength,Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,Measure.map_apply (H.continuous_arcp i).measurable MeasurableSet.univ]
  simp [Real.volume_Ioc]

def area (A : Body d) : Area (k+2) :=
  ⟨H.arclength A,⟨by
    rw [H.arclength_mass]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩⟩

theorem area_support (A : Body d) :
    supp (H.area A) ⊆ {u : Dir (k+2) | u.val ∈ (blockSpace C a.val)ᗮ} := by
  let S := {u : Dir (k+2) | u.val ∈ (blockSpace C a.val)ᗮ}
  have closed : IsClosed S := ((blockSpace C a.val)ᗮ).closed_of_finiteDimensional.preimage continuous_subtype_val
  apply Measure.support_subset_of_isClosed closed
  rw [mem_ae_iff]
  change H.arclength A Sᶜ = 0
  rw [arclength,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hempty : H.arcp i ⁻¹' Sᶜ = ∅ := eq_empty_iff_forall_notMem.mpr (fun s hs => hs (H.arc_mem_equator i s))
  rw [Measure.smul_apply,Measure.map_apply (H.continuous_arcp i).measurable closed.isOpen_compl.measurableSet,hempty,measure_empty,smul_zero]

end AFStability.Graph.EquatorialSubdivision
