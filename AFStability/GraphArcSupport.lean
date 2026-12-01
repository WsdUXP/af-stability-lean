import AFStability.GraphMeasuredArcs

/-! Every point of a positive-weight closed arc belongs to the support of
the actual arclength measure, including both endpoints. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2.Geometry Filter Set MeasureTheory
open scoped Topology
variable {k : ℕ} {E : Type*} [Fintype E]

theorem positive_arc_supported (A : Directions (k+2) E) (e : E) (weight : 0 < A.weight e) :
    ∀ t ∈ Icc 0 (A.len e), A.unitArc e t ∈ A.arcMeasure.support := by
  classical
  have inside (t : ℝ) (ht : t ∈ Ioo 0 (A.len e)) :
      A.unitArc e t ∈ A.arcMeasure.support := by
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨O,hOU,hO,htO⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hOU)
    unfold arcMeasure
    rw [Measure.finset_sum_apply]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun i =>
      (ENNReal.ofReal (A.weight i / (k+1:ℝ)) • Measure.map (A.unitArc i) (volume.restrict (Ioc 0 (A.len i)))) O)
      (fun i _ => zero_le _) (Finset.mem_univ e))
    dsimp only
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (A.continuous_unitArc e).measurable hO.measurableSet,
      Measure.restrict_apply (hO.measurableSet.preimage (A.continuous_unitArc e).measurable)]
    apply pos_iff_ne_zero.mpr
    apply mul_ne_zero (ENNReal.ofReal_pos.mpr (div_pos weight (by positivity))).ne'
    apply ne_of_gt
    have mem : (A.unitArc e ⁻¹' O) ∩ Ioc 0 (A.len e) ∈ 𝓝 t :=
      inter_mem ((A.continuous_unitArc e).continuousAt.preimage_mem_nhds (hO.mem_nhds htO))
        (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
    exact (Measure.mem_support_iff_forall t).mp (by simp [Measure.support_eq_univ]) _ mem
  have closed : IsClosed (A.unitArc e ⁻¹' A.arcMeasure.support) :=
    Measure.isClosed_support.preimage (A.continuous_unitArc e)
  intro t ht
  exact closure_minimal inside closed (by rwa [closure_Ioo (A.lengthPos e).ne])

end AFStability.Graph.Directions
