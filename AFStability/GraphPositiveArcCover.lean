import AFStability.GraphArcSupport

/-! A closed set contains the full support of arclength as soon as it
contains the interiors of its positive edges. This includes all terminal
points and does not require classifying facet rays separately. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2.Geometry Set MeasureTheory
set_option maxHeartbeats 650000
variable {k : ℕ} {I : Type*} [Fintype I]

theorem support_subset_of_positive_interiors (A : Directions (k+2) I)
    (weights : ∀ i, 0 ≤ A.weight i) (T : Set (Dir (k+2))) (closed : IsClosed T)
    (cover : ∀ i, 0 < A.weight i → ∀ t ∈ Ioo 0 (A.len i), A.unitArc i t ∈ T) :
    A.arcMeasure.support ⊆ T := by
  apply Measure.support_subset_of_isClosed closed
  rw [mem_ae_iff,arcMeasure,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases zero : A.weight i = 0
  · simp [zero]
  have pos := lt_of_le_of_ne (weights i) (Ne.symm zero)
  rw [Measure.smul_apply,Measure.map_apply (A.continuous_unitArc i).measurable closed.measurableSet.compl,
    Measure.restrict_apply (closed.measurableSet.compl.preimage (A.continuous_unitArc i).measurable)]
  have sub : A.unitArc i ⁻¹' Tᶜ ∩ Ioc 0 (A.len i) ⊆ {A.len i} := by
    intro x hx
    by_contra hn
    exact hx.1 (cover i pos x ⟨hx.2.1,lt_of_le_of_ne hx.2.2 (by simpa using hn)⟩)
  rw [measure_mono_null sub (measure_singleton _),smul_zero]

/-- The support is exactly the finite union of positive closed arcs. -/
theorem support_eq_positive_arcs (A : Directions (k+2) I) (weights : ∀ i, 0 ≤ A.weight i) :
    A.arcMeasure.support = ⋃ i : {i : I // 0 < A.weight i}, A.unitArc i.val '' Icc 0 (A.len i.val) := by
  classical
  apply Set.Subset.antisymm
  · apply A.support_subset_of_positive_interiors weights _
      (isClosed_iUnion_of_finite (fun i : {i : I // 0 < A.weight i} => (isCompact_Icc.image (A.continuous_unitArc i.val)).isClosed))
    intro i hi s hs
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,s,Ioo_subset_Icc_self hs,rfl⟩
  · intro u hu
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hu
    exact A.positive_arc_supported i.val i.property s hs

end AFStability.Graph.Directions
