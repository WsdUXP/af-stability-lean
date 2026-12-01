import AFPart2.BlockPositivity
import AFPart2.SupportOperations
/-! Under criticality, the maximal mixed area measure spans the ambient
Euclidean space. Only the usual dimension criterion and the area formula
are used. -/
noncomputable section
open Set MeasureTheory
namespace AFPart2.Geometry
theorem supportSpan_of_critical {k : ℕ} {C : Refs k} {μ : Area (k+2)}
    (hc : Critical C) (positive : MixedVolumeDimensionCriterion k)
    (hμ : IsArea C (ball _) μ) : supportSpan μ = ⊤ := by
  classical
  let U := supportSpan μ
  by_contra h
  have horth : Uᗮ ≠ ⊥ := by
    intro hbot
    exact h (Submodule.orthogonal_eq_bot_iff.mp hbot)
  have hd : 1 ≤ Module.finrank ℝ Uᗮ := Submodule.one_le_finrank_iff.mpr horth
  let T := subspaceBall Uᗮ
  have hm : 0 < mv C T (ball _) := by
    apply (positive C T (ball _)).2.mpr
    intro J
    rw [direction_subspaceBall,direction_ball, sup_top_eq, sup_top_eq]
    have hn : Module.finrank ℝ (⊤ : Submodule ℝ (Space (k+2))) = k+2 := by simp [Space]
    have hj : J.card ≤ k := by simpa using J.card_le_univ
    rw [hn]
    have hfirst : J.card ≤ Module.finrank ℝ (blockSpace C J) := by
      by_cases hJ : J.Nonempty
      · exact (Nat.le_succ _).trans (hc J hJ)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]
    have hmix : J.card+1 ≤ Module.finrank ℝ ↥(blockSpace C J ⊔ Uᗮ) := by
      by_cases hJ : J.Nonempty
      · exact (hc J hJ).trans (Submodule.finrank_mono le_sup_left)
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hJ] using
          hd.trans (Submodule.finrank_mono (le_sup_right : Uᗮ ≤ blockSpace C J ⊔ Uᗮ))
    exact ⟨hfirst,hmix,by omega,by omega⟩
  have hz : (∫ u, supportFn T u ∂(μ : Measure (Dir (k+2)))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure (Dir (k+2))))] with u hu
    have huU : (u : Space (k+2)) ∈ U := Submodule.subset_span ⟨u,hu,rfl⟩
    obtain ⟨x,hx,he⟩ := exists_supportPoint T u
    rw [← he,real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hx.2 _ huU
  have he := hμ T
  rw [hz] at he
  have hpos : 0 < ((k+2 : ℕ) : ℝ) * mv C T (ball _) := mul_pos (by positivity) hm
  exact hpos.ne' he.symm
end AFPart2.Geometry
