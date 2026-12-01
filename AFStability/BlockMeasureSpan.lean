import AFStability.BlockProjection
import AFPart2.Spanning
import AFPart2.Compact

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k : ℕ}

private theorem block_union (C : Refs k) (s t : Finset (Fin k)) :
    blockSpace C (s ∪ t) = blockSpace C s ⊔ blockSpace C t := by
  apply le_antisymm
  · apply iSup₂_le
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (le_iSup₂_of_le i h le_rfl : direction (C i) ≤ blockSpace C s).trans le_sup_left
    · exact (le_iSup₂_of_le i h le_rfl : direction (C i) ≤ blockSpace C t).trans le_sup_right
  · apply sup_le <;> apply iSup₂_le <;> intro i hi
    · exact le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl
    · exact le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl

/-- Adding an extra test subspace F to a saturated block gives strictly
positive mixed volume precisely on the transverse side of the rank test. -/
theorem transverse_dimension {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (F : Submodule ℝ (Space (k+2))) (hn : ¬ F ≤ blockSpace C a.val) :
    DimensionTest C (blockSpace C a.val) F := by
  classical
  intro J
  let E := blockSpace C a.val
  have hnon := a.property.1.1
  have hjoin := hc (J ∪ a.val) (hnon.mono Finset.subset_union_right)
  rw [block_union] at hjoin
  have card : J.card ≤ (J ∪ a.val).card := Finset.card_le_card Finset.subset_union_left
  have first : J.card ≤ Module.finrank ℝ (blockSpace C J) := by
    rcases J.eq_empty_or_nonempty with h|h
    · simp [h]
    · exact (Nat.le_succ _).trans (hc J h)
  have fne : F ≠ ⊥ := fun h => hn (h ▸ bot_le)
  have second : J.card+1 ≤ Module.finrank ℝ ↥(blockSpace C J ⊔ F) := by
    rcases J.eq_empty_or_nonempty with h|h
    · rw [h,Finset.card_empty,zero_add]
      exact (Submodule.one_le_finrank_iff.mpr fne).trans (Submodule.finrank_mono le_sup_right)
    · exact (hc J h).trans (Submodule.finrank_mono le_sup_left)
  refine ⟨first,by omega,second,?_⟩
  have mono := Submodule.finrank_mono
    (le_sup_left : (blockSpace C J ⊔ E) ≤ blockSpace C J ⊔ E ⊔ F)
  by_cases ha : a.val ⊆ J
  · have hs : blockSpace C a.val ≤ blockSpace C J :=
      iSup₂_le fun i hi => le_iSup₂_of_le i (ha hi) le_rfl
    have hr := hc J (hnon.mono ha)
    by_cases hj : J = a.val
    · subst J
      rw [sup_idem]
      have hs' : E < E ⊔ F := lt_of_le_of_ne le_sup_left (fun h => hn ((le_sup_right : F ≤ E ⊔ F).trans h.ge))
      have hh := Submodule.finrank_lt_finrank_of_lt hs'
      dsimp [E] at hh
      rw [a.property.1.2] at hh
      exact hh
    · have hnot : ¬ IsCriticalSet C J := fun h => hj (a.property.2 J h ha).symm
      have hh : Module.finrank ℝ (blockSpace C J) ≠ J.card+1 := fun e => hnot ⟨hnon.mono ha,e⟩
      exact (show J.card+2 ≤ Module.finrank ℝ (blockSpace C J) by omega).trans
        (Submodule.finrank_mono (le_sup_left.trans le_sup_left))
  · have hlt : J.card < (J ∪ a.val).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,fun h => ha (h ▸ Finset.subset_union_right)⟩)
    exact (show J.card+2 ≤ Module.finrank ℝ ↥(blockSpace C J ⊔ E) by dsimp [E]; omega).trans mono

private theorem orthogonal_of_support_zero {n : ℕ} (E : Submodule ℝ (Space n)) (u : Dir n)
    (h : supportFn (subspaceBall E) u = 0) : (u : Space n) ∈ Eᗮ := by
  apply (Submodule.mem_orthogonal E _).mpr
  have neg (w : Space n) (hw : w ∈ E) : inner ℝ w (u : Space n) ≤ 0 := by
    by_cases hz : w = 0
    · simp [hz]
    have hn := norm_pos_iff.mpr hz
    have hm : ‖w‖⁻¹ • w ∈ (subspaceBall E).carrier := by
      refine ⟨?_, E.smul_mem _ hw⟩
      simp [Metric.mem_closedBall,norm_smul,hn.ne']
    have hh := inner_le_supportFn (subspaceBall E) u hm
    rw [real_inner_smul_left,h] at hh
    exact nonpos_of_mul_nonpos_right hh (inv_pos.mpr hn)
  intro w hw
  exact le_antisymm (neg w hw) (by simpa using neg (-w) (E.neg_mem hw))

/-- The area measure associated to a maximal block ball has support
spanning exactly the orthogonal complement of the block. -/
theorem block_measure_span {C : Refs k} (hc : Critical C) (a : MaxBlock C) :
    supportSpan (PartI.area C (subspaceBall (blockSpace C a.val))) = (blockSpace C a.val)ᗮ := by
  classical
  let E := blockSpace C a.val
  let B := subspaceBall E
  let μ := PartI.area C B
  let U := supportSpan μ
  have horig := PartI.area_spec C B
  have hzero := (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion k)
    (fun _ => le_rfl) (fun _ => rfl)).1 a
  have hbb : mv C B B = 0 := by simpa [criticalBall,B,E] using hzero
  have hnon (u : Dir (k+2)) : 0 ≤ supportFn B u := by
    simpa using inner_le_supportFn B u (show (0 : Space (k+2)) ∈ B.carrier from
      ⟨Metric.mem_closedBall_self zero_le_one,E.zero_mem⟩)
  have habs : absIntegral μ (continuousVirtual (atom B)) = 0 := by
    have h := horig B
    rw [hbb,mul_zero] at h
    simpa [absIntegral,continuousVirtual,abs_of_nonneg (hnon _)] using h
  have hsub : U ≤ Eᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact orthogonal_of_support_zero E u (by simpa [continuousVirtual] using
      eq_zero_on_support_of_absIntegral_eq_zero μ _ habs u hu)
  apply le_antisymm hsub
  by_contra hn
  have hnot : ¬ Uᗮ ≤ E := by
    intro h
    exact hn (by simpa using Submodule.orthogonal_le h)
  have hm : 0 < mv C B (subspaceBall Uᗮ) := by
    apply (PartI.dimension_criterion k C _ _).2.mpr
    simpa [B,E,direction_subspaceBall] using transverse_dimension hc a Uᗮ hnot
  have hz : (∫ u, supportFn (subspaceBall Uᗮ) u ∂(μ : Measure (Dir (k+2)))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_supp μ] with u hu
    have huU : (u : Space (k+2)) ∈ U := Submodule.subset_span ⟨u,hu,rfl⟩
    obtain ⟨x,hx,he⟩ := exists_supportPoint (subspaceBall Uᗮ) u
    rw [←he,real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hx.2 _ huU
  have hi := horig (subspaceBall Uᗮ)
  change (∫ u, supportFn (subspaceBall Uᗮ) u ∂(μ : Measure (Dir (k+2)))) = _ at hi
  rw [hz,mv_symm C (subspaceBall Uᗮ) B] at hi
  have hp := mul_pos (by positivity : 0 < ((k+2 : ℕ) : ℝ)) hm
  exact hp.ne' hi.symm

end AFStability
