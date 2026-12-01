import AFStability.GraphArcRestriction

/-! The global mixed-area density is carried by interiors of its positive
arcs; endpoints need no convention. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2.Geometry Set MeasureTheory
variable {k n : ℕ} {ι : Type*}

private theorem measurable_open_image (f : ℝ → Dir n) (hf : Continuous f) (b : ℝ) :
    MeasurableSet (f '' Ioo 0 b) := by
  classical
  let S (p : ℚ × ℚ) : Set (Dir n) := if 0 < (p.1 : ℝ) ∧ (p.2 : ℝ) < b
    then f '' Icc (p.1 : ℝ) (p.2 : ℝ) else ∅
  have eq : f '' Ioo 0 b = ⋃ p, S p := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨r,hr,htr⟩ := exists_rat_btwn ht.1
      obtain ⟨s,hts,hs⟩ := exists_rat_btwn ht.2
      exact mem_iUnion.mpr ⟨(r,s),by simpa only [S,if_pos (And.intro hr hs)] using
        (show f t ∈ f '' Icc (r : ℝ) (s : ℝ) from ⟨t,⟨htr.le,hts.le⟩,rfl⟩)⟩
    · intro h
      obtain ⟨p,hp⟩ := mem_iUnion.mp h
      by_cases good : 0 < (p.1 : ℝ) ∧ (p.2 : ℝ) < b
      · simp only [S,if_pos good] at hp
        obtain ⟨t,ht,rfl⟩ := hp
        exact ⟨t,⟨good.1.trans_le ht.1,ht.2.trans_lt good.2⟩,rfl⟩
      · simp only [S,if_neg good,mem_empty_iff_false] at hp
  rw [eq]
  apply MeasurableSet.iUnion
  intro p
  dsimp only [S]
  split
  · exact (isCompact_Icc.image hf).isClosed.measurableSet
  · exact MeasurableSet.empty

theorem ae_positive_interiors [Fintype ι] (A : Directions (k+2) ι) (positive : ∀ i, 0 ≤ A.weight i) :
    ∀ᵐ u : Dir (k+2) ∂A.arcMeasure, ∃ i, 0 < A.weight i ∧ ∃ t ∈ Ioo 0 (A.len i), A.unitArc i t = u := by
  classical
  let M := ⋃ i : {i // 0 < A.weight i}, A.unitArc i.val '' Ioo 0 (A.len i.val)
  have hm : MeasurableSet M := MeasurableSet.iUnion fun i => measurable_open_image _ (A.continuous_unitArc i.val) _
  suffices M ∈ ae A.arcMeasure by
    apply Filter.Eventually.mono (show ∀ᵐ u : Dir (k+2) ∂A.arcMeasure, u ∈ M from this)
    intro u hu
    obtain ⟨i,t,ht,hu⟩ := mem_iUnion.mp hu
    exact ⟨i.val,i.property,t,ht,hu⟩
  rw [mem_ae_iff,arcMeasure,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : 0 < A.weight i
  · rw [Measure.smul_apply,Measure.map_apply (A.continuous_unitArc i).measurable hm.compl,
      Measure.restrict_apply (hm.compl.preimage (A.continuous_unitArc i).measurable)]
    have sub : A.unitArc i ⁻¹' Mᶜ ∩ Ioc 0 (A.len i) ⊆ {A.len i} := by
      intro t ht
      by_contra hn
      have openIn : t ∈ Ioo 0 (A.len i) := ⟨ht.2.1,lt_of_le_of_ne ht.2.2 hn⟩
      exact ht.1 (mem_iUnion.mpr ⟨⟨i,h⟩,t,openIn,rfl⟩)
    rw [measure_mono_null sub (measure_singleton _),smul_zero]
  · simp [le_antisymm (le_of_not_gt h) (positive i)]

end AFStability.Graph.Directions
