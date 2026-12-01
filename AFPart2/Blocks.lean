import AFPart2.Geometry
import Mathlib.Order.Preorder.Finite
import Lean.Elab.Tactic.Omega
/-! Dimension arguments used in the replacement construction. -/
namespace AFPart2.Geometry
variable {k : ℕ} {C D : Refs k}

theorem critical_of_blockDimensions_le (h : Critical C)
    (hCD : ∀ a, Module.finrank ℝ (blockSpace C a) ≤ Module.finrank ℝ (blockSpace D a)) :
    Critical D := fun a ha => (h a ha).trans (hCD a)

theorem criticalSet_of_criticalSet_enlargement (h : Critical C)
    (hCD : ∀ a, Module.finrank ℝ (blockSpace C a) ≤ Module.finrank ℝ (blockSpace D a))
    {a : Finset (Fin k)} (ha : IsCriticalSet D a) : IsCriticalSet C a :=
  ⟨ha.1, (hCD a).trans_eq ha.2 |>.antisymm (h a ha.1)⟩

/-- Each old maximal critical set whose dimension remains fixed stays maximal. -/
theorem maximalBlock_survives (h : Critical C)
    (hCD : ∀ a, Module.finrank ℝ (blockSpace C a) ≤ Module.finrank ℝ (blockSpace D a))
    (a : MaxBlock C)
    (he : Module.finrank ℝ (blockSpace D a.val) = Module.finrank ℝ (blockSpace C a.val)) :
    ∃ b : MaxBlock D, b.val = a.val := by
  exact ⟨⟨a.val, ⟨a.property.1.1, he.trans a.property.1.2⟩,
      fun s hs has => a.property.2 s (criticalSet_of_criticalSet_enlargement h hCD hs) has⟩, rfl⟩

/-- Every critical set is contained in a maximal one since the collection is finite. -/
theorem exists_maxBlock_over {a : Finset (Fin k)} (ha : IsCriticalSet C a) :
    ∃ b : MaxBlock C, a ⊆ b.val := by
  obtain ⟨b, hab, hb⟩ := Finite.exists_le_maximal (p := IsCriticalSet C) ha
  exact ⟨⟨b, hb.1, fun t ht hbt ↦ le_antisymm hbt (hb.2 ht hbt)⟩, hab⟩

/-- Every new maximal block is an old maximal block if every old maximal
block keeps its dimension under the enlargement. -/
theorem maximalBlock_of_enlargement (h : Critical C)
    (hCD : ∀ a, Module.finrank ℝ (blockSpace C a) ≤ Module.finrank ℝ (blockSpace D a))
    (he : ∀ a : MaxBlock C,
      Module.finrank ℝ (blockSpace D a.val) = Module.finrank ℝ (blockSpace C a.val))
    (b : MaxBlock D) : ∃ a : MaxBlock C, a.val = b.val := by
  obtain ⟨a, hba⟩ :=
    exists_maxBlock_over (criticalSet_of_criticalSet_enlargement h hCD b.property.1)
  have haD : IsCriticalSet D a.val := ⟨a.property.1.1, (he a).trans a.property.1.2⟩
  exact ⟨a, (b.property.2 a.val haD hba).symm⟩

/-- Enlarging directions outside the old maximal blocks preserves exactly the
index sets of the maximal blocks. -/
theorem maximalBlocks_preserved (h : Critical C)
    (enlarge : ∀ i, direction (C i) ≤ direction (D i))
    (fixed : ∀ a : MaxBlock C, ∀ i ∈ a.val, direction (D i) = direction (C i)) :
    Critical D ∧ ∀ s : Finset (Fin k),
      (∃ a : MaxBlock C, a.val = s) ↔ (∃ b : MaxBlock D, b.val = s) := by
  have hCD a : Module.finrank ℝ (blockSpace C a) ≤ Module.finrank ℝ (blockSpace D a) :=
    Submodule.finrank_mono (iSup₂_mono (fun i _ ↦ enlarge i))
  have same (a : MaxBlock C) : blockSpace D a.val = blockSpace C a.val :=
    iSup_congr (fun i ↦ iSup_congr (fun hi ↦ fixed a i hi))
  have he (a : MaxBlock C) :
      Module.finrank ℝ (blockSpace D a.val) = Module.finrank ℝ (blockSpace C a.val) := by
    rw [same a]
  refine ⟨critical_of_blockDimensions_le h hCD, ?_⟩
  intro s
  constructor
  · rintro ⟨a, rfl⟩
    exact maximalBlock_survives h hCD a (he a)
  · rintro ⟨b, rfl⟩
    exact maximalBlock_of_enlargement h hCD he b

/-- The dimension test used to insert two copies of a noncritical reference
body. It supplies the strict margin required for the positive denominators
in the two applications of AF in the forward transfer. -/
theorem outsideBlock_twoCopy_rank (h : Critical C) {i : Fin k}
    (outside : ∀ a : MaxBlock C, i ∉ a.val) (J : Finset (Fin k)) :
    J.card + 2 ≤ Module.finrank ℝ (blockSpace C (insert i J)) := by
  classical
  by_cases hi : i ∈ J
  · rw [Finset.insert_eq_of_mem hi]
    have hbase := h J ⟨i, hi⟩
    have hstrict : Module.finrank ℝ (blockSpace C J) ≠ J.card + 1 := by
      intro heq
      obtain ⟨a, hJa⟩ := exists_maxBlock_over (show IsCriticalSet C J from ⟨⟨i, hi⟩, heq⟩)
      exact outside a (hJa hi)
    omega
  · have hbase := h (insert i J) (Finset.insert_nonempty i J)
    rw [Finset.card_insert_of_notMem hi] at hbase
    omega

/-- The rank bound in the two-block positivity test in Proposition sim.
When J contains both distinct maximal blocks, it strictly contains a critical
block and hence cannot itself be critical. -/
theorem twoBlock_rank_bound (h : Critical C) (a b : MaxBlock C) (hne : a ≠ b)
    (J : Finset (Fin k)) :
    J.card + 2 ≤ Module.finrank ℝ (blockSpace C (J ∪ a.val ∪ b.val)) := by
  classical
  let U := J ∪ a.val ∪ b.val
  have ha : a.val ⊆ U := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hb : b.val ⊆ U := fun x hx => Finset.mem_union_right _ hx
  have hJ : J ⊆ U := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hn : U.Nonempty := a.property.1.1.mono ha
  have hr := h U hn
  have hnc : ¬ IsCriticalSet C U := by
    intro hu
    have h1 := a.property.2 U hu ha
    have h2 := b.property.2 U hu hb
    exact hne (Subtype.ext (h1.trans h2.symm))
  have hs : Module.finrank ℝ (blockSpace C U) ≠ U.card + 1 :=
    fun he => hnc ⟨hn, he⟩
  have hc := Finset.card_le_card hJ
  change J.card + 2 ≤ Module.finrank ℝ (blockSpace C U)
  omega
end AFPart2.Geometry
