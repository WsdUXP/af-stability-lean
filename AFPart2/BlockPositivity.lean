import AFPart2.Simultaneous
import AFPart2.MeasureApproximation

/-! The positivity and diagonal-vanishing inputs of Proposition sim, deduced
from the ordinary dimension criterion for positivity of genuine mixed volumes. -/
noncomputable section
open Set
open scoped Pointwise
namespace AFPart2.Geometry
variable {k n : ℕ}

theorem direction_subspaceBall (E : Submodule ℝ (Space n)) :
    direction (subspaceBall E) = E := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact E.sub_mem hx.2 hy.2
  · intro x hx
    by_cases hz : x = 0
    · simp [hz]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hz
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ (subspaceBall E).carrier := by
      refine ⟨?_, E.smul_mem _ hx⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    have h0 : (0 : Space n) ∈ (subspaceBall E).carrier :=
      ⟨Metric.mem_closedBall_self (by norm_num), E.zero_mem⟩
    have hs : y ∈ direction (subspaceBall E) :=
      Submodule.subset_span ⟨y, hy, 0, h0, sub_zero _⟩
    simpa [y, smul_smul, hnorm.ne'] using (direction (subspaceBall E)).smul_mem ‖x‖ hs

theorem direction_ball (n : ℕ) : direction (ball n) = ⊤ := by
  have h : subspaceBall (⊤ : Submodule ℝ (Space n)) = ball n := by
    ext x
    simp [subspaceBall, ball]
  rw [← h, direction_subspaceBall]

/-- All partial replacements enlarge individual directions; the full span
inside each original maximal block stays fixed. -/
theorem partialReplacement_spaces {C D : Refs k} (hc : Critical C) (hD : anyReplacement C D)
    (I : Finset (MaxBlock C)) :
    (∀ i, direction (C i) ≤ direction (partialReplacement C D I i)) ∧
    (∀ a : MaxBlock C, blockSpace (partialReplacement C D I) a.val = blockSpace C a.val) := by
  classical
  have grow (i : Fin k) : direction (C i) ≤ direction (partialReplacement C D I i) := by
    by_cases hi : ∃ a ∈ I, i ∈ a.val
    · have hex := hi
      obtain ⟨a, _, ha⟩ := hex
      rcases hD.2 a with ⟨A,_,hdir, h, _⟩ | h
      · simp only [partialReplacement, if_pos hi, h i ha, hdir]
        exact le_iSup₂_of_le i ha le_rfl
      · simp [partialReplacement, hi, h i ha]
    · simp [partialReplacement, hi]
  refine ⟨grow, ?_⟩
  intro a
  apply le_antisymm _ (iSup₂_mono fun i _ => grow i)
  apply iSup₂_le
  intro i hi
  have hle : direction (C i) ≤ blockSpace C a.val := le_iSup₂_of_le i hi le_rfl
  by_cases hsel : ∃ b ∈ I, i ∈ b.val
  · have he := hsel
    obtain ⟨b, _, hb⟩ := he
    have hba := maxBlock_eq_of_common_index hc b a hb hi
    subst b
    rcases hD.2 a with ⟨A,_,hdir,h,_⟩ | h
    · simp only [partialReplacement, if_pos hsel, h i hi, hdir]
      exact le_rfl
    · simpa [partialReplacement, hsel, h i hi] using hle
  · simpa [partialReplacement, hsel] using hle

/-- All four types of subcollections in the standard mixed-volume positivity
test: omit both new bodies, include either one, or include both. -/
def DimensionTest (D : Refs k) (U V : Submodule ℝ (Space (k+2))) : Prop :=
  ∀ J : Finset (Fin k), J.card ≤ Module.finrank ℝ (blockSpace D J) ∧
    J.card + 1 ≤ Module.finrank ℝ ↥(blockSpace D J ⊔ U) ∧
    J.card + 1 ≤ Module.finrank ℝ ↥(blockSpace D J ⊔ V) ∧
    J.card + 2 ≤ Module.finrank ℝ ↥(blockSpace D J ⊔ U ⊔ V)

def MixedVolumeDimensionCriterion (k : ℕ) : Prop :=
  ∀ (D : Refs k) (A B : Body (k+2)), 0 ≤ mv D A B ∧
    (0 < mv D A B ↔ DimensionTest D (direction A) (direction B))

private theorem dimBounds {C D : Refs k} (hc : Critical C)
    (grow : ∀ i, direction (C i) ≤ direction (D i)) (a : MaxBlock C) (J : Finset (Fin k)) :
    J.card ≤ Module.finrank ℝ (blockSpace D J) ∧
    J.card + 1 ≤ Module.finrank ℝ ↥(blockSpace D J ⊔ blockSpace C a.val) := by
  have hd : Module.finrank ℝ (blockSpace C J) ≤ Module.finrank ℝ (blockSpace D J) := Submodule.finrank_mono
    (iSup₂_mono (fun i (_ : i ∈ J) => grow i) : blockSpace C J ≤ blockSpace D J)
  by_cases hJ : J.Nonempty
  · have hr := hc J hJ
    have hsup := Submodule.finrank_mono (le_sup_left : blockSpace D J ≤ blockSpace D J ⊔ blockSpace C a.val)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    have hr := Submodule.finrank_mono (le_sup_right : blockSpace C a.val ≤ blockSpace D ∅ ⊔ blockSpace C a.val)
    rw [a.property.1.2] at hr
    simp only [Finset.card_empty, zero_add, Nat.zero_le, true_and]
    omega

/-- The three local scalar inputs of the compatibility induction. -/
theorem blockBall_tests_of_spaces {C T : Refs k} (hc : Critical C)
    (positive : MixedVolumeDimensionCriterion k)
    (grow' : ∀ i, direction (C i) ≤ direction (T i))
    (fixed' : ∀ a : MaxBlock C, blockSpace T a.val = blockSpace C a.val) :
    (∀ a : MaxBlock C, form T (criticalBall C a) (criticalBall C a) = 0) ∧
    (∀ a b : MaxBlock C, a ≠ b → 0 < form T (criticalBall C b) (criticalBall C a)) ∧
    (∀ a : MaxBlock C, 0 < form T (criticalBall C a) (atom (ball _))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [criticalBall, form_atom]
    apply le_antisymm _ (positive _ _ _).1
    apply le_of_not_gt
    intro hp
    obtain ⟨_,_,_,hh⟩ := (positive _ _ _).2.mp hp a.val
    change _ ≤ Module.finrank ℝ ↥(blockSpace T a.val ⊔ _ ⊔ _) at hh
    rw [fixed', direction_subspaceBall, sup_idem, sup_idem, a.property.1.2] at hh
    omega
  · intro a b hab
    simp only [criticalBall, form_atom]
    apply (positive _ _ _).2.mpr
    simp only [direction_subspaceBall]
    intro J
    obtain ⟨h0, hb⟩ := dimBounds hc grow' b J
    refine ⟨h0, hb, (dimBounds hc grow' a J).2, ?_⟩
    apply le_trans (twoBlock_rank_bound hc b a hab.symm J)
    apply Submodule.finrank_mono
    apply iSup₂_le
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with hj | hi
      · exact ((grow' i).trans (le_iSup₂_of_le i hj le_rfl)).trans (le_sup_left.trans le_sup_left)
      · exact (le_iSup₂_of_le i hi le_rfl : direction (C i) ≤ blockSpace C b.val).trans
          (le_sup_right.trans le_sup_left)
    · exact (le_iSup₂_of_le i h le_rfl : direction (C i) ≤ blockSpace C a.val).trans le_sup_right
  · intro a
    simp only [criticalBall, form_atom]
    apply (positive _ _ _).2.mpr
    intro J
    rw [direction_subspaceBall, direction_ball, sup_top_eq, sup_top_eq, finrank_top,
      finrank_euclideanSpace_fin]
    have hcard := Finset.card_le_univ J
    simp only [Fintype.card_fin] at hcard
    obtain ⟨h0, h1⟩ := dimBounds hc grow' a J
    exact ⟨h0, h1, by omega, by omega⟩

theorem blockBall_tests {C D : Refs k} (hc : Critical C) (hD : anyReplacement C D)
    (positive : MixedVolumeDimensionCriterion k) (I : Finset (MaxBlock C)) :
    (∀ a : MaxBlock C, form (partialReplacement C D I) (criticalBall C a) (criticalBall C a) = 0) ∧
    (∀ a b : MaxBlock C, a ≠ b →
      0 < form (partialReplacement C D I) (criticalBall C b) (criticalBall C a)) ∧
    (∀ a : MaxBlock C, 0 < form (partialReplacement C D I) (criticalBall C a) (atom (ball _))) :=
  blockBall_tests_of_spaces hc positive (partialReplacement_spaces hc hD I).1
    (partialReplacement_spaces hc hD I).2

end AFPart2.Geometry
