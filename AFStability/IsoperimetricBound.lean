import AFStability.PartI
import AFPart2.ReferenceSlots

/-! A surface-area bound for the polarized volume. Ordinary AF and exchange
of reference slots suffice for the estimate required in Proposition 1.1. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

private theorem critical_full_refs (T : Refs k) (full : ∀ i, direction (T i) = ⊤) : Critical T := by
  intro s hs
  obtain ⟨i,hi⟩ := hs
  have ht : blockSpace T s = ⊤ := top_unique ((full i) ▸ (le_iSup₂_of_le i hi le_rfl : direction (T i) ≤ blockSpace T s))
  rw [ht,finrank_top]
  have h := s.card_le_univ
  simp only [Fintype.card_fin] at h
  simp [Space]
  omega

/-- At fixed first mixed volume this controls the volume uniformly without
using continuity of Minkowski reconstruction. -/
theorem repeated_volume_bound (A B : Body (k+2)) (hA : direction A = ⊤) (hB : direction B = ⊤) :
    let a := fun _ : Fin k => A
    let b := fun _ : Fin k => B
    mv a A A ≤ max (mv a B A) ((mv a B A)^2 / mv b B B) := by
  classical
  dsimp only
  let T (s : Finset (Fin k)) : Refs k := fun i => if i ∈ s then B else A
  have full (s) : Critical (T s) := critical_full_refs _ (fun i => by
    by_cases h : i ∈ s <;> simp [T,h,hA,hB])
  have descend (s) (h : mv (T s) A B ≤ mv (T s) A A) : mv (T s) B B ≤ mv (T s) A B := by
    have pos := PartI.full_positive (T s) (full s) A hA
    have hp := PartI.nonnegative (T s) A B
    apply le_of_mul_le_mul_left _ pos
    calc
      _ ≤ (mv (T s) A B)^2 := PartI.body_AF _ A B
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h hp
  by_cases small : mv (fun _ : Fin k => A) A A ≤ mv (fun _ : Fin k => A) B A
  · exact small.trans (le_max_left _ _)
  have init : mv (T ∅) A B ≤ mv (T ∅) A A := by simpa [T,mv_symm _ A B] using (le_of_not_ge small)
  have steps (s : Finset (Fin k)) : mv (T s) A B ≤ mv (T s) A A ∧
      mv (T s) B B ≤ mv (T ∅) B B := by
    induction s using Finset.induction_on with
    | empty => exact ⟨init,le_rfl⟩
    | @insert i s hi ih =>
      have he : Function.update (T s) i B = T (insert i s) := by
        funext j
        by_cases h : j=i <;> simp [T,h,Function.update]
      have h₁ (Y) : mv (T s) B Y = mv (T (insert i s)) A Y := by
        simpa [he,show T s i = A by simp [T,hi]] using mv_exchange_ref (T s) B Y i
      have d' : mv (T (insert i s)) A B ≤ mv (T (insert i s)) A A := by
        rw [← h₁ B,← h₁ A,mv_symm (T s) B A]
        exact descend s ih.1
      exact ⟨d',(descend _ d').trans ((h₁ B).ge.trans ih.2)⟩
  have bound : mv (fun _ : Fin k => B) B B ≤ mv (fun _ : Fin k => A) B B := by
    simpa [T] using (steps Finset.univ).2
  have pos := PartI.full_positive (fun _ : Fin k => B) (critical_full_refs _ (fun _ => hB)) B hB
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ pos).mpr
  rw [mv_symm _ B A]
  exact (mul_le_mul_of_nonneg_left bound (PartI.nonnegative _ A A)).trans (PartI.body_AF _ A B)

end AFStability.OneBlock
