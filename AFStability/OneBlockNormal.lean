import AFStability.OneBlockFinish
import AFStability.GluingSingleMoments

/-! The common-primitive subspace and its normalization for a single
exceptional block, instantiated for the full family of replacements. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Gluing Set MeasureTheory
variable {k : ℕ}

def oneRef (C : Refs k) (a : MaxBlock C) (i : Option (LocalBody C a)) : Refs k :=
  i.elim C (fun A => overwriteBlock C a A.val)

def commonPrimitives (C : Refs k) (a : MaxBlock C) : Submodule ℝ (Virtual (k+2)) where
  carrier := {g | ∀ i, form (oneRef C a i) g (atom (ball _)) = 0 ∧ form (oneRef C a i) g (criticalBall C a) = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j; simp [(hx j).1,(hx j).2,(hy j).1,(hy j).2]
  smul_mem' := by intro t z hz i; simp [(hz i).1,(hz i).2]

theorem actual_normal_family {C : Refs k} (hc : Critical C) (a : MaxBlock C) :
    Nonempty (NormalFamily C a (commonPrimitives C a) (Option (LocalBody C a))) := by
  let T := oneRef C a
  let E := blockSpace C a.val
  have Bpos : 0 < mv C (subspaceBall E) (ball _) := by
    simpa [E,criticalBall] using (blockBall_tests_of_spaces (T := C) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  obtain ⟨H⟩ : Nonempty (BlockMoments C a (atom (ball _)) T) := one_block_moments C hc a (ball _) Bpos
  have space (i) (b : MaxBlock C) : blockSpace (T i) b.val = blockSpace C b.val := by
    cases i with
    | none => rfl
    | some A => exact (overwrite_geometry hc (D := C) (fun _ => le_rfl) (fun _ => rfl) a A.property.2).2 b
  have orig : OriginalBlockProjection C a (H.μ none) := by
    intro X
    exact ⟨_,fun z hz => ambient_local_pairing _ _ _ a.property.1.2
      (fun i hi => le_iSup₂_of_le i hi le_rfl) (H.intrinsic none) X z hz⟩
  refine ⟨⟨T,none,rfl,H,orig,fun i => ?_,fun i => (space i a).le,fun _ h => h⟩⟩
  apply proportional_block_ball _ C _ _ a.property.1.2 _ (fun j hj => le_iSup₂_of_le j hj le_rfl) _ (ball _) Bpos
  · intro j hj
    rw [← space i a]
    exact le_iSup₂_of_le j hj le_rfl
  · intro j hj
    cases i <;> simp [T,oneRef,overwriteBlock,hj]

theorem unchanged_radical {C : Refs k} (a : MaxBlock C) (T : Refs k)
    (fixed : ∀ b : MaxBlock C, b ≠ a → ∀ i ∈ b.val, T i = C i)
    {w : Virtual (k+2)} (hw : w ∈ unchangedVirtuals C a) : inRadical (form T) w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨s,rfl⟩ | ⟨b,hb,K,L,hK,hL,hKL,he⟩
    · apply radical_of_tests
      intro X
      have h := area_centered_point T X (PartI.area T X) (PartI.area_spec _ _) s
      rw [←supportFn_pointBody,PartI.area_spec _ _] at h
      simpa using (mul_eq_zero.mp h).resolve_left (by positivity)
    · apply radical_of_tests
      intro X
      have hz := PartI.zero_eval T (w-(atom K-atom L)) (by simp [he]) (atom X)
      let E := blockSpace C b.val
      have loc (i) (hi : i ∈ b.val) : direction (T i) ≤ E := by
        rw [fixed b hb i hi]; exact le_iSup₂_of_le i hi le_rfl
      have hi : intrinsicFor T b.val E K = intrinsicFor T b.val E L := by
        rw [intrinsicFor_congr (fixed b hb) E K,intrinsicFor_congr (fixed b hb) E L]
        exact hKL
      have e : mv T K X = mv T L X := by
        rw [PartI.saturated_projection _ _ _ b.property.1.2 loc K X hK,
          PartI.saturated_projection _ _ _ b.property.1.2 loc L X hL,hi]
      simpa [e] using hz
  | zero => intro y; simp
  | add x y _ _ hx hy => intro z; simp [hx z,hy z]
  | smul t x _ h => intro z; simp [h z]

end AFStability.OneBlock
