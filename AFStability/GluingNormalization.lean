import AFStability.GluingSingleMoments

noncomputable section
namespace AFStability.Gluing
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k : ℕ}

private theorem slot_in_block {C : Refs k} (hc : Critical C) (a b s : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (l : Fin k) (hl : l ∈ s.val) :
    direction (pairRefs C a b i j l) ≤ blockSpace C s.val := by
  rw [← (pairRefs_spaces hc a b i j).2 s]
  exact le_iSup₂_of_le l hl le_rfl

private theorem cross_pos {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    0 < mv (pairRefs C a b i j) (ballOf C a) (ballOf C b) := by
  have h := pairRefs_spaces hc a b i j
  simpa [criticalBall,ballOf] using
    (blockBall_tests_of_spaces hc (PartI.dimension_criterion _) h.1 h.2).2.1 b a hab.symm

private theorem ratio_left {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    ∃ t : ℝ, ∀ z, form (pairRefs C a b i j) z (criticalBall C a) =
      t * form (pairRefs C a b none j) z (criticalBall C a) := by
  apply proportional_block_ball _ _ _ _ a.property.1.2 (slot_in_block hc a b a i j)
    (slot_in_block hc a b a none j) _ (ballOf C b) (cross_pos hc a b hab none j)
  intro l hl
  cases i <;> cases j <;> simp [pairRefs,overwriteBlock,hl]

private theorem ratio_right {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    ∃ t : ℝ, ∀ z, form (pairRefs C a b i j) z (criticalBall C b) =
      t * form (pairRefs C a b i none) z (criticalBall C b) := by
  have hp := cross_pos hc a b hab i none
  rw [mv_symm] at hp
  apply proportional_block_ball _ _ _ _ b.property.1.2 (slot_in_block hc a b b i j)
    (slot_in_block hc a b b i none) _ (ballOf C a) hp
  intro l hl
  cases i <;> cases j <;> simp [pairRefs,overwriteBlock,hl]

private theorem direct_orig (C : Refs k) (s : MaxBlock C) {ν : Area (k+2)}
    (h : IsIntrinsicArea C s.val (blockSpace C s.val) ν) : OriginalBlockProjection C s ν := by
  intro X
  exact ⟨_,fun z hz => ambient_local_pairing _ _ _ s.property.1.2
    (fun i hi => le_iSup₂_of_le i hi le_rfl) h X z hz⟩

private def buildGeometry {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (L : BlockMoments C a (criticalBall C b) (fun i => pairRefs C a b i none))
    (R : BlockMoments C b (criticalBall C a) (pairRefs C a b none)) :
    NormalizationGeometry C a b :=
  ⟨L,R,direct_orig C a (L.intrinsic none),direct_orig C b (R.intrinsic none),
    ratio_left hc a b hab, ratio_right hc a b hab⟩

private theorem orig_cross {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b) :
    0 < mv C (ballOf C a) (ballOf C b) := by
  simpa only [criticalBall,ballOf,form_atom] using (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion k) (fun _ => le_rfl)
    (fun _ => rfl)).2.1 b a hab.symm

private theorem transport_moments {C : Refs k} {a : MaxBlock C} {X Y : Virtual (k+2)}
    {R S : Option (LocalBody C a) → Refs k} (hX : X = Y) (hR : R = S)
    (h : Nonempty (BlockMoments C a X R)) : Nonempty (BlockMoments C a Y S) := by
  cases hX
  cases hR
  exact h

private theorem left_eq (C : Refs k) (a b : MaxBlock C) :
    singleRef C a = (fun i => pairRefs C a b i none) := by
  funext i t
  cases i <;> simp only [singleRef,pairRefs,Option.elim_some,Option.elim_none]

private theorem right_eq (C : Refs k) (a b : MaxBlock C) :
    singleRef C b = pairRefs C a b none := by
  funext i t
  cases i <;> simp only [singleRef,pairRefs,Option.elim_some,Option.elim_none]

private theorem ball_eq (C : Refs k) (a : MaxBlock C) :
    atom (ballOf C a) = criticalBall C a := rfl

private theorem left_moments {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b) :
    Nonempty (BlockMoments C a (criticalBall C b) (fun i => pairRefs C a b i none)) :=
  transport_moments (ball_eq C b) (left_eq C a b)
    (one_block_moments C hc a (ballOf C b) (orig_cross hc a b hab))

private theorem right_moments {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b) :
    Nonempty (BlockMoments C b (criticalBall C a) (pairRefs C a b none)) :=
  transport_moments (ball_eq C a) (right_eq C a b)
    (one_block_moments C hc b (ballOf C a) (orig_cross hc b a hab.symm))

noncomputable def normalization_geometry {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (hab : a ≠ b) : NormalizationGeometry C a b :=
  buildGeometry hc a b hab (left_moments hc a b hab).some (right_moments hc a b hab).some

end AFStability.Gluing
