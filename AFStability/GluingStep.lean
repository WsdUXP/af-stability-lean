import AFStability.GluingFamily

/-! The two-block induction step for the actual stability theorem. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory
namespace AFStability.Gluing
variable {k : ℕ}

/-- The two common block densities and scalar projection factors used for
Lemma 2.1, with all unrestricted full-dimensional replacements indexed. -/
structure NormalizationGeometry (C : Refs k) (a b : MaxBlock C) where
  left : BlockMoments C a (criticalBall C b) (fun i => pairRefs C a b i none)
  right : BlockMoments C b (criticalBall C a) (pairRefs C a b none)
  projectionA : OriginalBlockProjection C a (left.μ none)
  projectionB : OriginalBlockProjection C b (right.μ none)
  ratioA : ∀ i j, ∃ t : ℝ, ∀ z, form (pairRefs C a b i j) z (criticalBall C a) =
    t * form (pairRefs C a b none j) z (criticalBall C a)
  ratioB : ∀ i j, ∃ t : ℝ, ∀ z, form (pairRefs C a b i j) z (criticalBall C b) =
    t * form (pairRefs C a b i none) z (criticalBall C b)

/-- Geometric inputs before choosing any virtual body f or g. The probability
law and the measurable spaces are packaged so this type may be quantified
over just a single collection and its two chosen maximal blocks. -/
structure TwoBlockInputs (C : Refs k) (a b : MaxBlock C) where
  intrinsic : Unchanged a b → Area (k+2)
  intrinsic_spec : ∀ i, IsIntrinsicArea C i.val.val (blockSpace C i.val.val) (intrinsic i)
  unchanged_projection : ∀ i, OriginalBlockProjection C i.val (intrinsic i)
  normalization : NormalizationGeometry C a b
  Ω : Type
  Λ : Type
  spaceΩ : MeasurableSpace Ω
  spaceΛ : MeasurableSpace Λ
  samples : @PairLaw k C a b intrinsic Ω Λ spaceΩ spaceΛ

/-- Lemmas 2.1–2.4 and the concluding §2 induction, specialized to the
concrete two exceptional blocks and to polarized Lebesgue volume. -/
theorem twoBlockStep {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (hab : a ≠ b) (ha : a.val ∈ exceptional C) (hb : b.val ∈ exceptional C)
    (H : TwoBlockInputs C a b)
    (ih : ∀ D : Refs k, Critical D → (exceptional D).card < (exceptional C).card → Stable D) : Stable C := by
  letI : MeasurableSpace H.Ω := H.spaceΩ
  letI : MeasurableSpace H.Λ := H.spaceΛ
  obtain ⟨M,hM,estimate⟩ := H.samples.estimate hc hab ha hb ih
  let N := H.normalization
  have hBB := PartI.ball_positive C hc
  have block := blockBall_tests_of_spaces (T := C) hc (PartI.dimension_criterion k) (fun _ => le_rfl) (fun _ => rfl)
  obtain ⟨K,L,hK,hL,normalize⟩ := normalize_two_blocks a b (T := pairRefs C a b) none none rfl
    N.left N.right N.projectionA N.projectionB N.ratioA N.ratioB (PartI.dimension_criterion k)
    (fun i j => ((pairRefs_spaces hc a b i j).2 a).le)
    (fun i j => ((pairRefs_spaces hc a b i j).2 b).le)
    (by simpa using hBB) (block.2.1 b a hab.symm) (block.2.2 a).le (block.2.2 b).le
    (PartI.primitive C hBB)
  apply finishNormalized C a b hab H.intrinsic H.intrinsic_spec H.unchanged_projection
    (testSum C a b) (testSum_positive hc a b hab none none) hK hL hM
  intro f hf
  obtain ⟨f₀,u,v,hu,hv,_,_,hp,hn,hg,he,hl⟩ := normalize f hf
  obtain ⟨w,hw,hh⟩ := estimate _ hp
  exact ⟨f₀,u,v,w,hu,hv,hw,hn,hg,he.le.trans hl,hh⟩

end AFStability.Gluing
