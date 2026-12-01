import AFStability.NormalizationAlgebra

/-! Common primitive corrections for one or two independently varied critical
blocks. The replacement index sets may be arbitrary and include the original
tuple at the specified index. -/
noncomputable section
open MeasureTheory
namespace AFStability
open AFPart2 AFPart2.Geometry AFPart2.Stability
variable {k : ℕ} {ι κ : Type*}

def blockIntegral (μ : Area (k+2)) (z : Virtual (k+2)) : ℝ :=
  ∫ u, eval z u ∂(μ : Measure (Dir (k+2)))

/-- The intrinsic mixed-area representation of Part I, Lemma 4.1, and
projection formula (2.6) for the fixed test body X. -/
structure BlockMoments (C : Refs k) (a : MaxBlock C) (X : Virtual (k+2))
    (T : ι → Refs k) where
  μ : ι → Area (k+2)
  intrinsic : ∀ i, IsIntrinsicArea (T i) a.val (blockSpace C a.val) (μ i)
  density : ∀ f : Virtual (k+2), ∃ z ∈ blockVirtual (blockSpace C a.val),
    ∀ i, form (T i) f X = blockIntegral (μ i) z
  projection : ∃ c : ℝ, c ≠ 0 ∧ ∀ i z, z ∈ blockVirtual (blockSpace C a.val) →
    form (T i) z X = c * blockIntegral (μ i) z

/-- Part I (2.6) with a genuine arbitrary second argument. -/
def OriginalBlockProjection (C : Refs k) (a : MaxBlock C) (μ : Area (k+2)) : Prop :=
  ∀ Y : Body (k+2), ∃ c : ℝ, ∀ z ∈ blockVirtual (blockSpace C a.val),
    form C z (atom Y) = c * blockIntegral μ z

/-- Derive the original virtual projection directly from the genuine-body
projection supplied for Part II of the equality paper. -/
theorem originalBlockProjection_of_factors {C : Refs k} (H : BlockFactorInputs C)
    (a : MaxBlock C) {μ : Area (k+2)} (hμ : IsIntrinsicArea C a.val (blockSpace C a.val) μ) :
    OriginalBlockProjection C a μ := by
  intro X
  have self : anyReplacement C C := ⟨fun _ _ => rfl,fun _ => Or.inr fun _ _ => rfl⟩
  obtain ⟨c,hc⟩ := H.projection C self ∅ a X
  simp only [partialReplacement_empty] at hc
  let d := (Module.finrank ℝ (blockSpace C a.val) : ℝ)
  have hd : d ≠ 0 := by dsimp [d]; rw [a.property.1.2]; positivity
  refine ⟨c/d,?_⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K,hK,rfl⟩ := hy
    simp only [form_atom,hc K hK,blockIntegral,eval_atom,hμ.2 K hK]
    change c * _ = c / d * (d * _)
    field_simp
  | zero => simp [blockIntegral]
  | add y v _ _ hy hv =>
    simp [blockIntegral,integral_add (integrable_eval y μ) (integrable_eval v μ),mul_add] at *
    linarith
  | smul t y _ hy =>
    simp [blockIntegral,integral_const_mul] at *
    rw [hy]; ring

theorem degenerate_of_zero_intrinsic {C : Refs k} (a : MaxBlock C) {μ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) μ) {z : Virtual (k+2)}
    (hz : z ∈ blockVirtual (blockSpace C a.val)) (h : blockIntegral μ z = 0) :
    Degenerate C a (eval z) := by
  obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference _ hz
  have intK : Integrable (supportFn K) (μ : Measure (Dir (k+2))) := by simpa using integrable_eval (atom K) μ
  have intL : Integrable (supportFn L) (μ : Measure (Dir (k+2))) := by simpa using integrable_eval (atom L) μ
  unfold blockIntegral at h
  simp only [he,Pi.sub_apply,integral_sub intK intL,hi.2 K hK,hi.2 L hL,←mul_sub] at h
  have hd : (Module.finrank ℝ (blockSpace C a.val) : ℝ) ≠ 0 := by
    rw [a.property.1.2]; positivity
  exact ⟨K,L,hK,hL,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd),he⟩

/-- Rescale the common intrinsic density and subtract it. Degeneracy and
membership in the radical are consequences of its vanishing original moment. -/
theorem BlockMoments.correct {C : Refs k} {a : MaxBlock C} {X : Virtual (k+2)}
    {T : ι → Refs k} (H : BlockMoments C a X T) (i₀ : ι) (h₀ : T i₀ = C)
    (proj : OriginalBlockProjection C a (H.μ i₀))
    (f : Virtual (k+2)) (hf : form C f X = 0) :
    ∃ χ ∈ blockVirtual (blockSpace C a.val), Degenerate C a (eval χ) ∧
      inRadical (form C) χ ∧ ∀ i, form (T i) (f-χ) X = 0 := by
  obtain ⟨v,hv,hd⟩ := H.density f
  obtain ⟨c,hc,hp⟩ := H.projection
  let χ := c⁻¹ • v
  have hχ : χ ∈ blockVirtual (blockSpace C a.val) := Submodule.smul_mem _ _ hv
  have he (i : ι) : form (T i) χ X = form (T i) f X := by
    simp [χ,hp i v hv,hd i,inv_mul_cancel_left₀ hc]
  have hz : blockIntegral (H.μ i₀) χ = 0 := by
    have eq := (hp i₀ χ hχ).symm.trans (he i₀)
    rw [h₀,hf] at eq
    exact (mul_eq_zero.mp eq).resolve_left hc
  refine ⟨χ,hχ,degenerate_of_zero_intrinsic a (h₀ ▸ H.intrinsic i₀) hχ hz,?_,?_⟩
  · apply radical_of_tests
    intro Y
    obtain ⟨t,ht⟩ := proj Y
    rw [ht χ hχ,hz,mul_zero]
  · intro i
    simp [he i]

/-- Two local arguments in a critical block give zero mixed volume. This
uses only the ordinary mixed-volume dimension criterion and the inclusion
of the block directions in their original subspace. -/
theorem local_pairing_zero {C T : Refs k} (a : MaxBlock C)
    (positive : MixedVolumeDimensionCriterion k)
    (inside : blockSpace T a.val ≤ blockSpace C a.val) (z : Virtual (k+2))
    (hz : z ∈ blockVirtual (blockSpace C a.val)) : form T z (criticalBall C a) = 0 := by
  let E := blockSpace C a.val
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K,hK,rfl⟩ := hy
    have hdir : direction K ≤ E := by
      apply Submodule.span_le.mpr
      rintro x ⟨u,hu,v,hv,rfl⟩
      exact E.sub_mem (hK hu) (hK hv)
    simp only [criticalBall,form_atom]
    apply le_antisymm _ (positive _ _ _).1
    apply le_of_not_gt
    intro hp
    obtain ⟨_,_,_,hrank⟩ := (positive _ _ _).2.mp hp a.val
    change a.val.card + 2 ≤ Module.finrank ℝ
      ↥(blockSpace T a.val ⊔ direction K ⊔ direction (subspaceBall E)) at hrank
    rw [direction_subspaceBall] at hrank
    have hh := Submodule.finrank_mono (sup_le (sup_le inside hdir) le_rfl)
    change Module.finrank ℝ ↥(blockSpace T a.val ⊔ direction K ⊔ E) ≤ Module.finrank ℝ E at hh
    change a.val.card + 2 ≤ Module.finrank ℝ ↥(blockSpace T a.val ⊔ direction K ⊔ E) at hrank
    have he : Module.finrank ℝ E = a.val.card+1 := a.property.1.2
    omega
  | zero => simp
  | add y v _ _ hy hv => simp [hy,hv]
  | smul t y _ hy => simp [hy]

/-- Lemma 1.3. The replacement factor is (2.6) with the block-ball argument. -/
theorem normalize_one_block {C : Refs k} (a : MaxBlock C) {T : ι → Refs k}
    (i₀ : ι) (h₀ : T i₀ = C) (M : BlockMoments C a (atom (ball _)) T)
    (proj : OriginalBlockProjection C a (M.μ i₀))
    (varies : ∀ i, ∃ t : ℝ, ∀ z, form (T i) z (criticalBall C a) =
      t * form C z (criticalBall C a))
    (positive : MixedVolumeDimensionCriterion k)
    (inside : ∀ i, blockSpace (T i) a.val ≤ blockSpace C a.val)
    (hBB : 0 < form C (atom (ball _)) (atom (ball _)))
    (hBa : 0 < form C (atom (ball _)) (criticalBall C a))
    (haf : PrimitiveAF (form C) (atom (ball _))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f, form C f (atom (ball _)) = 0 →
      ∃ f₀ χ : Virtual (k+2), Degenerate C a (eval χ) ∧ inRadical (form C) χ ∧
        (∀ i, form (T i) (f₀-χ) (atom (ball _)) = 0 ∧ form (T i) (f₀-χ) (criticalBall C a) = 0) ∧
        ‖virtualTrace _ (f-f₀)‖ ≤ K * Real.sqrt (-form C f f) ∧
        0 ≤ -form C (f₀-χ) (f₀-χ) ∧
        -form C (f₀-χ) (f₀-χ) = -form C f₀ f₀ ∧ -form C f₀ f₀ ≤ -form C f f := by
  have localZero (i : ι) := local_pairing_zero a positive (inside i)
  let B : Virtual (k+2) := atom (ball _)
  let A := criticalBall C a
  have hA : A ∈ blockVirtual (blockSpace C a.val) := atom_mem_blockVirtual fun _ h => h.2
  have hAA : form C A A = 0 := h₀ ▸ localZero i₀ A hA
  obtain ⟨K,hK,hs⟩ := oneProjection_bounds (form C) B A (virtualTrace _) (form_symm C) hBB hBa hAA haf
  refine ⟨K,hK,?_⟩
  intro f hf
  let f₀ := oneProjection (form C) B A f
  obtain ⟨hb,ha⟩ := oneProjection_pair (form C) B A f (form_symm C) hBa.ne' hAA hf
  obtain ⟨χ,hχ,hd,hr,hprim⟩ := M.correct i₀ h₀ proj f₀ hb
  obtain ⟨hsize,hpos,hle⟩ := hs f hf
  have heq := sub_radical_square _ (form_symm C) f₀ χ hr
  refine ⟨f₀,χ,hd,hr,?_,hsize,heq ▸ hpos,congrArg Neg.neg heq,hle⟩
  intro i
  obtain ⟨t,ht⟩ := varies i
  refine ⟨hprim i,?_⟩
  rw [map_sub,LinearMap.sub_apply,ht f₀,localZero i χ hχ,ha,mul_zero,sub_zero]

/-- Lemma 2.1. The transfer factors express (2.6) when a block containing
the tested ball is independently varied. -/
theorem normalize_two_blocks {C : Refs k} (a b : MaxBlock C) {T : ι → κ → Refs k}
    (i₀ : ι) (j₀ : κ) (h₀ : T i₀ j₀ = C)
    (Ma : BlockMoments C a (criticalBall C b) (fun i => T i j₀))
    (Mb : BlockMoments C b (criticalBall C a) (T i₀))
    (projA : OriginalBlockProjection C a (Ma.μ i₀))
    (projB : OriginalBlockProjection C b (Mb.μ j₀))
    (factorA : ∀ i j, ∃ t : ℝ, ∀ z, form (T i j) z (criticalBall C a) =
      t * form (T i₀ j) z (criticalBall C a))
    (factorB : ∀ i j, ∃ t : ℝ, ∀ z, form (T i j) z (criticalBall C b) =
      t * form (T i j₀) z (criticalBall C b))
    (positive : MixedVolumeDimensionCriterion k)
    (insideA : ∀ i j, blockSpace (T i j) a.val ≤ blockSpace C a.val)
    (insideB : ∀ i j, blockSpace (T i j) b.val ≤ blockSpace C b.val)
    (hBB : 0 < form C (atom (ball _)) (atom (ball _)))
    (hab : 0 < form C (criticalBall C a) (criticalBall C b))
    (haB : 0 ≤ form C (criticalBall C a) (atom (ball _)))
    (hbB : 0 ≤ form C (criticalBall C b) (atom (ball _)))
    (haf : PrimitiveAF (form C) (atom (ball _))) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ f, form C f (atom (ball _)) = 0 →
      ∃ f₀ χa χb : Virtual (k+2),
        Degenerate C a (eval χa) ∧ Degenerate C b (eval χb) ∧
        inRadical (form C) χa ∧ inRadical (form C) χb ∧
        (∀ i j, form (T i j) (f₀-χa-χb) (criticalBall C a) = 0 ∧
          form (T i j) (f₀-χa-χb) (criticalBall C b) = 0) ∧
        ‖virtualTrace _ (f-f₀)‖ ≤ K * Real.sqrt (-form C f f) ∧
        0 ≤ -form C (f₀-χa-χb) (f₀-χa-χb) ∧
        -form C (f₀-χa-χb) (f₀-χa-χb) = -form C f₀ f₀ ∧
        -form C f₀ f₀ ≤ L*(-form C f f) := by
  let A := criticalBall C a
  let D := criticalBall C b
  have zeroA (i : ι) (j : κ) := local_pairing_zero a positive (insideA i j)
  have zeroB (i : ι) (j : κ) := local_pairing_zero b positive (insideB i j)
  have hA : A ∈ blockVirtual (blockSpace C a.val) := atom_mem_blockVirtual fun _ h => h.2
  have hD : D ∈ blockVirtual (blockSpace C b.val) := atom_mem_blockVirtual fun _ h => h.2
  have hAA : form C A A = 0 := h₀ ▸ zeroA i₀ j₀ A hA
  have hDD : form C D D = 0 := h₀ ▸ zeroB i₀ j₀ D hD
  obtain ⟨K,L,hK,hL,hs⟩ := twoProjection_bounds (form C) (atom (ball _)) A D (virtualTrace _)
    (form_symm C) hBB hab haB hbB hAA hDD haf
  refine ⟨K,L,hK,hL,?_⟩
  intro f hf
  let f₀ := twoProjection (form C) A D f
  obtain ⟨ha,hd⟩ := twoProjection_pair (form C) A D f (form_symm C) hab.ne' hAA hDD
  obtain ⟨χa,hma,hda,hra,hpa⟩ := Ma.correct i₀ h₀ projA f₀ hd
  obtain ⟨χb,hmb,hdb,hrb,hpb⟩ := Mb.correct j₀ h₀ projB f₀ ha
  obtain ⟨hsize,hpos,hle⟩ := hs f hf
  have heq := (sub_radical_square _ (form_symm C) (f₀-χa) χb hrb).trans
    (sub_radical_square _ (form_symm C) f₀ χa hra)
  refine ⟨f₀,χa,χb,hda,hdb,hra,hrb,?_,hsize,heq ▸ hpos,congrArg Neg.neg heq,hle⟩
  intro i j
  obtain ⟨ta,hta⟩ := factorA i j
  obtain ⟨tb,htb⟩ := factorB i j
  have hx := (hta (f₀-χb)).trans (by rw [hpb j, mul_zero])
  have hy := (htb (f₀-χa)).trans (by rw [hpa i, mul_zero])
  constructor
  · rw [show f₀-χa-χb = (f₀-χb)-χa by abel]
    rw [map_sub,LinearMap.sub_apply,hx,zeroA i j χa hma,sub_zero]
  · rw [map_sub,LinearMap.sub_apply,hy,zeroB i j χb hmb,sub_zero]

end AFStability
