import AFPart2.BlockPositivity
import AFPart2.BlockVirtual
import Mathlib.Tactic.FieldSimp

/-! Reduction of the local correction facts to the ordinary block projection
formula and the integral representation from Part I. -/

noncomputable section
open Set MeasureTheory
namespace AFPart2.Geometry
variable {k : ℕ}

private theorem test_eq_of_eval {T : Refs k} {f g : Virtual (k+2)} (h : eval f = eval g)
    (X : Body (k+2)) (areas : ∃ μ, IsArea T X μ) :
    form T f (atom X) = form T g (atom X) := by
  obtain ⟨μ,hμ⟩ := areas
  have h1 := virtual_area_representation T X μ hμ f
  have h2 := virtual_area_representation T X μ hμ g
  rw [h] at h1
  exact mul_left_cancel₀ (by positivity : ((k+2 : ℕ) : ℝ) ≠ 0) (h1.symm.trans h2)

private theorem test_difference {T : Refs k} {f : Virtual (k+2)} {K L : Body (k+2)}
    (he : eval f = supportFn K - supportFn L) (X : Body (k+2)) (areas : ∃ μ, IsArea T X μ) :
    form T f (atom X) = mv T K X - mv T L X := by
  have h := test_eq_of_eval (f := f) (g := atom K - atom L) (by simpa using he) X areas
  simpa using h

private theorem intrinsic_congr_local {T U : Refs k} {a : Finset (Fin k)}
    (E : Submodule ℝ (Space (k+2))) (h : ∀ i ∈ a, T i = U i) (K : Body (k+2)) :
    intrinsicFor T a E K = intrinsicFor U a E K :=
  intrinsicFor_congr h E K

private theorem partial_off {C D : Refs k} (hc : Critical C) (I : Finset (MaxBlock C))
    {a : MaxBlock C} (ha : a ∉ I) : ∀ i ∈ a.val, partialReplacement C D I i = C i := by
  classical
  intro i hi
  have hnone : ¬ ∃ b ∈ I, i ∈ b.val := by
    rintro ⟨b,hb,hbi⟩
    exact ha ((maxBlock_eq_of_common_index hc b a hbi hi) ▸ hb)
  simp [partialReplacement, hnone]

/-- Scalar versions of the classical mixed-area existence, block projection,
and the block measure representation of V(f,B,·). Only the last item fixes
the integrand simultaneously for every admissible replacement in one block. -/
structure BlockFactorInputs (C : Refs k) : Prop where
  areas : ∀ (T : Refs k) (X : Body (k+2)), ∃ μ, IsArea T X μ
  projection : ∀ D, anyReplacement C D → ∀ I (a : MaxBlock C) (X : Body (k+2)),
    ∃ r : ℝ, ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
      mv (partialReplacement C D I) K X =
        r * intrinsicFor (partialReplacement C D I) a.val (blockSpace C a.val) K
  singleBallProjection : ∀ a : MaxBlock C, ∃ c : ℝ, c ≠ 0 ∧
    ∀ D, anyReplacement C D → ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
      mv (partialReplacement C D {a}) K (ball _) =
        c * intrinsicFor (partialReplacement C D {a}) a.val (blockSpace C a.val) K
  singleBallIntegral : ∀ (f : Virtual (k+2)) (a : MaxBlock C),
    ∃ g ∈ blockVirtual (blockSpace C a.val), ∀ D, anyReplacement C D →
      ∃ ξ : Area (k+2), IsIntrinsicArea (partialReplacement C D {a}) a.val (blockSpace C a.val) ξ ∧
        form (partialReplacement C D {a}) f (atom (ball _)) = ∫ u, eval g u ∂(ξ : Measure (Dir (k+2)))

theorem localCorrection_of_factors {C : Refs k} (hc : Critical C)
    (positive : MixedVolumeDimensionCriterion k) (H : BlockFactorInputs C) : LocalCorrectionFacts C := by
  classical
  have hC : anyReplacement C C := ⟨fun _ _ => rfl, fun _ => Or.inr (fun _ _ => rfl)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f _ a
    obtain ⟨c,hc0,hp⟩ := H.singleBallProjection a
    obtain ⟨g,hg,hi⟩ := H.singleBallIntegral f a
    obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference _ hg
    let d := (Module.finrank ℝ (blockSpace C a.val) : ℝ)
    have hd : d ≠ 0 := by dsimp [d]; rw [a.property.1.2]; positivity
    refine ⟨g,hg,c/d,div_ne_zero hc0 hd,?_⟩
    intro D hD
    obtain ⟨ξ,hξ,ht⟩ := hi D hD
    have hV := test_difference (T := partialReplacement C D {a}) he (ball _) (H.areas _ _)
    rw [hp D hD K hK, hp D hD L hL, ← mul_sub] at hV
    rw [he] at ht
    have hKi : Integrable (supportFn K) (ξ : Measure (Dir (k+2))) := by
      simpa using integrable_eval (atom K) ξ
    have hLi : Integrable (supportFn L) (ξ : Measure (Dir (k+2))) := by
      simpa using integrable_eval (atom L) ξ
    change _ = (∫ u, supportFn K u - supportFn L u ∂(ξ : Measure (Dir (k+2)))) at ht
    rw [integral_sub hKi hLi, hξ.2 K hK, hξ.2 L hL, ← mul_sub] at ht
    rw [hV,ht]
    change c * _ = c/d * (d * _)
    field_simp
  · intro a z hz hzero
    obtain ⟨μ,hμ⟩ := H.areas C (ball _)
    apply intrinsicZero_of_projection μ hμ a _ hz hzero
    obtain ⟨c,hc0,hp⟩ := H.singleBallProjection a
    exact ⟨c,hc0,fun K hK => by simpa [intrinsic] using hp C hC K hK⟩
  · intro D hD a z hz
    let T := partialReplacement C D {a}
    let E := blockSpace C a.val
    let b := subspaceBall E
    let m (K : Body (k+2)) := intrinsicFor T a.val E K
    have hb : b.carrier ⊆ E := fun _ hx => hx.2
    have hball := (blockBall_tests hc hD positive {a}).2.2 a
    obtain ⟨r,hr⟩ := H.projection D hD {a} a (ball _)
    have hmb : m b ≠ 0 := by
      intro h
      simp only [criticalBall, form_atom] at hball
      change 0 < mv T b (ball _) at hball
      change intrinsicFor T a.val E b = 0 at h
      have he := hr b hb
      change mv T b (ball _) = r * intrinsicFor T a.val E b at he
      rw [he,h,mul_zero] at hball
      exact hball.false
    obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference _ hz
    let t := (m K - m L) / m b
    refine ⟨t, ?_⟩
    apply LinearMap.ext
    intro y
    suffices hh : AFPart2.inRadical (form T) (z - t • atom b) by
      exact sub_eq_zero.mp (by simpa only [map_sub,map_smul,LinearMap.sub_apply] using hh y)
    apply radical_of_tests
    intro X
    obtain ⟨c,hp⟩ := H.projection D hD {a} a X
    have hv := test_difference (T := T) he X (H.areas _ _)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, form_atom, hv]
    change mv T K X - mv T L X - t * mv T b X = 0
    rw [hp K hK, hp L hL, hp b hb]
    change c * m K - c * m L - ((m K - m L) / m b) * (c * m b) = 0
    field_simp
    ring
  · rintro D hD I a z ha ⟨K,L,hK,hL,hi,he⟩
    apply radical_of_tests
    intro X
    obtain ⟨t,ht⟩ := H.projection D hD I a X
    rw [test_difference he X (H.areas _ _), ht K hK, ht L hL,
      intrinsic_congr_local _ (partial_off hc I ha) K,
      intrinsic_congr_local _ (partial_off hc I ha) L]
    change t * intrinsic C a K - t * intrinsic C a L = 0
    rw [hi, sub_self]
  · exact fun D hD I a _ => (blockBall_tests hc hD positive I).1 a
  · exact fun D hD I a b _ _ hab => (blockBall_tests hc hD positive I).2.1 a b hab
  · exact fun D hD a => (blockBall_tests hc hD positive {a}).2.2 a

end AFPart2.Geometry
