import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The selection step of Lemma 2.4 in the stability paper. In particular,
the sets on which a stability constant works need not be measurable. -/
open Set MeasureTheory Filter
noncomputable section
namespace AFStability.Gluing

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Select the uniform stability level before the deficit function. A point
of the level with controlled deficit then exists, including for zero mean. -/
theorem selectOnCountableCover (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (cover : ∀ x, ∃ l, x ∈ good l) :
    ∃ (l : ℕ) (K : ℝ), 0 < K ∧ ∀ (f : Ω → ℝ), (∀ x, 0 ≤ f x) → Integrable f μ →
      ∃ x ∈ good l, f x ≤ K * ∫ z, f z ∂μ := by
  classical
  have hex : ∃ l, μ (good l) ≠ 0 := by
    by_contra! h
    have hu := measure_iUnion_null h
    have hset : (⋃ l, good l) = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (cover x)
    simp [hset] at hu
  obtain ⟨l,hl⟩ := hex
  let p := μ.real (good l)
  have hp : 0 < p := ENNReal.toReal_pos hl (measure_ne_top μ _)
  let K := 2/p
  have hK : 0 < K := div_pos (by norm_num) hp
  refine ⟨l,K,hK,?_⟩
  intro f hnon hi
  let m := ∫ z, f z ∂μ
  by_cases hm : m = 0
  · have hae : ∀ᵐ z ∂μ, f z = 0 := (integral_eq_zero_iff_of_nonneg hnon hi).mp hm
    have hx : ∃ x ∈ good l, f x = 0 := by
      by_contra! h
      exact hl (measure_mono_null (fun x hx => h x hx) (ae_iff.mp hae))
    obtain ⟨x,hx,hfx⟩ := hx
    exact ⟨x,hx,by change f x ≤ K * m; simp [hfx,hm]⟩
  · have hmpos : 0 < m := lt_of_le_of_ne (integral_nonneg hnon) (Ne.symm hm)
    by_contra! h
    let bad := {x | K * m ≤ f x}
    have hsub : good l ⊆ bad := fun x hx => le_of_lt (h x hx)
    have hmono : p ≤ μ.real bad := measureReal_mono hsub
    have markov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall hnon) hi (K*m)
    change (K*m) * μ.real bad ≤ m at markov
    have hbound := (mul_le_mul_of_nonneg_left hmono (mul_nonneg hK.le hmpos.le)).trans markov
    have hval : (K*m)*p = 2*m := by dsimp [K]; field_simp
    linarith

/-- Each of the three costs is controlled at the same sample, by a constant
chosen independently of the three cost functions. -/
theorem selectThree (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (cover : ∀ x, ∃ l, x ∈ good l) :
    ∃ (l : ℕ) (K : ℝ), 0 < K ∧ ∀ (a b c : Ω → ℝ) (d : ℝ),
      (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → (∀ x, 0 ≤ c x) →
      Integrable (fun x => a x + b x + c x) μ →
      (∫ x, a x + b x + c x ∂μ) = 3*d →
      ∃ x ∈ good l, a x ≤ K*d ∧ b x ≤ K*d ∧ c x ≤ K*d := by
  obtain ⟨l,M,hM,sel⟩ := selectOnCountableCover μ good cover
  refine ⟨l,3*M,by positivity,?_⟩
  intro a b c d ha hb hc hi he
  obtain ⟨x,hx,h⟩ := sel (fun x => a x+b x+c x)
    (fun x => add_nonneg (add_nonneg (ha x) (hb x)) (hc x)) hi
  rw [he] at h
  exact ⟨x,hx,by nlinarith [hb x,hc x],by nlinarith [ha x,hc x],by nlinarith [ha x,hb x]⟩

/-- Under independent sampling, preservation in expectation in each block
gives the exact mean of the three deficits.  The last hypothesis is the
barycenter identity after the first sample is held fixed. -/
theorem threeCostsMean {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Ω) (ν : Measure Λ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : Ω → ℝ) (b : Λ → ℝ) (c : Ω × Λ → ℝ)
    (ha : Integrable a μ) (hb : Integrable b ν) (hc : Integrable c (μ.prod ν))
    (d : ℝ) (ea : (∫ x, a x ∂μ) = d) (eb : (∫ y, b y ∂ν) = d)
    (ec : ∀ x, (∫ y, c (x,y) ∂ν) = a x) :
    (∫ z, a z.1 + b z.2 + c z ∂μ.prod ν) = 3*d := by
  have ha' := ha.comp_fst ν
  have hb' := hb.comp_snd μ
  have ia : (∫ z : Ω × Λ, a z.1 ∂μ.prod ν) = d := by
    rw [integral_prod (fun z => a z.1) ha']
    simpa using ea
  have ib : (∫ z : Ω × Λ, b z.2 ∂μ.prod ν) = d := by
    rw [integral_prod (fun z => b z.2) hb']
    simp [eb]
  have ic : (∫ z, c z ∂μ.prod ν) = d := by
    rw [integral_prod c hc]
    simp only [ec]
    exact ea
  have hab : Integrable (fun z : Ω × Λ => a z.1 + b z.2) (μ.prod ν) := ha'.add hb'
  rw [integral_add hab hc, integral_add ha' hb', ia,ib,ic]
  ring

end AFStability.Gluing
