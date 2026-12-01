import AFStability.GraphChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The edge energy identity holds for Lipschitz angular restrictions of
virtual bodies.  The proof works with almost-everywhere derivatives, so no
smooth approximation of either support function is required for this step. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace AFStability.Graph

theorem lipschitz_angle {c : ℝ} (hc : 0 < c) :
    LipschitzWith (⟨c⁻¹, inv_nonneg.mpr hc.le⟩ : NNReal) (angle c) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_angle hc t).differentiableAt)
  intro t
  apply NNReal.coe_le_coe.mp
  change ‖deriv (angle c) t‖ ≤ c⁻¹
  rw [(hasDerivAt_angle hc t).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity),← one_div]
  apply (div_le_div_iff₀ (by positivity) hc).mpr
  nlinarith [sq_nonneg t]

private theorem angle_ae_differentiable {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) : ∀ᵐ t : ℝ, DifferentiableAt ℝ z (angle c t) := by
  have hd := (hl.comp (lipschitz_angle hc)).ae_differentiableAt (μ := volume)
  filter_upwards [hd] with t ht
  let s := angle c t
  have hinv : c * Real.tan s = t := by dsimp [s,angle]; rw [Real.tan_arctan]; field_simp [hc.ne']
  have he : (fun y => (z ∘ angle c) (c * Real.tan y)) =ᶠ[𝓝 s] z := by
    filter_upwards [Ioo_mem_nhds (Real.neg_pi_div_two_lt_arctan (t/c)) (Real.arctan_lt_pi_div_two (t/c))] with y hy
    change z (Real.arctan ((c * Real.tan y)/c)) = z y
    rw [mul_div_cancel_left₀ _ hc.ne',Real.arctan_tan (by linarith [hy.1]) hy.2]
  apply he.differentiableAt_iff.mp
  change DifferentiableAt ℝ ((z ∘ angle c) ∘ (fun y => c * Real.tan y)) s
  apply DifferentiableAt.comp s
  · rwa [hinv]
  · exact (Real.hasDerivAt_tan (Real.cos_arctan_pos (t/c)).ne').differentiableAt.const_mul c

theorem deriv_square_integrable {z : ℝ → ℝ} {K : NNReal} (hl : LipschitzWith K z) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv z t ^ 2) volume a b := by
  apply (intervalIntegrable_const (c := (K : ℝ)^2)).mono_fun' ((measurable_deriv z).pow_const 2).aestronglyMeasurable
  filter_upwards with t
  have h := norm_deriv_le_of_lipschitz (x₀ := t) hl
  rw [Real.norm_eq_abs] at h
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (deriv z t))]
  calc
    deriv z t ^ 2 = |deriv z t|^2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h _

private theorem integrable_chart_energy {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv (chart c z) t ^ 2) volume a b ∧
    c * (∫ s in angle c a..angle c b, deriv z s ^ 2 - z s ^ 2) =
      (∫ t in a..b, deriv (chart c z) t ^ 2) - (flux c (chart c z) b - flux c (chart c z) a) := by
  let g (s : ℝ) := deriv z s^2-z s^2
  let I (t : ℝ) := (g ∘ angle c) t * (c/(c^2+t^2))
  let F := flux c (chart c z)
  have ha := (lipschitz_angle hc).continuous.continuousOn (s := uIcc a b)
  have hn (t : ℝ) : 0 ≤ c/(c^2+t^2) := by positivity
  have hi : IntervalIntegrable I volume a b := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg ha
      (fun t _ => hasDerivAt_angle hc t) (fun t _ => hn t)).mpr
    exact (deriv_square_integrable hl _ _).sub ((hl.continuous.pow 2).intervalIntegrable _ _)
  have hac : AbsolutelyContinuousOnInterval (z ∘ angle c) a b :=
    (hl.comp (lipschitz_angle hc)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hfc : AbsolutelyContinuousOnInterval F a b := by
    dsimp [F]
    rw [flux_chart_eq hc]
    simpa only [Pi.mul_apply,pow_two,id_eq,Function.comp_apply] using
      ((LipschitzWith.id (α := ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.mul (hac.mul hac))
  have hmain : (fun t => deriv (chart c z) t ^ 2) =ᵐ[volume] (fun t => c*I t + deriv F t) := by
    filter_upwards [angle_ae_differentiable hc hl] with t ht
    have hp := (hasDerivAt_chart_at hc z (deriv z) t ht.hasDerivAt).deriv
    have hf := (hasDerivAt_flux_at hc z (deriv z) t ht.hasDerivAt).deriv
    rw [hp,show deriv F t = _ from hf]
    dsimp [I,g]
    linarith only [density hc z (deriv z) t]
  have changeVar : (∫ t in a..b, I t) = ∫ s in angle c a..angle c b, g s :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg ha (fun t _ => hasDerivAt_angle hc t) (fun t _ => hn t)
  refine ⟨((hi.const_mul c).add hfc.intervalIntegrable_deriv).congr_ae (ae_restrict_of_ae hmain.symm),?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict (a := a) (b := b) (ae_restrict_of_ae hmain),intervalIntegral.integral_add (hi.const_mul _) hfc.intervalIntegrable_deriv,
    intervalIntegral.integral_const_mul,changeVar,hfc.integral_deriv_eq_sub]
  dsimp [F,g]
  ring

theorem chart_deriv_square_integrable {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv (chart c z) t ^ 2) volume a b :=
  (integrable_chart_energy hc hl a b).1

/-- The angular energy of a general Lipschitz trace equals the Dirichlet
energy of the homogeneous pullback, including the exact flux difference. -/
theorem chart_energy_lipschitz {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) (a b : ℝ) :
    c * (∫ s in angle c a..angle c b, deriv z s ^ 2 - z s ^ 2) =
      (∫ t in a..b, deriv (chart c z) t ^ 2) - (flux c (chart c z) b - flux c (chart c z) a) :=
  (integrable_chart_energy hc hl a b).2

end AFStability.Graph
