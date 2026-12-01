import AFStability.GraphLipschitz
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Passage from compact chart edges to rays.  The integral of the affine
Dirichlet energy over the whole half-line is a genuine Lebesgue integral. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace AFStability.Graph

private theorem ray_integral {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) (a : ℝ) {M : ℝ} (hb : ∀ᶠ t in atTop, |chart c z t| ≤ M) :
    IntegrableOn (fun t => deriv (chart c z) t ^ 2) (Ioi a) ∧
    c * (∫ s in angle c a..Real.pi/2, deriv z s ^ 2 - z s ^ 2) =
      (∫ t in Ioi a, deriv (chart c z) t ^ 2) + flux c (chart c z) a := by
  let g s := deriv z s ^ 2 - z s ^ 2
  let D t := deriv (chart c z) t ^ 2
  let I := c*(∫ s in angle c a..Real.pi/2, g s) - flux c (chart c z) a
  have hang : Tendsto (angle c) atTop (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hc)
  have ig (v w : ℝ) : IntervalIntegrable g volume v w :=
    (deriv_square_integrable hl v w).sub ((hl.continuous.pow 2).intervalIntegrable v w)
  have hlim0 := ((intervalIntegral.continuous_primitive ig (angle c a)).tendsto (Real.pi/2)).comp hang
  have hflux := flux_tendsto_zero c hb
  have hlim : Tendsto (fun t => ∫ x in a..t, D x) atTop (𝓝 I) := by
    have H := ((tendsto_const_nhds (x := c)).mul hlim0).add (hflux.sub (tendsto_const_nhds (x := flux c (chart c z) a)))
    simp only [zero_sub,← sub_eq_add_neg] at H
    apply H.congr' (Eventually.of_forall fun t => ?_)
    have he := chart_energy_lipschitz hc hl a t
    dsimp [D,g,Function.comp_apply]
    linarith only [he]
  have H := integrableOn_Ioi_of_intervalIntegral_norm_tendsto I a
    (fun t => (chart_deriv_square_integrable hc hl a t).1) tendsto_id (by
      simpa only [Real.norm_eq_abs,abs_sq,id_eq,D] using hlim)
  refine ⟨H,?_⟩
  have he := tendsto_nhds_unique hlim (intervalIntegral_tendsto_integral_Ioi a H tendsto_id)
  dsimp [I,g,D] at he
  linarith only [he]

/-- The angular energy of a ray ending at the equator.  Its finite endpoint
contributes the stated flux.  The flux at infinity vanishes. -/
theorem chart_ray_energy {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) (a : ℝ) {M : ℝ} (hb : ∀ᶠ t in atTop, |chart c z t| ≤ M) :
    c * (∫ s in angle c a..Real.pi/2, deriv z s ^ 2 - z s ^ 2) =
      (∫ t in Set.Ioi a, deriv (chart c z) t ^ 2) + flux c (chart c z) a :=
  (ray_integral hc hl a hb).2

theorem chart_ray_integrable {c : ℝ} (hc : 0 < c) {z : ℝ → ℝ} {K : NNReal}
    (hl : LipschitzWith K z) (a : ℝ) {M : ℝ} (hb : ∀ᶠ t in atTop, |chart c z t| ≤ M) :
    IntegrableOn (fun t => deriv (chart c z) t ^ 2) (Ioi a) :=
  (ray_integral hc hl a hb).1

end AFStability.Graph
