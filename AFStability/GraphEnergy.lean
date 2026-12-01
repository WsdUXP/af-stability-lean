import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The spherical chart of one edge of the critical graph.  If its affine
line is `x₀ + t a`, with `x₀ ⟂ a`, then `c = √(1 + ‖x₀‖²)`.  Its spherical
arclength parameter measured from `t = 0` is `arctan (t/c)`. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace AFStability.Graph

def angle (c t : ℝ) := Real.arctan (t / c)
def radius (c t : ℝ) := Real.sqrt (c^2+t^2)
def chart (c : ℝ) (z : ℝ → ℝ) (t : ℝ) := radius c t * z (angle c t)
def flux (c : ℝ) (p : ℝ → ℝ) (t : ℝ) := t * p t ^ 2 / (c^2+t^2)

private theorem denominator_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < c^2+t^2 := by positivity

@[simp] theorem radius_sq (c t : ℝ) : radius c t ^ 2 = c^2+t^2 :=
  Real.sq_sqrt (by positivity)

theorem hasDerivAt_angle {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (angle c) (c/(c^2+t^2)) t := by
  convert ((hasDerivAt_id t).div_const c).arctan using 1
  dsimp
  field_simp [hc.ne', (denominator_pos hc t).ne']

theorem hasDerivAt_radius {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (radius c) (t / radius c t) t := by
  have h := ((((hasDerivAt_id t).pow 2).const_add (c^2)).sqrt (denominator_pos hc t).ne')
  convert h using 1
  dsimp [radius]
  ring

def velocity (c : ℝ) (z dz : ℝ → ℝ) (t : ℝ) :=
  (t * z (angle c t) + c * dz (angle c t)) / radius c t

def fluxRate (c : ℝ) (z dz : ℝ → ℝ) (t : ℝ) :=
  z (angle c t)^2 + t * (2 * z (angle c t) * dz (angle c t) * (c/(c^2+t^2)))

theorem hasDerivAt_chart_at {c : ℝ} (hc : 0 < c) (z dz : ℝ → ℝ) (t : ℝ)
    (hz : HasDerivAt z (dz (angle c t)) (angle c t)) :
    HasDerivAt (chart c z) (velocity c z dz t) t := by
  have hr : 0 < radius c t := Real.sqrt_pos.2 (denominator_pos hc t)
  have hd := (hasDerivAt_radius hc t).mul (hz.comp t (hasDerivAt_angle hc t))
  convert hd using 1
  unfold velocity
  simp only [Function.comp_apply]
  rw [← radius_sq]
  field_simp [hr.ne']

theorem hasDerivAt_chart {c : ℝ} (hc : 0 < c) (z dz : ℝ → ℝ)
    (hz : ∀ s, HasDerivAt z (dz s) s) (t : ℝ) :
    HasDerivAt (chart c z) ((t * z (angle c t) + c * dz (angle c t)) / radius c t) t :=
  hasDerivAt_chart_at hc z dz t (hz _)

theorem flux_chart_eq {c : ℝ} (hc : 0 < c) (z : ℝ → ℝ) :
    flux c (chart c z) = fun t => t * z (angle c t)^2 := by
  funext x
  rw [flux,chart,mul_pow, radius_sq]
  field_simp [(denominator_pos hc x).ne']

theorem hasDerivAt_flux_at {c : ℝ} (hc : 0 < c) (z dz : ℝ → ℝ) (t : ℝ)
    (hz : HasDerivAt z (dz (angle c t)) (angle c t)) :
    HasDerivAt (flux c (chart c z)) (fluxRate c z dz t) t := by
  rw [flux_chart_eq hc]
  convert (hasDerivAt_id t).mul ((hz.comp t (hasDerivAt_angle hc t)).pow 2) using 1
  dsimp [fluxRate]
  ring

theorem density {c : ℝ} (hc : 0 < c) (z dz : ℝ → ℝ) (t : ℝ) :
    c * ((dz (angle c t)^2-z (angle c t)^2)*(c/(c^2+t^2))) =
      velocity c z dz t ^ 2 - fluxRate c z dz t := by
  unfold velocity fluxRate
  rw [div_pow,radius_sq]
  field_simp [(denominator_pos hc t).ne']
  ring

/-- The signed spherical energy on a compact edge equals its Euclidean
Dirichlet energy minus the two endpoint fluxes. The derivative on the
right is that of the actual homogeneous pullback `chart c z`. -/
theorem chart_energy {c : ℝ} (hc : 0 < c) {z dz : ℝ → ℝ}
    (hz : ∀ s, HasDerivAt z (dz s) s) (hdz : Continuous dz) (a b : ℝ) :
    c * (∫ s in angle c a..angle c b, dz s^2 - z s^2) =
      (∫ t in a..b, deriv (chart c z) t ^ 2) - (flux c (chart c z) b - flux c (chart c z) a) := by
  have hz' : Continuous z := continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt
  have ha : Continuous (angle c) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_angle hc t).continuousAt
  have hr : Continuous (radius c) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radius hc t).continuousAt
  have hn : ∀ t : ℝ, radius c t ≠ 0 := fun t => (Real.sqrt_pos.2 (denominator_pos hc t)).ne'
  have hden : Continuous (fun t : ℝ => c/(c^2+t^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => (denominator_pos hc t).ne'
  have vcont : Continuous (velocity c z dz) :=
    ((continuous_id.mul (hz'.comp ha)).add (continuous_const.mul (hdz.comp ha))).div hr hn
  have fcont : Continuous (fluxRate c z dz) :=
    ((hz'.comp ha).pow 2).add (continuous_id.mul (((continuous_const.mul (hz'.comp ha)).mul (hdz.comp ha)).mul hden))
  have vder : deriv (chart c z) = velocity c z dz := funext fun t => (hasDerivAt_chart hc z dz hz t).deriv
  have sub := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b)
    (fun t _ => hasDerivAt_angle hc t) hden.continuousOn ((hdz.pow 2).sub (hz'.pow 2))
  rw [← sub, ← intervalIntegral.integral_const_mul, vder]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_flux_at hc z dz t (hz _)) (fcont.intervalIntegrable a b)]
  rw [← intervalIntegral.integral_sub ((vcont.pow 2).intervalIntegrable a b) (fcont.intervalIntegrable a b)]
  exact intervalIntegral.integral_congr fun t _ => density hc z dz t

end AFStability.Graph
