import AFStability.GraphBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Great-circle geometry behind the chart on an affine one-cell. A line
`x₀ + t • a` in the transverse space becomes the normalization of
`v + x₀ + t • a` on the sphere. -/
noncomputable section
namespace AFStability.Graph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def circle (e a : E) (s : ℝ) := Real.cos s • e + Real.sin s • a

theorem hasDerivAt_circle (e a : E) (s : ℝ) :
    HasDerivAt (circle e a) ((-Real.sin s) • e + Real.cos s • a) s :=
  ((Real.hasDerivAt_cos s).smul_const e).add ((Real.hasDerivAt_sin s).smul_const a)

theorem circle_norm (e a : E) (he : ‖e‖ = 1) (ha : ‖a‖ = 1)
    (ho : inner ℝ e a = 0) (s : ℝ) : ‖circle e a s‖ = 1 := by
  have h : ‖circle e a s‖ ^ 2 = 1 := by
    rw [circle,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho]
    simp [norm_smul,he,ha,sq_abs,add_comm]
  nlinarith [norm_nonneg (circle e a s)]

theorem circle_speed (e a : E) (he : ‖e‖ = 1) (ha : ‖a‖ = 1)
    (ho : inner ℝ e a = 0) (s : ℝ) : ‖deriv (circle e a) s‖ = 1 := by
  rw [(hasDerivAt_circle e a s).deriv]
  have h : ‖(-Real.sin s) • e + Real.cos s • a‖^2 = 1 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho]
    simp [norm_smul,he,ha,sq_abs,Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg ((-Real.sin s) • e + Real.cos s • a)]

private theorem sqrt_ratio {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Real.sqrt (1+(t/c)^2) = radius c t / c := by
  have he : 1 + (t/c)^2 = (c^2+t^2)/c^2 := by field_simp [hc.ne']
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hc.le,radius]

/-- The projective parametrization of the affine edge equals the unit-speed
circle evaluated at its signed arclength `angle c t`. -/
theorem circle_angle {c : ℝ} (hc : 0 < c) (b a : E) (t : ℝ) :
    circle (c⁻¹ • b) a (angle c t) = (radius c t)⁻¹ • (b + t • a) := by
  have hr : 0 < radius c t := Real.sqrt_pos.2 (by positivity)
  unfold circle angle
  rw [Real.cos_arctan,Real.sin_arctan,sqrt_ratio hc,smul_smul,smul_add,smul_smul]
  congr 1 <;> congr 1 <;> field_simp [hc.ne',hr.ne']

/-- For an actual positively homogeneous function this chart is its
restriction to the actual affine line, with no change of its values. -/
theorem chart_circle_eq {c : ℝ} (hc : 0 < c) (z : E → ℝ)
    (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, z (r • x) = r * z x)
    (b a : E) (t : ℝ) :
    chart c (fun s => z (circle (c⁻¹ • b) a s)) t = z (b+t • a) := by
  have hr : 0 < radius c t := Real.sqrt_pos.2 (by positivity)
  rw [chart,circle_angle hc,hom _ (inv_nonneg.mpr hr.le),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

/-- For the line used in a critical graph `b = v + x₀`, where `v` is
unit and `x₀` is the perpendicular offset in the transverse space. -/
theorem offset_norm_sq (v x₀ : E) (hv : ‖v‖ = 1) (h : inner ℝ v x₀ = 0) :
    ‖v+x₀‖^2 = 1+‖x₀‖^2 := by simp [norm_add_sq_real,hv,h]

/-- The circle of any one-cell has angular length at most π, uniformly in
its endpoints and perpendicular displacement. -/
theorem angular_length_bound (c a b : ℝ) : |angle c b - angle c a| ≤ Real.pi := by
  have h₁ := Real.arctan_lt_pi_div_two (a/c)
  have h₂ := Real.arctan_lt_pi_div_two (b/c)
  have h₃ := Real.neg_pi_div_two_lt_arctan (a/c)
  have h₄ := Real.neg_pi_div_two_lt_arctan (b/c)
  unfold angle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end AFStability.Graph
