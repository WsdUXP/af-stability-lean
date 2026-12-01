import AFStability.QuadratureSphere
import AFStability.PartI

/-! A positive covariance controls the diameter through the self-support
integral, independently of the translation chosen for the realizing body. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Quadrature Set MeasureTheory Topology
variable {d : ℕ}

theorem covariance_floor [Nonempty (Dir d)] (ξ : Area d) (span : supportSpan ξ = ⊤) :
    ∃ c > (0:ℝ), ∀ a : Dir d, c ≤ ∫ u : Dir d, (inner ℝ a.val u.val)^2 ∂(ξ : Measure _) := by
  let Q := (∫ u, sphereMoments d u ∂(ξ : Measure _)).2
  have eqn (a : Space d) : (∫ u : Dir d, (inner ℝ a u.val)^2 ∂(ξ : Measure _)) = inner ℝ a (Q a) := by
    let L := ((innerSL ℝ) a).comp (((ContinuousLinearMap.apply ℝ (Space d)) a).comp
      (ContinuousLinearMap.snd ℝ (Space d) (Space d →L[ℝ] Space d)))
    have eq (u : Dir d) : L (sphereMoments d u) = (inner ℝ a u.val)^2 := by
      change inner ℝ a (inner ℝ u.val a • u.val) = _
      rw [real_inner_smul_right,real_inner_comm u.val a,pow_two]
    simp_rw [←eq]
    exact L.integral_comp_comm ((sphereMoments d).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have pos (a : Dir d) : 0 < inner ℝ a.val (Q a.val) := by
    rw [←eqn]
    apply lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _))
    intro he
    have hz := (squareMoment_zero_iff ξ a.val).mp he.symm
    rw [span] at hz
    have hzero : inner ℝ a.val a.val = 0 := hz (Submodule.mem_top : a.val ∈ ⊤)
    have ha := (inner_self_eq_zero (𝕜 := ℝ)).mp hzero
    have hn : ‖a.val‖ = 1 := by simpa [Metric.mem_sphere] using a.property
    simp [ha] at hn
  have ct : Continuous (fun a : Dir d => inner ℝ a.val (Q a.val)) :=
    continuous_subtype_val.inner (Q.continuous.comp continuous_subtype_val)
  obtain ⟨a,_,hm⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set (Dir d)).Nonempty) ct.continuousOn
  exact ⟨_,pos a,fun b => eqn b.val ▸ hm (mem_univ b)⟩

theorem diameter_by_support (ν : Area d) (center : (∫ u : Dir d, u.val ∂(ν : Measure _)) = 0)
    {c : ℝ} (hc : 0 < c) (floor : ∀ a : Dir d, c ≤ ∫ u : Dir d, (inner ℝ a.val u.val)^2 ∂(ν : Measure _))
    (A : Body d) {x y : Space d} (hx : x ∈ A.carrier) (hy : y ∈ A.carrier) :
    c * ‖x-y‖ ≤ 2 * ∫ u, supportFn A u ∂(ν : Measure _) := by
  have lin (v : Space d) : (∫ u : Dir d, inner ℝ v u.val ∂(ν : Measure _)) = 0 := by
    rw [show (∫ u : Dir d, inner ℝ v u.val ∂(ν : Measure _)) =
      (innerSL ℝ v) (∫ u : Dir d, u.val ∂(ν : Measure _)) from
        (innerSL ℝ v).integral_comp_comm (continuous_subtype_val.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),center,map_zero]
  let H := supportFn A
  have int {f : Dir d → ℝ} (h : Continuous f) : Integrable f (ν : Measure _) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ih : Integrable H (ν : Measure _) := int (continuous_supportFn A)
  have iy := int (continuous_const.inner continuous_subtype_val : Continuous fun u : Dir d => inner ℝ y u.val)
  have hz : 0 ≤ ∫ u, H u ∂(ν : Measure _) := (lin y) ▸ integral_mono iy ih (fun u => inner_le_supportFn A u hy)
  by_cases hp : x-y = 0
  · simpa [hp] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz
  let t := ‖x-y‖
  have ht : 0 < t := norm_pos_iff.mpr hp
  let a : Dir d := ⟨t⁻¹ • (x-y),by simp [t,norm_smul,(norm_pos_iff.mpr hp).ne']⟩
  let f (u : Dir d) := inner ℝ a.val u.val
  have cf : Continuous f := continuous_const.inner continuous_subtype_val
  have side (u : Dir d) : t*(f u^2+f u) ≤ 2*(H u-inner ℝ y u.val) := by
    have normf : |f u| ≤ 1 := by simpa [f] using (abs_real_inner_le_norm a.val u.val)
    have hfx : t*f u = inner ℝ x u.val-inner ℝ y u.val := by
      change t * inner ℝ (t⁻¹ • (x-y)) u.val = _
      rw [real_inner_smul_left,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,inner_sub_left]
    have h1 := inner_le_supportFn A u hx
    have h2 := inner_le_supportFn A u hy
    change _ ≤ 2*(supportFn A u-_)
    by_cases h : 0 ≤ f u
    · have hq : (f u)^2 ≤ f u := by nlinarith [mul_nonneg h (sub_nonneg.mpr (abs_le.mp normf).2)]
      nlinarith [mul_le_mul_of_nonneg_left hq ht.le]
    · have hq : (f u)^2 ≤ -(f u) := by nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (show 0 ≤ 1+f u by linarith [(abs_le.mp normf).1])]
      nlinarith [mul_le_mul_of_nonneg_left hq ht.le]
  have hi := integral_mono (int (continuous_const.mul ((cf.pow 2).add cf)))
    (int (continuous_const.mul ((continuous_supportFn A).sub (continuous_const.inner continuous_subtype_val)))) side
  change (∫ u, t * (f u ^ 2 + f u) ∂(ν : Measure _)) ≤ ∫ u, 2 * (H u - inner ℝ y u.val) ∂(ν : Measure _) at hi
  have hf0 : (∫ u, f u ∂(ν : Measure _)) = 0 := lin a.val
  rw [integral_const_mul,integral_const_mul,integral_add (int (cf.pow 2)) (int cf),
    integral_sub ih iy,lin y,hf0,add_zero,sub_zero] at hi
  exact (mul_le_mul_of_nonneg_right (floor a) ht.le).trans (by simpa [mul_comm] using hi)

end AFStability.OneBlock
