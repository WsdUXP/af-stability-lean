import AFStability.GraphSphericalOperator
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Stability of angular derivatives under approximation of support functions.
A common circumradius makes all angular traces semiconvex with a common
constant. Secants of convex functions then give convergence of derivatives
at each point of simultaneous differentiability. -/
noncomputable section
open Filter Set MeasureTheory AFPart2.Geometry
open scoped Topology
namespace AFStability.Graph
variable {n : ℕ}

/-- The derivative of a convex sequence converges wherever the limit and
all approximants are differentiable. Pointwise convergence suffices. -/
theorem convex_deriv_limit (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ)
    (conv : ∀ j, ConvexOn ℝ univ (F j)) (lim : ∀ s, Tendsto (fun j => F j s) atTop (𝓝 (f s)))
    (dF : ∀ j, DifferentiableAt ℝ (F j) t) (df : DifferentiableAt ℝ f t) :
    Tendsto (fun j => deriv (F j) t) atTop (𝓝 (deriv f t)) := by
  have ds := hasDerivAt_iff_tendsto_slope.mp df.hasDerivAt
  have dslope (s : ℝ) : Tendsto (fun j => slope (F j) t s) atTop (𝓝 (slope f t s)) := by
    simp only [slope_def_field]
    exact ((lim s).sub (lim t)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have H := (ds.eventually_const_lt hl).filter_mono (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ by intro x h; simpa using h.ne))
    have hb : ∀ᶠ s in 𝓝[Iio t] t, s < t := self_mem_nhdsWithin
    obtain ⟨s,hs,hh⟩ := (hb.and H).exists
    filter_upwards [(dslope s).eventually_const_lt hh] with j hj
    have hsec := (conv j).slope_le_deriv (mem_univ s) (mem_univ t) hs (dF j)
    exact hj.trans_le (by simpa only [slope_comm (F j) s t] using hsec)
  · intro r hr
    have H := (ds.eventually_lt_const hr).filter_mono (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ by intro x h; simpa using h.ne'))
    have hb : ∀ᶠ s in 𝓝[Ioi t] t, t < s := self_mem_nhdsWithin
    obtain ⟨s,hs,hh⟩ := (hb.and H).exists
    filter_upwards [(dslope s).eventually_lt_const hh] with j hj
    exact ((conv j).deriv_le_slope (mem_univ t) (mem_univ s) hs (dF j)).trans_lt hj

/-- The angular support of any body in a ball has common semiconvexity
constant equal to the ball radius. The inequality is inherited from the
linear support tests after selecting a support point at the middle angle. -/
theorem angular_semiconvex (X : Body n) (u a : Space n) (hu : ‖u‖ = 1)
    (ha : ‖a‖ = 1) (perp : inner ℝ u a = 0) (R : ℝ)
    (bound : ∀ p ∈ X.carrier, ‖p‖ ≤ R) :
    ConvexOn ℝ univ (fun t => homogeneousSupport X (circle u a t) + R / 2 * t ^ 2) := by
  let dir (s : ℝ) : Dir n := ⟨circle u a s,by simpa using circle_norm u a hu ha perp s⟩
  have circ (p : Space n) (s : ℝ) : inner ℝ p (circle u a s) =
      harmonic (inner ℝ p u) (inner ℝ p a) s := by
    simp [circle,harmonic,inner_add_right,real_inner_smul_right,mul_comm]
  have quad (s : ℝ) : HasDerivAt (fun t => R/2*t^2) (R*s) s := by
    convert ((hasDerivAt_id s).pow 2).const_mul (R/2) using 1
    simp
    ring
  have cv (p : Space n) (hp : p ∈ X.carrier) :
      ConvexOn ℝ univ (fun s => harmonic (inner ℝ p u) (inner ℝ p a) s + R/2*s^2) := by
    let A := inner ℝ p u
    let B := inner ℝ p a
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => harmonicVel A B t + R*t)
      (f'' := fun t => -harmonic A B t + R) convex_univ
    · unfold harmonic
      fun_prop
    · exact fun s _ => ((hasDerivAt_harmonic A B s).add (quad s)).hasDerivWithinAt
    · intro s _
      have hR : HasDerivAt (fun t : ℝ => R*t) R s := by simpa using (hasDerivAt_id s).const_mul R
      exact ((hasDerivAt_harmonicVel A B s).add hR).hasDerivWithinAt
    · intro s _
      have h := real_inner_le_norm p (circle u a s)
      rw [circle_norm u a hu ha perp,mul_one,circ] at h
      dsimp [A,B]
      linarith [bound p hp]
  refine ⟨convex_univ,?_⟩
  intro x _ y _ c d hc hd hcd
  let t := c • x + d • y
  obtain ⟨p,hp,hm⟩ := exists_supportPoint X (dir t)
  change inner ℝ p (circle u a t) = homogeneousSupport X (circle u a t) at hm
  have low (s : ℝ) : harmonic (inner ℝ p u) (inner ℝ p a) s ≤ homogeneousSupport X (circle u a s) := by
    rw [← circ]
    exact inner_le_supportFn X (dir s) hp
  have mid := (cv p hp).2 (mem_univ x) (mem_univ y) hc hd hcd
  change homogeneousSupport X (circle u a t) + R/2*t^2 ≤ _
  rw [← hm,circ]
  exact mid.trans (add_le_add (smul_le_smul_of_nonneg_left (add_le_add (low x) le_rfl) hc)
    (smul_le_smul_of_nonneg_left (add_le_add (low y) le_rfl) hd))

/-- Pointwise support convergence in a common bounding ball implies almost
everywhere convergence of the angular derivatives on a great circle. -/
theorem angular_deriv_limit_ae (P : ℕ → Body n) (X : Body n) (u a : Space n)
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (perp : inner ℝ u a = 0)
    (R : ℝ) (bound : ∀ j p, p ∈ (P j).carrier → ‖p‖ ≤ R)
    (lim : ∀ s, Tendsto (fun j => homogeneousSupport (P j) (circle u a s)) atTop
      (𝓝 (homogeneousSupport X (circle u a s)))) :
    ∀ᵐ s ∂volume, Tendsto (fun j => deriv (fun t => homogeneousSupport (P j) (circle u a t)) s)
       atTop (𝓝 (deriv (fun t => homogeneousSupport X (circle u a t)) s)) := by
  let ang (B : Body n) (s : ℝ) := homogeneousSupport B (circle u a s)
  have diff (B : Body n) : ∀ᵐ s ∂volume, DifferentiableAt ℝ (ang B) s := by
    obtain ⟨L,hL⟩ := virtual_circle_lipschitz (atom B) u a
    have H : LipschitzWith L (ang B) := by
      simpa [ang,homogeneousEval,atom,Finsupp.linearCombination_single] using hL
    exact H.ae_differentiableAt
  filter_upwards [diff X,ae_all_iff.mpr (fun j => diff (P j))] with s hX hP
  have quad : HasDerivAt (fun t => R/2*t^2) (R*s) s := by
    convert ((hasDerivAt_id s).pow 2).const_mul (R/2) using 1
    simp
    ring
  have con := convex_deriv_limit (fun j t => ang (P j) t + R/2*t^2) (fun t => ang X t + R/2*t^2) s
    (fun j => angular_semiconvex _ _ _ hu ha perp R (bound j))
    (fun t => (lim t).add_const _) (fun j => (hP j).add quad.differentiableAt) (hX.add quad.differentiableAt)
  have d (B : Body n) (h : DifferentiableAt ℝ (ang B) s) :
      deriv (fun t => ang B t + R/2*t^2) s = deriv (ang B) s + R*s :=
    (h.hasDerivAt.add quad).deriv
  simp only [d X hX, fun j => d (P j) (hP j)] at con
  simpa only [add_sub_cancel_right] using con.sub_const (R*s)

/-- A common Euclidean circumradius bounds both the angular support value
and its Lipschitz constant, independently of the body's combinatorics. -/
theorem angular_bounded_lipschitz (B : Body n) (u a : Space n)
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (perp : inner ℝ u a = 0)
    (R : NNReal) (bound : ∀ p ∈ B.carrier, ‖p‖ ≤ R) :
    let h := fun t => homogeneousSupport B (circle u a t)
    (∀ s, |h s| ≤ R) ∧ LipschitzWith R h := by
  let dir (s : ℝ) : Dir n := ⟨circle u a s,by simpa using circle_norm u a hu ha perp s⟩
  have lip : LipschitzWith 1 (circle u a) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun s => (hasDerivAt_circle u a s).differentiableAt)
    intro s
    change ‖deriv (circle u a) s‖ ≤ (1:ℝ)
    rw [circle_speed u a hu ha perp]
  have sub (s t : ℝ) : homogeneousSupport B (circle u a s) - homogeneousSupport B (circle u a t) ≤
      (R:ℝ)*dist s t := by
    obtain ⟨p,hp,hm⟩ := exists_supportPoint B (dir s)
    have h₁ := inner_le_supportFn B (dir t) hp
    change inner ℝ p (circle u a s) = homogeneousSupport B (circle u a s) at hm
    change inner ℝ p (circle u a t) ≤ homogeneousSupport B (circle u a t) at h₁
    have hc : ‖circle u a s - circle u a t‖ ≤ dist s t := by
      simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using lip.dist_le_mul s t
    calc
      _ ≤ inner ℝ p (circle u a s) - inner ℝ p (circle u a t) := sub_le_sub hm.symm.le h₁
      _ = inner ℝ p (circle u a s - circle u a t) := (inner_sub_right _ _ _).symm
      _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul (bound p hp) hc (norm_nonneg _) R.coe_nonneg)
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · intro s
    obtain ⟨p,hp,hm⟩ := exists_supportPoint B (dir s)
    change inner ℝ p (circle u a s) = homogeneousSupport B (circle u a s) at hm
    change |homogeneousSupport B (circle u a s)| ≤ _
    rw [← hm]
    simpa [circle_norm u a hu ha perp] using (abs_real_inner_le_norm p (circle u a s)).trans
      (mul_le_mul_of_nonneg_right (bound p hp) (norm_nonneg _))
  · intro s t
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by have h := sub t s; rw [dist_comm t s] at h; linarith,sub s t⟩

/-- Continuity of the actual spherical mixed-energy integrand along a
sequence of real convex bodies with pointwise convergent support functions.
The first argument may be any Lipschitz virtual trace. -/
theorem angular_pairing_limit (P : ℕ → Body n) (X : Body n) (u a : Space n)
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (perp : inner ℝ u a = 0)
    (R : NNReal) (bound : ∀ j p, p ∈ (P j).carrier → ‖p‖ ≤ R)
    (lim : ∀ s, Tendsto (fun j => homogeneousSupport (P j) (circle u a s)) atTop
      (𝓝 (homogeneousSupport X (circle u a s))))
    (z : ℝ → ℝ) (K : NNReal) (hz : LipschitzWith K z) (l r : ℝ) :
    let h := fun (B : Body n) s => homogeneousSupport B (circle u a s)
    Tendsto (fun j => ∫ s in l..r, z s * h (P j) s - deriv z s * deriv (h (P j)) s)
       atTop (𝓝 (∫ s in l..r, z s * h X s - deriv z s * deriv (h X) s)) := by
  let h (B : Body n) (s : ℝ) := homogeneousSupport B (circle u a s)
  have bd (j : ℕ) := angular_bounded_lipschitz (P j) u a hu ha perp R (bound j)
  have dz (s : ℝ) : |deriv z s| ≤ K := norm_deriv_le_of_lipschitz hz
  have dh (j : ℕ) (s : ℝ) : |deriv (h (P j)) s| ≤ R := norm_deriv_le_of_lipschitz (bd j).2
  have dlim := angular_deriv_limit_ae P X u a hu ha perp R bound lim
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => |z s| * R + K*R)
  · apply Eventually.of_forall
    intro j
    exact ((hz.continuous.measurable.mul (bd j).2.continuous.measurable).sub
      ((measurable_deriv z).mul (measurable_deriv (h (P j))))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro j
    apply Eventually.of_forall
    intro s _
    calc
      _ ≤ |z s * h (P j) s| + |deriv z s * deriv (h (P j)) s| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ((bd j).1 s) (abs_nonneg _))
          (mul_le_mul (dz s) (dh j s) (abs_nonneg _) K.coe_nonneg)
  · exact ((hz.continuous.abs.mul continuous_const).add continuous_const).intervalIntegrable _ _
  · filter_upwards [dlim] with s hd
    intro _
    exact ((lim s).const_mul _).sub (hd.const_mul _)

end AFStability.Graph
