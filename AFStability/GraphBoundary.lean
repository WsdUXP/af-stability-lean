import AFStability.GraphEnergy
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Cancellation of the finite endpoints and the absence of flux at the far
end of a ray.  The incidence vectors at a vertex point away from the vertex. -/
noncomputable section
open Filter
open scoped Topology
namespace AFStability.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The factor left by the one-dimensional integration by parts is the
same at all half-edges at a vertex, up to their outgoing coordinate. -/
theorem flux_at_vertex {c t p : ℝ} {a x : E} (hcoordinate : t = inner ℝ x a)
    (hradius : c^2+t^2 = 1+‖x‖^2) :
    t * p^2 / (c^2+t^2) = p^2 / (1+‖x‖^2) * inner ℝ x a := by
  rw [hradius,hcoordinate]
  ring

/-- Kirchhoff balance implies exact cancellation of all endpoint fluxes at
one vertex. The statement includes vertices of arbitrary finite valence. -/
theorem balanced_flux {ι : Type*} (I : Finset ι) (x : E) (p : ℝ)
    (weight : ι → ℝ) (outgoing : ι → E) (t c : ι → ℝ)
    (hcoordinate : ∀ i ∈ I, t i = inner ℝ x (outgoing i))
    (hradius : ∀ i ∈ I, c i ^ 2 + t i ^ 2 = 1 + ‖x‖^2)
    (balance : ∑ i ∈ I, weight i • outgoing i = 0) :
    ∑ i ∈ I, weight i * (t i * p^2 / (c i ^ 2 + t i ^ 2)) = 0 := by
  calc
    _ = ∑ i ∈ I, (p^2/(1+‖x‖^2)) * inner ℝ x (weight i • outgoing i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [flux_at_vertex (hcoordinate i hi) (hradius i hi),real_inner_smul_right]
      ring
    _ = (p^2/(1+‖x‖^2)) * inner ℝ x (∑ i ∈ I, weight i • outgoing i) := by
      rw [inner_sum,Finset.mul_sum]
    _ = 0 := by rw [balance,inner_zero_right,mul_zero]

/-- No positive-length tail remains at the infinite endpoint of a ray.
Eventual boundedness suffices, without any limit for `p` itself. -/
theorem flux_tendsto_zero {p : ℝ → ℝ} (c : ℝ) {M : ℝ}
    (hb : ∀ᶠ t in atTop, |p t| ≤ M) : Tendsto (flux c p) atTop (𝓝 0) := by
  have ht : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  apply squeeze_zero' (ht.mono fun t ht => by unfold flux; positivity)
    (g := fun t : ℝ => M^2 * t⁻¹)
  · filter_upwards [ht,hb] with t ht hb
    have hp : p t ^ 2 ≤ M^2 := by
      calc
        p t ^ 2 = |p t|^2 := (sq_abs _).symm
        _ ≤ M^2 := pow_le_pow_left₀ (abs_nonneg _) hb _
    have hden : 0 < c^2+t^2 := by positivity
    unfold flux
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hden ht).mpr
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hp),mul_nonneg (sq_nonneg c) (sq_nonneg M)]
  · simpa using (tendsto_const_nhds (x := M^2)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))

/-- A Lipschitz homogeneous function vanishing in the ray direction has a
bounded affine trace on the ray.  Only the fixed transverse offset enters. -/
theorem bounded_on_ray {z : E → ℝ} {K : NNReal} (hl : LipschitzWith K z)
    (a x₀ : E) (zero : z a = 0)
    (hom : ∀ (t : ℝ), 0 ≤ t → z (t • a) = t * z a) (t : ℝ) (ht : 0 ≤ t) :
    |z (x₀+t • a)| ≤ K * ‖x₀‖ := by
  have h := hl.dist_le_mul (x₀+t • a) (t • a)
  rw [hom t ht,zero,mul_zero,Real.dist_eq,sub_zero,dist_eq_norm,add_sub_cancel_right] at h
  exact h

end AFStability.Graph
