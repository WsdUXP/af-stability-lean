import AFPart2.Radical
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite-dimensional estimate modulo the nullspace

The primitive space of piecewise-linear support functions is finite
dimensional. This file proves the norm estimate used in the proof of
Proposition `prop:polytopal-stability`, in the norm originally put on
the space (so it applies directly to the supremum norm). -/

namespace AFPart2.Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem unit_normalization {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  simpa [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] using (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx))

/-- A continuous, strictly positive homogeneous energy of degree two
controls the squared norm uniformly. -/
theorem norm_sq_le_energy (q : E → ℝ) (hq : Continuous q)
    (hscale : ∀ (t : ℝ) x, q (t • x) = t^2 * q x)
    (hpos : ∀ x ≠ 0, 0 < q x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖^2 ≤ C * q x := by
  have hzero : q 0 = 0 := by simpa using hscale 0 0
  by_cases hn : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hn hq.continuousOn
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hyq := hpos y hy0
    refine ⟨(q y)⁻¹, inv_pos.mpr hyq, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, hzero]
    have hr : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hm : q y ≤ q x / ‖x‖^2 := by
      have hh := hmin (unit_normalization hx)
      simpa [hscale, inv_pow, div_eq_mul_inv, mul_comm] using hh
    have hd := (le_div_iff₀ hr).mp hm
    calc
      ‖x‖^2 ≤ q x / q y := (le_div_iff₀ hyq).mpr (by simpa [mul_comm] using hd)
      _ = _ := by ring
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      exact hn ⟨_, unit_normalization hx⟩
    simp [hx, hzero]

/-- Equation (33) in the manuscript. The subspace `K` is the kernel in the
primitive space, and `q` is its nonnegative energy. The two kernel hypotheses
are precisely that its translates preserve energy and its complement has
positive energy. The proof constructs a correction from an algebraic
complement and allows a zero-dimensional complement. -/
theorem exists_kernel_correction (q : E → ℝ) (K : Submodule ℝ E) (hq : Continuous q)
    (hscale : ∀ (t : ℝ) x, q (t • x) = t^2 * q x)
    (hpos : ∀ x ∉ K, 0 < q x) (hadd : ∀ w ∈ K, ∀ v, q (w + v) = q v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∃ w ∈ K, ‖x - w‖^2 ≤ C * q x := by
  obtain ⟨W, hW⟩ := K.exists_isCompl
  have wpos : ∀ x : W, x ≠ 0 → 0 < q (x : E) := by
    intro x hx
    apply hpos
    intro hk
    apply hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hW.disjoint) _ hk x.property
  obtain ⟨C, hc, hbound⟩ := norm_sq_le_energy (fun w : W => q (w : E))
    (hq.comp continuous_subtype_val) (fun t w => hscale t (w : E)) wpos
  refine ⟨C, hc, fun x => ?_⟩
  have hx : x ∈ K ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨w, hw, ?_⟩
  simpa [hadd w hw v, add_sub_cancel_left] using hbound (⟨v,hv⟩ : W)

/-- The norm estimate from a positive semidefinite symmetric bilinear form
alone. The correction annihilates every test vector. -/
theorem bilinear_kernel_correction (A : LinearMap.BilinForm ℝ E)
    (hs : ∀ x y, A x y = A y x) (hn : ∀ x, 0 ≤ A x x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∃ w, inRadical A w ∧ ‖x - w‖^2 ≤ C * A x x := by
  let K := LinearMap.ker A
  have hNP : primitiveNonpos (-A) (0 : E) := by
    intro g _
    simpa using neg_nonpos.mpr (hn g)
  have ns : ∀ x y, (-A) x y = (-A) y x := fun x y => by simp [hs x y]
  have hpos (x : E) (hx : x ∉ K) : 0 < A x x := by
    refine lt_of_le_of_ne (hn x) (fun hz => hx ?_)
    change A x = 0
    ext y
    have h := primitive_isotropic_orthogonal (-A) ns hNP (f := x) (p := y)
      (by simp) (by simp [← hz]) (by simp)
    simpa using h
  have hcont : Continuous (fun x : E => A x x) := by
    let B := A.toContinuousBilinearMap
    exact B.continuous.clm_apply continuous_id
  have hscale (t : ℝ) (x : E) : A (t • x) (t • x) = t^2 * A x x := by simp; ring
  have hadd (w : E) (hw : w ∈ K) (v : E) : A (w+v) (w+v) = A v v := by
    change A w = 0 at hw
    simp [hw, hs v w]
  obtain ⟨C, hc, hb⟩ := exists_kernel_correction (fun x => A x x) K hcont hscale hpos hadd
  refine ⟨C, hc, fun x => ?_⟩
  obtain ⟨w, hw, h⟩ := hb x
  exact ⟨w, fun y => by change A w = 0 at hw; simp [hw], h⟩

end AFPart2.Stability
