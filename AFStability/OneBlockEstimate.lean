import AFStability.TraceLift
import AFStability.Duality
import AFStability.QuadratureFinite

/-! Reconstruction after trace coercivity, equations (27)--(30) of the
one-block argument. The same constant works across the replacement family. -/
noncomputable section
open Set MeasureTheory Topology
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFPart2.Stability
variable {n : ℕ} {ι : Type*}

private theorem estimate_from_parts {t v H A B C δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (trace : t^2 ≤ A*δ) (energy : v ≤ 2*δ + 2*B*t^2) :
    H*t + C*Real.sqrt v ≤
      (H*Real.sqrt A + C*Real.sqrt (2+2*B*A))*Real.sqrt δ := by
  have ht' : t ≤ Real.sqrt A * Real.sqrt δ := by
    rw [← Real.sqrt_mul hA]
    exact (Real.le_sqrt ht (mul_nonneg hA hδ)).mpr trace
  have he : v ≤ (2+2*B*A)*δ := by
    have := mul_le_mul_of_nonneg_left trace (show 0 ≤ 2*B by positivity)
    linarith
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (by positivity)] at hs
  exact (add_le_add (mul_le_mul_of_nonneg_left ht' hH) (mul_le_mul_of_nonneg_left hs hC)).trans_eq (by ring)

private theorem absIntegral_le_mass (μ : Area n) (f : C(Dir n,ℝ)) :
    absIntegral μ f ≤ ‖f‖ * (μ : Measure (Dir n)).real univ := by
  have h := absIntegral_sub_le μ f 0
  simpa [absIntegral,integral_const,mul_comm] using h

/-- Uniform stability on the common primitive space follows from the trace
estimate and the control of functions with vanishing trace. -/
theorem uniformPrimitiveEstimate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (P W : Submodule ℝ (Virtual n)) (R : Virtual n →ₗ[ℝ] F)
    (Q : ι → Form (Virtual n)) (μ : ι → Area n)
    (hWP : W ≤ P) (sym : ∀ i x y, Q i x y = Q i y x)
    (rad : ∀ i w, w ∈ W → inRadical (Q i) w)
    (primitive : ∀ i g, g ∈ P → Q i g g ≤ 0)
    (test : ∀ x y, ∃ M : ℝ, ∀ i, |Q i x y| ≤ M)
    {A M C : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (mass : ∀ i, (μ i : Measure (Dir n)).real univ ≤ M)
    (trace : ∀ i g, g ∈ P → (traceDistance R W g)^2 ≤ A*(-Q i g g))
    (zero : ∀ i z, z ∈ P → R z = 0 →
      ∃ w ∈ W, absIntegral (μ i) (virtualTrace n (z-w)) ≤ C*Real.sqrt (-Q i z z)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i g, g ∈ P →
      ∃ w ∈ W, absIntegral (μ i) (virtualTrace n (g-w)) ≤ K*Real.sqrt (-Q i g g) := by
  obtain ⟨A₀,hA₀,B,hB,lift⟩ := uniformTraceLift P R Q test
  let K := (M*A₀)*Real.sqrt A + C*Real.sqrt (2+2*B*A)
  refine ⟨K,by dsimp [K]; positivity,fun i g hg => ?_⟩
  obtain ⟨w,hw,hT⟩ := traceDistance_attained R W g
  let t := ‖R (g-w)‖
  let δ := -Q i g g
  obtain ⟨h,hh,hr,hN,hQ⟩ := lift (g-w) (P.sub_mem hg (hWP hw))
  let z := g-w-h
  have hz : z ∈ P := P.sub_mem (P.sub_mem hg (hWP hw)) hh
  have hzR : R z = 0 := by simp [z,hr]
  obtain ⟨w',hw',hZ⟩ := zero i z hz hzR
  have hg' := sub_radical_square (Q i) (sym i) g w (rad i w hw)
  have he : -Q i z z ≤ 2*δ+2*B*t^2 := by
    have hplus := primitive i ((g-w)+h) (P.add_mem (P.sub_mem hg (hWP hw)) hh)
    have hpar : Q i z z + Q i (g-w+h) (g-w+h) = 2*Q i (g-w) (g-w) + 2*Q i h h := by
      simp only [z,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]; ring
    rw [hg'] at hpar
    have hhQ := (neg_le_abs (Q i h h)).trans (hQ i)
    dsimp [δ,t]
    linarith
  have hgoal := estimate_from_parts (v := -Q i z z) (H := M*A₀) (norm_nonneg (R (g-w)))
    (neg_nonneg.mpr (primitive i g hg)) (mul_nonneg hM hA₀) hA hB hC (hT ▸ trace i g hg) he
  have hhbound : absIntegral (μ i) (virtualTrace n h) ≤ (M*A₀)*t := by
    apply (absIntegral_le_mass _ _).trans
    calc
      _ ≤ (A₀*t)*M := mul_le_mul hN (mass i) (measureReal_nonneg) (mul_nonneg hA₀ (norm_nonneg _))
      _ = _ := by ring
  refine ⟨w+w',W.add_mem hw hw',?_⟩
  have alg : g-(w+w') = h+(z-w') := by dsimp [z]; abel
  rw [alg,map_add]
  exact (Gluing.l1_add (μ i) _ _).trans ((add_le_add hhbound hZ).trans hgoal)

end AFStability.OneBlock
