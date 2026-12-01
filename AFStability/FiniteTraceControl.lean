import AFPart2.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Positivity

/-! Stability equation (1.34). Finitely many absolute-value moments control
all the absolute integrals on a given finite-dimensional space of traces. -/
noncomputable section
open AFPart2 Set Filter MeasureTheory Topology
namespace AFStability
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private def aeNull (W : Submodule ℝ C(X,ℝ)) (μ : FiniteMeasure X) : Submodule ℝ W where
  carrier := {w | ∀ᵐ x ∂(μ : Measure X), (w : C(X,ℝ)) x = 0}
  zero_mem' := by simp
  add_mem' {w z} hw hz := by
    change ∀ᵐ x ∂(μ : Measure X), (w+z).val x = 0
    filter_upwards [hw,hz] with x hx hx'; simp [hx,hx']
  smul_mem' a w hw := by
    change ∀ᵐ x ∂(μ : Measure X), (a • w).val x = 0
    filter_upwards [hw] with x hx; simp [hx]

private theorem absIntegral_zero_iff (W : Submodule ℝ C(X,ℝ)) (μ : FiniteMeasure X) (w : W) :
    absIntegral μ w = 0 ↔ w ∈ aeNull W μ := by
  have hi := w.val.continuous.abs.integrable_of_hasCompactSupport
    (μ:=(μ : Measure X)) (HasCompactSupport.of_compactSpace _)
  change (∫ x, |w.val x| ∂(μ : Measure X)) = 0 ↔ ∀ᵐ x ∂(μ : Measure X), w.val x = 0
  rw [integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi]
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · exact abs_eq_zero.mp hx
  · simp [hx]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
private theorem massIntegral_eq (μ : FiniteMeasure X) :
    (∫ _ : X, (1:ℝ) ∂(μ : Measure X)) = (μ.mass : ℝ) := by
  simp [FiniteMeasure.mass,integral_const,measureReal_def]; rfl

/-- On a complement of the null space, cover the uniform unit sphere by
balls whose radii depend on the positive absolute integral at their centers. -/
private theorem tests_on_complement (W : Submodule ℝ C(X,ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X) (D : Submodule ℝ W)
    (positive : ∀ z : D, z ≠ 0 → 0 < absIntegral μ z.val.val) :
    ∃ T : Finset D, ∀ ν : FiniteMeasure X, ν.mass = μ.mass →
      (∀ w ∈ T, absIntegral ν w.val.val = absIntegral μ w.val.val) →
      ∀ w : D, absIntegral μ w.val.val ≤ 2 * absIntegral ν w.val.val := by
  classical
  letI : NormedAddCommGroup W := W.normedAddCommGroup
  letI : NormedSpace ℝ W := W.normedSpace
  letI : NormedAddCommGroup D := D.normedAddCommGroup
  letI : NormedSpace ℝ D := D.normedSpace
  letI : ProperSpace D := FiniteDimensional.proper_real D
  let r (z : D) := absIntegral μ z.val.val / (4 * ((μ.mass:ℝ)+1))
  let S := Metric.sphere (0 : D) 1
  have hs : IsCompact S := isCompact_sphere _ _
  obtain ⟨T,_,cover⟩ := hs.elim_nhds_subcover (fun z => Metric.ball z (r z)) (by
    intro z hz
    have normz : ‖z‖ = 1 := by simpa [S,Metric.mem_sphere] using hz
    have zne : z ≠ 0 := by intro h; simp [h] at normz
    exact Metric.ball_mem_nhds z (div_pos (positive z zne) (by positivity)))
  refine ⟨T,fun ν mass moments z => ?_⟩
  have unit (w : D) (hw : w ∈ S) : absIntegral μ w.val.val ≤ 2 * absIntegral ν w.val.val := by
    obtain ⟨t,ht,close⟩ := mem_iUnion₂.mp (cover hw)
    have gap := (lt_div_iff₀ (by positivity : 0 < 4*((μ.mass:ℝ)+1))).mp (Metric.mem_ball.mp close)
    have err : dist w t * (μ.mass:ℝ) ≤ absIntegral μ t.val.val / 4 := by nlinarith [show 0 ≤ dist w t from dist_nonneg]
    have hu := absIntegral_sub_le μ w.val.val t.val.val
    have hv := absIntegral_sub_le ν t.val.val w.val.val
    rw [massIntegral_eq] at hu
    rw [massIntegral_eq,mass,moments t ht] at hv
    have d1 : ‖w.val.val - t.val.val‖ = dist w t := (dist_eq_norm w t).symm
    have d2 : ‖t.val.val - w.val.val‖ = dist w t := (dist_eq_norm t w).symm.trans (dist_comm _ _)
    rw [d1] at hu
    rw [d2] at hv
    linarith [absIntegral_nonneg μ t.val.val]
  by_cases ez : z = 0
  · subst z; simp [absIntegral]
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr ez
  let w := ‖z‖⁻¹ • z
  have hw : w ∈ S := by
    change dist (‖z‖⁻¹ • z) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne']
  have hh := unit w hw
  have scale (η : FiniteMeasure X) : absIntegral η w.val.val = ‖z‖⁻¹ * absIntegral η z.val.val := by
    rw [show w.val.val = ‖z‖⁻¹ • z.val.val from rfl,absIntegral_smul,abs_of_pos (inv_pos.mpr hz)]
  rw [scale,scale] at hh
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hz)).mp (by linarith only [hh])

/-- Given a finite measure μ, the mass and the absolute integrals of these
finitely many functions suffice to control the entire trace space, including
when μ vanishes identically on a nonzero subspace. -/
theorem finite_absIntegral_tests (W : Submodule ℝ C(X,ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X) : ∃ T : Finset W, ∀ ν : FiniteMeasure X, ν.mass = μ.mass →
    (∀ w ∈ T, absIntegral ν w.val = absIntegral μ w.val) →
    ∀ w : W, absIntegral μ w.val ≤ 2 * absIntegral ν w.val := by
  classical
  let N := aeNull W μ
  obtain ⟨D,hd⟩ := N.exists_isCompl
  have positive (z : D) (hz : z ≠ 0) : 0 < absIntegral μ z.val.val := by
    apply lt_of_le_of_ne (absIntegral_nonneg _ _) (fun eq => ?_)
    have hN := (absIntegral_zero_iff W μ z.val).mp eq.symm
    exact hz (Subtype.ext ((Submodule.disjoint_def.mp hd.disjoint) _ hN z.property))
  obtain ⟨T,tests⟩ := tests_on_complement W μ D positive
  letI : Module.Free ℝ N := Module.Free.of_divisionRing ℝ N
  let b := Module.finBasis ℝ N
  let V := Finset.univ.image (fun i => (b i).val)
  refine ⟨V ∪ T.image Subtype.val,fun ν hm moments w => ?_⟩
  have null_le : N ≤ aeNull W ν := by
    let L := (aeNull W ν).comap N.subtype
    have hL : Submodule.span ℝ (range b) ≤ L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (absIntegral_zero_iff W ν (b i).val).mp
      rw [moments _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      exact (absIntegral_zero_iff W μ _).mpr (b i).property
    rw [b.span_eq] at hL
    exact fun z hz => hL (show (⟨z,hz⟩ : N) ∈ (⊤ : Submodule ℝ N) from trivial)
  have hw : w ∈ N ⊔ D := by rw [hd.sup_eq_top]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  have add_ae (η : FiniteMeasure X) (hy' : y ∈ aeNull W η) :
      absIntegral η (y+z).val = absIntegral η z.val := by
    apply integral_congr_ae
    filter_upwards [hy'] with x hx
    simp [hx]
  rw [add_ae μ hy,add_ae ν (null_le hy)]
  exact tests ν hm (fun v hv => moments _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))) ⟨z,hz⟩

/-- Choose the tests as actual representatives from the original space when
W consists of virtual bodies and F is their trace on the sphere. -/
theorem finite_absIntegral_tests_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (F : V →ₗ[ℝ] C(X,ℝ)) [FiniteDimensional ℝ (W.map F)]
    (μ : FiniteMeasure X) : ∃ T : Finset W, ∀ ν : FiniteMeasure X, ν.mass = μ.mass →
    (∀ w ∈ T, absIntegral ν (F w.val) = absIntegral μ (F w.val)) →
    ∀ w : W, absIntegral μ (F w.val) ≤ 2 * absIntegral ν (F w.val) := by
  classical
  obtain ⟨T,tests⟩ := finite_absIntegral_tests (W.map F) μ
  have surj (x : W.map F) : ∃ w : W, F w.val = x.val := by
    obtain ⟨v,hv,he⟩ := x.property
    exact ⟨⟨v,hv⟩,he⟩
  choose lift hlift using surj
  refine ⟨T.image lift,fun ν hm moments w => ?_⟩
  apply tests ν hm _ ⟨F w.val,w.val,w.property,rfl⟩
  intro x hx
  rw [←hlift x]
  exact moments (lift x) (Finset.mem_image_of_mem _ hx)

end AFStability
