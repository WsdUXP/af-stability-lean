import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The analytic compactness step of Part II, Section 5, for actual weakly
converging finite Borel measures and continuous real functions on a compact
space. The geometric construction of the fixed space and its faithfulness
on the limiting support are inputs to the compactness theorem. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace AFPart2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The moving L¹ seminorm used in Section 5. -/
def absIntegral (μ : FiniteMeasure X) (g : C(X, ℝ)) : ℝ :=
  ∫ x, |g x| ∂(μ : Measure X)

private theorem integrable_abs (μ : FiniteMeasure X) (g : C(X, ℝ)) :
    Integrable (fun x => |g x|) (μ : Measure X) :=
  g.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace X] [BorelSpace X] in
theorem absIntegral_nonneg (μ : FiniteMeasure X) (g : C(X, ℝ)) : 0 ≤ absIntegral μ g :=
  integral_nonneg (fun _ => abs_nonneg _)

omit [CompactSpace X] [BorelSpace X] in
theorem absIntegral_smul (μ : FiniteMeasure X) (a : ℝ) (g : C(X, ℝ)) :
    absIntegral μ (a • g) = |a| * absIntegral μ g := by
  simp [absIntegral, abs_mul, smul_eq_mul, integral_const_mul]

/-- Zero integral forces pointwise vanishing on the topological support. -/
theorem eq_zero_on_support_of_absIntegral_eq_zero (μ : FiniteMeasure X) (g : C(X, ℝ))
    (hz : absIntegral μ g = 0) : ∀ x ∈ (μ : Measure X).support, g x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (g x)) (integrable_abs μ g)).mp hz
  have he : ∀ᵐ x ∂(μ : Measure X), g x = 0 := by
    filter_upwards [hae] with x hx
    exact abs_eq_zero.mp hx
  exact (μ : Measure X).support_subset_of_isClosed (isClosed_eq g.continuous continuous_const) he

/-- Uniform changes in the integrand cost at most the mass times the sup norm. -/
theorem absIntegral_sub_le (μ : FiniteMeasure X) (g h : C(X, ℝ)) :
    absIntegral μ g - absIntegral μ h ≤
      ‖g - h‖ * (∫ _ : X, (1 : ℝ) ∂(μ : Measure X)) := by
  rw [absIntegral, absIntegral, ← integral_sub (integrable_abs μ g) (integrable_abs μ h)]
  have hle (x : X) : |g x| - |h x| ≤ ‖g - h‖ := by
    calc
      |g x| - |h x| ≤ |g x - h x| := by
        have htri := abs_add_le (g x - h x) (h x)
        simp only [sub_add_cancel] at htri
        linarith
      _ ≤ ‖g - h‖ := (g - h).norm_coe_le_norm x
  calc
    _ ≤ ∫ _ : X, ‖g - h‖ ∂(μ : Measure X) :=
      integral_mono ((integrable_abs μ g).sub (integrable_abs μ h)) (integrable_const _) hle
    _ = _ := by simp [integral_const, mul_comm]

/-- The absolute integral converges when both the function (in sup norm)
and the finite measure (weakly) vary. -/
theorem tendsto_absIntegral {ι : Type*} {l : Filter ι} {μ : FiniteMeasure X} {μj : ι → FiniteMeasure X}
    {g : C(X, ℝ)} {gj : ι → C(X, ℝ)}
    (hm : Tendsto μj l (𝓝 μ)) (hg : Tendsto gj l (𝓝 g)) :
    Tendsto (fun j => absIntegral (μj j) (gj j)) l (𝓝 (absIntegral μ g)) := by
  have hw : Tendsto (fun j => absIntegral (μj j) g) l (𝓝 (absIntegral μ g)) :=
    (FiniteMeasure.continuous_integral_continuousMap (⟨_, g.continuous.abs⟩ : C(X, ℝ))).continuousAt.tendsto.comp hm
  have hm1 : Tendsto (fun j => ∫ _ : X, (1 : ℝ) ∂(μj j : Measure X)) l
      (𝓝 (∫ _ : X, (1 : ℝ) ∂(μ : Measure X))) :=
    (FiniteMeasure.continuous_integral_continuousMap (1 : C(X, ℝ))).continuousAt.tendsto.comp hm
  have hn : Tendsto (fun j => ‖gj j - g‖) l (𝓝 0) := by
    simpa using (hg.sub (tendsto_const_nhds (x := g))).norm
  have he := hn.mul hm1
  simp only [zero_mul] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hw.sub he)
    (by simpa only [add_zero] using hw.add he)
  · intro j
    have := absIntegral_sub_le (μj j) g (gj j)
    rw [norm_sub_rev] at this
    linarith
  · intro j
    linarith [absIntegral_sub_le (μj j) (gj j) g]

/-- Analytic conclusion of Proposition `compact-representations`. The space
`W` contains the adjusted critical-block representations. Its support
faithfulness is the geometric claim in the manuscript. -/
theorem compact_representations (W : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X) (μj : ℕ → FiniteMeasure X)
    (hm : Tendsto μj atTop (𝓝 μ)) (f : C(X, ℝ)) (r : ℕ → W)
    (faithful : ∀ w : W, (∀ x ∈ (μ : Measure X).support, (w : C(X, ℝ)) x = 0) → w = 0)
    (herr : Tendsto (fun j => absIntegral (μj j) (f - (r j : C(X, ℝ)))) atTop (𝓝 0)) :
    ∃ w : W, ∀ x ∈ (μ : Measure X).support, f x = (w : C(X, ℝ)) x := by
  -- Compactify the coefficients. The identity a + ‖w‖ = 1 prevents the
  -- normalized limit from vanishing and dispenses with uniform norm equivalence.
  let a (j : ℕ) : ℝ := (1 + ‖r j‖)⁻¹
  let v (j : ℕ) : W := a j • r j
  have ha (j : ℕ) : 0 < a j := inv_pos.mpr (by linarith [norm_nonneg (r j)])
  have hv (j : ℕ) : a j + ‖v j‖ = 1 := by
    rw [show ‖v j‖ = a j * ‖r j‖ by simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (ha j)]]
    dsimp [a]
    field_simp [ne_of_gt (show 0 < 1 + ‖r j‖ by linarith [norm_nonneg (r j)])]
  have ha1 (j : ℕ) : a j ≤ 1 := by linarith [hv j, norm_nonneg (v j)]
  have hv1 (j : ℕ) : ‖v j‖ ≤ 1 := by linarith [hv j, ha j]
  have hmem (j : ℕ) : (a j, v j) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : W) 1 := by
    exact ⟨⟨(ha j).le, ha1 j⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hv1 j⟩
  obtain ⟨⟨b, w⟩, hbwm, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : W) 1)).tendsto_subseq hmem
  have hb : Tendsto (a ∘ φ) atTop (𝓝 b) := hlim.fst_nhds
  have hw : Tendsto (v ∘ φ) atTop (𝓝 w) := hlim.snd_nhds
  have hbw : b + ‖w‖ = 1 := by
    apply tendsto_nhds_unique (hb.add hw.norm)
    exact tendsto_const_nhds.congr (fun j => (hv (φ j)).symm)
  have hfun : Tendsto (fun j => a (φ j) • f - (v (φ j) : C(X, ℝ))) atTop
      (𝓝 (b • f - (w : C(X, ℝ)))) :=
    (hb.smul (tendsto_const_nhds (x := f))).sub (continuous_subtype_val.continuousAt.tendsto.comp hw)
  have hme := tendsto_absIntegral (hm.comp hφ.tendsto_atTop) hfun
  have hzero : Tendsto (fun j => absIntegral (μj (φ j))
      (a (φ j) • f - (v (φ j) : C(X, ℝ)))) atTop (𝓝 0) := by
    have hz := hb.mul (herr.comp hφ.tendsto_atTop)
    simp only [mul_zero] at hz
    apply hz.congr
    intro j
    change a (φ j) * _ = absIntegral _ (a (φ j) • f - a (φ j) • (r (φ j) : C(X, ℝ)))
    rw [← smul_sub, absIntegral_smul, abs_of_pos (ha _)]
    rfl
  have hs := eq_zero_on_support_of_absIntegral_eq_zero μ _ (tendsto_nhds_unique hme hzero)
  have hbne : b ≠ 0 := by
    intro hz
    have hwz : w = 0 := faithful w (by simpa [hz] using hs)
    simp [hz, hwz] at hbw
  refine ⟨b⁻¹ • w, ?_⟩
  intro x hx
  have hh := hs x hx
  change b * f x - (w : C(X, ℝ)) x = 0 at hh
  change f x = b⁻¹ * (w : C(X, ℝ)) x
  rw [← sub_eq_zero.mp hh, inv_mul_cancel_left₀ hbne]
/-- The manuscript's uniform lower norm estimate on the entire finite-dimensional
space. Both the lower bound and its neighbourhood of validity are independent
of the function. The norm here is the ordinary uniform norm on the compact
domain. -/
theorem uniform_absIntegral_lower (W : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X)
    (faithful : ∀ w : W, (∀ x ∈ (μ : Measure X).support, (w : C(X, ℝ)) x = 0) → w = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝 μ, ∀ w : W, c * ‖w‖ ≤ absIntegral ν w := by
  have hc : Continuous (fun z : FiniteMeasure X × W => absIntegral z.1 z.2.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact tendsto_absIntegral continuous_fst.continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  let S := Metric.sphere (0 : W) 1
  have hK : IsCompact S := isCompact_sphere _ _
  have hs (w : W) (hw : w ∈ S) : ‖w‖ = 1 := by simpa [S, Metric.mem_sphere] using hw
  have normed (w : W) (hw : w ≠ 0) : (‖w‖⁻¹ • w : W) ∈ S := by
    simp [S, norm_smul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show (w : C(X, ℝ)) ≠ 0 from
      fun he => hw (Subtype.ext he)))
  by_cases hS : S.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hS
      ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn :
        ContinuousOn (fun w : W => absIntegral μ w.val) S)
    have hp : 0 < absIntegral μ w₀ := by
      apply lt_of_le_of_ne (absIntegral_nonneg _ _)
      intro he
      have hz := faithful w₀ (eq_zero_on_support_of_absIntegral_eq_zero _ _ he.symm)
      simpa [hz] using hs w₀ hw₀
    refine ⟨absIntegral μ w₀ / 2, by linarith, ?_⟩
    have hu : ∀ᶠ ν in 𝓝 μ, ∀ w ∈ S, absIntegral μ w₀ / 2 < absIntegral ν (w : C(X, ℝ)) := by
      apply hK.eventually_forall_of_forall_eventually
      intro w hw
      apply hc.continuousAt.eventually_const_lt
      have hl := hmin hw
      dsimp at hl ⊢
      linarith
    filter_upwards [hu] with ν hν w
    by_cases hz : w = 0
    · simpa [hz] using absIntegral_nonneg ν (0 : C(X, ℝ))
    have hi := (hν _ (normed w hz)).le
    change _ ≤ absIntegral ν (‖w‖⁻¹ • (w : C(X, ℝ))) at hi
    rw [absIntegral_smul, abs_inv, abs_of_nonneg (norm_nonneg w)] at hi
    have hmul := mul_le_mul_of_nonneg_right hi (norm_nonneg w)
    have hiw : ‖w‖⁻¹ * ‖w‖ = 1 := inv_mul_cancel₀ (show ‖w‖ ≠ 0 from (norm_pos_iff.mpr hz).ne')
    rwa [mul_right_comm _ (absIntegral ν (w : C(X, ℝ))), hiw, one_mul] at hmul
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro ν w
    by_cases hz : w = 0
    · simpa [hz] using absIntegral_nonneg ν (0 : C(X, ℝ))
    exact (hS ⟨_, normed w hz⟩).elim

/-- Two-sided uniform norm equivalence in a weak neighbourhood of the
limiting measure. In particular this holds eventually along any weakly
convergent sequence of finite measures. -/
theorem uniform_absIntegral_equivalence (W : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X)
    (faithful : ∀ w : W, (∀ x ∈ (μ : Measure X).support, (w : C(X, ℝ)) x = 0) → w = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ ν in 𝓝 μ, ∀ w : W,
      c * ‖w‖ ≤ absIntegral ν w ∧ absIntegral ν w ≤ C * ‖w‖ := by
  let mass (ν : FiniteMeasure X) : ℝ := ∫ _ : X, (1 : ℝ) ∂(ν : Measure X)
  have hm : Continuous mass := FiniteMeasure.continuous_integral_continuousMap (1 : C(X, ℝ))
  have hnonneg : 0 ≤ mass μ := integral_nonneg (fun _ => zero_le_one)
  obtain ⟨c, hc, hlower⟩ := uniform_absIntegral_lower W μ faithful
  refine ⟨c, mass μ + 1, hc, by linarith, ?_⟩
  have hu : ∀ᶠ ν in 𝓝 μ, mass ν < mass μ + 1 :=
    hm.continuousAt.eventually_lt_const (lt_add_one _)
  filter_upwards [hlower, hu] with ν hlow hmass w
  refine ⟨hlow w, ?_⟩
  have hi := absIntegral_sub_le ν (w : C(X, ℝ)) 0
  have hz : absIntegral ν (0 : C(X, ℝ)) = 0 := by simp [absIntegral]
  rw [hz, sub_zero, sub_zero, mul_comm] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hmass.le (norm_nonneg w))

end AFPart2
