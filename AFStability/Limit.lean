import AFPart2.FixedBlocks

/-! A quantitative version of the fixed-facet compactness argument. The
approximating errors may have a nonzero limiting upper bound. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem limit_error_subseq (W : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X) (μj : ℕ → FiniteMeasure X)
    (hm : Tendsto μj atTop (𝓝 μ)) (f : C(X, ℝ)) (fj : ℕ → C(X, ℝ)) (hf : Tendsto fj atTop (𝓝 f)) (r : ℕ → W)
    (faithful : ∀ w : W, (∀ x ∈ (μ : Measure X).support, (w : C(X, ℝ)) x = 0) → w = 0)
    (d : ℕ → ℝ) {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    (herr : ∀ j, absIntegral (μj j) (fj j - (r j : C(X, ℝ))) ≤ d j) :
    ∃ (w : W) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (r ∘ φ) atTop (𝓝 w) ∧
      absIntegral μ (f - (w : C(X, ℝ))) ≤ D := by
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
  have hfun : Tendsto (fun j => a (φ j) • fj (φ j) - (v (φ j) : C(X, ℝ))) atTop
      (𝓝 (b • f - (w : C(X, ℝ)))) :=
    (hb.smul (hf.comp hφ.tendsto_atTop)).sub (continuous_subtype_val.continuousAt.tendsto.comp hw)
  have hme := tendsto_absIntegral (hm.comp hφ.tendsto_atTop) hfun
  have hscaled : absIntegral μ (b • f - (w : C(X, ℝ))) ≤ b * D := by
    apply le_of_tendsto_of_tendsto' hme (hb.mul (hd.comp hφ.tendsto_atTop))
    intro j
    change absIntegral _ (a (φ j) • fj (φ j) - a (φ j) • (r (φ j) : C(X, ℝ))) ≤ a (φ j) * d (φ j)
    rw [← smul_sub, absIntegral_smul, abs_of_pos (ha _)]
    exact mul_le_mul_of_nonneg_left (herr _) (ha _).le
  have hbpos : 0 < b := by
    refine lt_of_le_of_ne hbwm.1.1 ?_
    intro h
    have hz : absIntegral μ ((0 : ℝ) • f - (w : C(X, ℝ))) = 0 :=
      le_antisymm (by simpa only [←h,zero_mul] using hscaled) (absIntegral_nonneg _ _)
    have hwz := faithful w (by
      have hh := eq_zero_on_support_of_absIntegral_eq_zero μ _ hz
      simpa using hh)
    simp [←h, hwz] at hbw
  have hw' : Tendsto (r ∘ φ) atTop (𝓝 (b⁻¹ • w)) := by
    apply ((hb.inv₀ hbpos.ne').smul hw).congr
    intro j
    change (a (φ j))⁻¹ • (a (φ j) • r (φ j)) = _
    rw [inv_smul_smul₀ (ha _).ne']
    rfl
  refine ⟨b⁻¹ • w, φ, hφ, hw', ?_⟩
  have hid : b • f - (w : C(X, ℝ)) = b • (f - b⁻¹ • (w : C(X, ℝ))) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hbpos.ne', one_smul]
  rw [hid, absIntegral_smul, abs_of_pos hbpos] at hscaled
  exact le_of_mul_le_mul_left hscaled hbpos

theorem limit_error (W : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ W]
    (μ : FiniteMeasure X) (μj : ℕ → FiniteMeasure X)
    (hm : Tendsto μj atTop (𝓝 μ)) (f : C(X, ℝ)) (r : ℕ → W)
    (faithful : ∀ w : W, (∀ x ∈ (μ : Measure X).support, (w : C(X, ℝ)) x = 0) → w = 0)
    (d : ℕ → ℝ) {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    (herr : ∀ j, absIntegral (μj j) (f - (r j : C(X, ℝ))) ≤ d j) :
    ∃ w : W, absIntegral μ (f - (w : C(X, ℝ))) ≤ D := by
  obtain ⟨w,_,_,_,hw⟩ := limit_error_subseq W μ μj hm f (fun _ => f) tendsto_const_nhds
    r faithful d hd herr
  exact ⟨w,hw⟩

variable {k : ℕ}

/-- The fixed maximal blocks supply a single finite-dimensional space of
traces. Weak convergence then transfers a quantitative bound to the ball. -/
theorem limit_fixed_blocks {C : Refs k} (μ : Area (k+2)) (S : FixedBlockSpace C μ)
    (Cs : ℕ → Refs k) (ν : ℕ → Area (k+2)) (hν : ∀ j, IsArea (Cs j) (ball _) (ν j))
    (hb : ∀ j, sameBlocks C (Cs j)) (hw : Tendsto ν atTop (𝓝 μ))
    (f : Virtual (k+2)) (r : ℕ → Sph k) (he : ∀ j, exactExpression C (r j))
    (d : ℕ → ℝ) {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    (herr : ∀ j, l1 (ν j) (eval f - r j) ≤ d j) :
    ∃ v, exactExpression C v ∧ l1 μ (eval f - v) ≤ D := by
  letI := S.finite
  choose w hw' using fun j => S.interpolate (Cs j) (ν j) (hb j) (hν j) (r j) (he j)
  let F : C(Dir (k+2), ℝ) := ⟨eval f, continuous_eval f⟩
  have heq (j : ℕ) : l1 (ν j) (eval f - r j) = absIntegral (ν j) (F - (w j).val) := by
    apply integral_congr_ae
    filter_upwards [(ν j : Measure (Dir (k+2))).support_mem_ae] with u hu
    change |eval f u - r j u| = |eval f u - (w j).val u|
    rw [hw' j hu]
  obtain ⟨v,hv⟩ := limit_error S.space μ ν hw F w S.faithful d hd (fun j => heq j ▸ herr j)
  exact ⟨v.val,S.expression v,hv⟩

end AFStability
