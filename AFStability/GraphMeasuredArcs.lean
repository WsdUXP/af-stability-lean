import AFStability.GraphPairing

/-! Identification of the true ball mixed-area measure with weighted
spherical arclength from ordinary polytopal normal-fan refinements. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2.Geometry Filter Set MeasureTheory
variable {k n : ℕ} {E : Type*} [Fintype E]

def unitArc (A : Directions n E) (e : E) (s : ℝ) : Dir n :=
  ⟨A.arc e s, by simpa using circle_norm _ _ (A.unitStart e) (A.unitTangent e) (A.orthogonal e) s⟩

omit [Fintype E] in
theorem continuous_unitArc (A : Directions n E) (e : E) : Continuous (A.unitArc e) := by
  apply Continuous.subtype_mk
  unfold arc circle
  fun_prop

variable (A : Directions (k+2) E)

def arcMeasure : Measure (Dir (k+2)) :=
  ∑ e, ENNReal.ofReal (A.weight e / (k+1:ℝ)) •
    Measure.map (A.unitArc e) (volume.restrict (Ioc 0 (A.len e)))

theorem finite_arcMeasure : IsFiniteMeasure A.arcMeasure := by
  apply (isFiniteMeasure_iff _).mpr
  unfold arcMeasure
  simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (A.continuous_unitArc _).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

omit [Fintype E] in
private theorem pair_ball (X : Body (k+2)) (e : E) : (∫ t in (0:ℝ)..A.len e,
    A.integrand (atom (ball _)) X e t) = ∫ s in (0:ℝ)..A.len e, supportFn X (A.unitArc e s) := by
  have he : (fun s => homogeneousEval (atom (ball _)) (A.arc e s)) = fun _ => (1:ℝ) := by
    funext s
    exact (homogeneousEval_dir _ (A.unitArc e s)).trans (by simp)
  unfold integrand
  simp only [he,deriv_const,zero_mul,sub_zero]
  apply intervalIntegral.integral_congr
  intro t _
  change homogeneousEval (atom (ball _)) (A.arc e t) * homogeneousSupport X _ = _
  rw [congrFun he t,one_mul]
  rfl

/-- Equality as Borel measures; it applies to every test integrand.
The geometric hypothesis is solely a refinement of polytopal normal fans. -/
theorem ball_area_eq (D : Refs k) (realized : A.PolyhedralRefinements D)
    (areas : ∀ Y : Body (k+2), ∃ μ, IsArea D Y μ) (positive : ∀ e, 0 ≤ A.weight e)
    (μ : Area (k+2)) (ballArea : IsArea D (ball _) μ) :
    (μ : Measure (Dir (k+2))) = A.arcMeasure := by
  let ν : Area (k+2) := ⟨A.arcMeasure,A.finite_arcMeasure⟩
  suffices μ = ν from congrArg FiniteMeasure.toMeasure this
  apply eq_of_supportFn_integrals
  intro X
  have H := A.pairing_body D realized areas (atom (ball _)) X
  simp only [form_atom,pairing,A.pair_ball] at H
  rw [mv_symm D (ball _) X] at H
  have ar := ballArea X
  push_cast at ar
  change _ = ∫ u, supportFn X u ∂A.arcMeasure
  rw [ar,arcMeasure,integral_finset_sum_measure]
  · simp only [integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg (positive _) (by positivity : 0 ≤ (k+1:ℝ))),smul_eq_mul]
    have he (e : E) :
        (∫ u, supportFn X u ∂Measure.map (A.unitArc e) (volume.restrict (Ioc 0 (A.len e)))) =
        ∫ s in (0:ℝ)..A.len e, supportFn X (A.unitArc e s) := by
      rw [integral_map (A.continuous_unitArc e).aemeasurable (continuous_supportFn X).aestronglyMeasurable,
        intervalIntegral.integral_of_le (A.lengthPos e).le]
    simp_rw [he]
    apply (mul_left_cancel₀ (by positivity : (k+1:ℝ) ≠ 0))
    rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  · intro e _
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply ((integrable_map_measure (continuous_supportFn X).aestronglyMeasurable (A.continuous_unitArc e).aemeasurable)).mpr
    exact (((continuous_supportFn X).comp (A.continuous_unitArc e)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

end AFStability.Graph.Directions
