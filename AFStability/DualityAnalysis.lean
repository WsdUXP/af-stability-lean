import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Best approximation by finite-dimensional subspaces in L¹, and
positive-measure perturbations representing its norming functional. -/
noncomputable section
open Set MeasureTheory
namespace AFStability
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem finiteDimensional_norming_pair (W : Submodule ℝ V) [FiniteDimensional ℝ W] (x : V) :
    ∃ w ∈ W, ∃ F : V →ₗ[ℝ] ℝ, (∀ v, |F v| ≤ ‖v‖) ∧ (∀ v ∈ W, F v = 0) ∧ F x = ‖x-w‖ := by
  let S := Metric.closedBall (0 : W) (2*‖x‖)
  have hz : (0 : W) ∈ S := Metric.mem_closedBall_self (by positivity)
  have hcont : Continuous fun y : W => ‖x - (y : V)‖ := (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0 : W) (2*‖x‖)).exists_isMinOn ⟨0,hz⟩ hcont.continuousOn
  have hmin (z : W) : ‖x-(w:V)‖ ≤ ‖x-(z:V)‖ := by
    by_cases h : z ∈ S
    · exact hw h
    · have hnorm : 2*‖x‖ < ‖(z:V)‖ := by simpa [S,Metric.mem_closedBall,dist_zero_right] using h
      have hw0 : ‖x-(w:V)‖ ≤ ‖x‖ := by simpa using hw hz
      have htri := norm_add_le (-(x - (z:V))) x
      rw [show -(x - (z:V)) + x = z by abel,norm_neg] at htri
      linarith
  have he : ‖W.mkQ x‖ = ‖x-(w:V)‖ := by
    change ‖(QuotientAddGroup.mk x : V ⧸ W.toAddSubgroup)‖ = _
    rw [QuotientAddGroup.norm_mk]
    apply le_antisymm
    · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) (s := (W : Set V)) w.property
    · apply (Metric.le_infDist ⟨0,W.zero_mem⟩).mpr
      intro y hy
      simpa [dist_eq_norm] using hmin ⟨y,hy⟩
  obtain ⟨G,hG,hx⟩ := exists_dual_vector'' ℝ (W.mkQ x)
  refine ⟨w,w.property,G.toLinearMap.comp W.mkQ,?_,?_,?_⟩
  · intro y
    change |G (W.mkQ y)| ≤ ‖y‖
    calc
      _ = ‖G (W.mkQ y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖G‖ * ‖W.mkQ y‖ := G.le_opNorm _
      _ ≤ 1 * ‖W.mkQ y‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
      _ ≤ ‖y‖ := by rw [one_mul]; exact Submodule.Quotient.norm_mk_le W y
  · intro y hy
    change G (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]
  · exact hx.trans (by simpa using he)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def moment (μ : FiniteMeasure X) (f : C(X,ℝ)) : ℝ := ∫ x, f x ∂(μ : Measure X)

theorem moment_integrable (μ : FiniteMeasure X) (f : C(X,ℝ)) : Integrable f (μ : Measure X) :=
  integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)

def momentLinear (μ : FiniteMeasure X) : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun := moment μ
  map_add' f g := integral_add (moment_integrable μ f) (moment_integrable μ g)
  map_smul' t _ := integral_const_mul t _

def absTrace (f : C(X,ℝ)) : C(X,ℝ) := ⟨fun x => |f x|,f.continuous.abs⟩

theorem norm_continuous_toL1 (μ : FiniteMeasure X) (f : C(X,ℝ)) :
    ‖ContinuousMap.toLp 1 (μ : Measure X) ℝ f‖ = moment μ (absTrace f) := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℝ) (μ:Measure X) f] with x hx
  change ‖_‖ = |f x|
  rw [hx,Real.norm_eq_abs]

/-- L¹ best approximation by linear tests. The functional vanishes on the
given finite-dimensional family, including when its tests are dependent. -/
theorem l1_norming_pair (μ : FiniteMeasure X) (L : E →ₗ[ℝ] C(X,ℝ)) (ψ : C(X,ℝ)) :
    ∃ s : E, ∃ F : C(X,ℝ) →ₗ[ℝ] ℝ, (∀ f, |F f| ≤ moment μ (absTrace f)) ∧
      (∀ v, F (L v) = 0) ∧ F ψ = moment μ (absTrace (ψ-L s)) := by
  let J := (ContinuousMap.toLp (E:=ℝ) 1 (μ:Measure X) ℝ).toLinearMap
  let T := J.comp L
  obtain ⟨w,⟨s,rfl⟩,F,hn,hz,hψ⟩ := finiteDimensional_norming_pair T.range (J ψ)
  refine ⟨s,F.comp J,fun f => (hn _).trans_eq (norm_continuous_toL1 μ f),?_,?_⟩
  · intro v
    exact hz (T v) ⟨v,rfl⟩
  · change F (J ψ) = _
    rw [hψ,←norm_continuous_toL1 μ (ψ-L s),map_sub]
    rfl

/-- Riesz realization on a compact space for a functional on all continuous tests. -/
theorem exists_measure_of_positive (F : C(X,ℝ) →ₗ[ℝ] ℝ) (hp : ∀ f, 0 ≤ f → 0 ≤ F f) :
    ∃ μ : FiniteMeasure X, ∀ f, moment μ f = F f := by
  let U : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] C(X,ℝ) :=
    { toFun := fun f => f.toContinuousMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let P := PositiveLinearMap.mk₀ (F.comp U) (fun f hf => hp _ hf)
  refine ⟨⟨RealRMK.rieszMeasure P, inferInstance⟩,?_⟩
  intro f
  exact RealRMK.integral_rieszMeasure P ⟨f, HasCompactSupport.of_compactSpace _⟩

/-- The two Riesz measures of μ±F; their moments add to twice the
original measure's moments and all centered tests remain centered. -/
theorem positive_perturbations (μ : FiniteMeasure X) (F : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ f, |F f| ≤ moment μ (absTrace f)) :
    ∃ νp νm : FiniteMeasure X, ∀ f, moment νp f = moment μ f + F f ∧
      moment νm f = moment μ f - F f := by
  have hb (f : C(X,ℝ)) (hf : 0 ≤ f) : |F f| ≤ moment μ f := by
    simpa [show absTrace f = f by ext x; exact abs_of_nonneg (hf x)] using hF f
  obtain ⟨νp,hp⟩ := exists_measure_of_positive (momentLinear μ + F) (by
    intro f hf; change 0 ≤ moment μ f + F f; linarith [(abs_le.mp (hb f hf)).1])
  obtain ⟨νm,hm⟩ := exists_measure_of_positive (momentLinear μ - F) (by
    intro f hf; change 0 ≤ moment μ f - F f; linarith [(abs_le.mp (hb f hf)).2])
  exact ⟨νp,νm,fun f => ⟨hp f,hm f⟩⟩

end AFStability
