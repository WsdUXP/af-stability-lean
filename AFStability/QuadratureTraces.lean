import AFStability.QuadratureMeasure
import AFStability.QuadratureExpectation

/-! Trace coercivity after a single deterministic finite replacement. -/
noncomputable section
open MeasureTheory Set Topology
open scoped BigOperators
namespace AFStability.Quadrature
open AFPart2.Replacement
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [HereditarilyLindelofSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mixture_probability {Y : Type*} (q : AtomicRule Y) (ν : Y → Measure X)
    (hν : ∀ y, IsProbabilityMeasure (ν y)) : IsProbabilityMeasure (mixture q ν) := by
  constructor
  simp only [mixture,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    fun y => (hν y).measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (q.positive i).le),q.sum_one]
  simp

private theorem integralMix {η : C(X,E)} {b : E} (q : AtomicRule (MomentRule η b))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ψ : C(X,F)) :
    ∫ x, ψ x ∂mixture q (fun r => r.val.toMeasure) = q.eval (fun r => r.val.eval ψ) := by
  rw [mixture_integral q _ (fun r => by letI := r.val.probability; infer_instance)]
  simp_rw [Rule.integral]

/-- Finite measure form of the critical-traces lemma with normalized mass.
The geometric inputs are polytopal trace coercivity at each sample and the
nonnegativity of the primitive quadratic deficit, represented as an intrinsic moment. -/
theorem criticalTraces {Z : Type*} (μ : ProbabilityMeasure X) (η : C(X,E))
    (trace : Z → ℝ) (D : Z → C(X,ℝ)) (ht : ∀ z, 0 ≤ trace z)
    (hn : ∀ (r : MomentRule η (∫ x, η x ∂(μ : Measure X))) z, 0 ≤ r.1.eval (D z))
    (pointwise : ∀ r : MomentRule η (∫ x, η x ∂(μ : Measure X)), ∃ l : ℕ,
      ∀ z, trace z ≤ l * r.1.eval (D z)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (f : Fin m → C(X,ℝ)),
      ∃ ν : ProbabilityMeasure X, (ν : Measure X).support.Finite ∧
        (∫ x, η x ∂(ν : Measure X)) = ∫ x, η x ∂(μ : Measure X) ∧
        (∀ i, (∫ x, f i x ∂(ν : Measure X)) = ∫ x, f i x ∂(μ : Measure X)) ∧
        ∀ z, trace z ≤ K * ∫ x, D z x ∂(ν : Measure X) := by
  classical
  let b := ∫ x, η x ∂(μ : Measure X)
  let Y := MomentRule η b
  let νr (r : Y) := r.val.toMeasure
  have prob (r : Y) : IsProbabilityMeasure (νr r) := r.val.probability
  letI (r : Y) := prob r
  obtain ⟨P,hP⟩ := barycentricQuadrature μ η
  obtain ⟨K,hK,hs⟩ := criticalTraceSelection P trace (fun z => sampleEval η b (D z))
    (fun z r => hn r z) ht pointwise
  refine ⟨K,hK,fun m f => ?_⟩
  let Φ : C(Y,Fin m → ℝ) := ⟨fun r i => r.val.eval (f i),
    continuous_pi (fun i => (sampleEval η b (f i)).continuous)⟩
  obtain ⟨q,hq,hT⟩ := hs Φ
  let ν : ProbabilityMeasure X := ⟨mixture q νr, mixture_probability q νr prob⟩
  refine ⟨ν, mixture_finite_support q νr (fun r => (finite_range r.val.2.2).subset r.val.support_nodes), ?_,?_,?_⟩
  · change (∫ x, η x ∂mixture q νr) = b
    rw [integralMix q η]
    change (∑ i, q.weight i • (q.point i).val.eval η) = b
    simp only [fun i => (q.point i).property,← Finset.sum_smul,q.sum_one,one_smul]
    rfl
  · intro i
    change (∫ x, f i x ∂mixture q νr) = _
    rw [integralMix q (f i)]
    have eq := congrArg (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) hq
    have hI : Integrable (fun r => Φ r) (P : Measure _) :=
      Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).integral_comp_comm hI] at eq
    have he := hP (f i)
    simp_rw [Rule.integral] at he
    exact (by simpa [AtomicRule.eval,Φ,Finset.sum_apply] using eq : _ = _).trans he
  · intro z
    change trace z ≤ K * ∫ x, D z x ∂mixture q νr
    rw [integralMix q (D z)]
    exact hT z

end AFStability.Quadrature
