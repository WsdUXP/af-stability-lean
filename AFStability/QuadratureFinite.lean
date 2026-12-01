import AFStability.QuadratureTraces

/-! Compact parameterization by actual finite measures, including their masses. -/
noncomputable section
open MeasureTheory Set Topology Filter
namespace AFStability.Quadrature
open AFPart2.Replacement
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The area measure represented by a rule after undoing mass normalization. -/
def ruleMeasure {N : ℕ} (m : NNReal) (r : Rule X N) : FiniteMeasure X :=
  m • ⟨r.toMeasure, by letI := r.probability; infer_instance⟩

theorem integral_ruleMeasure {N : ℕ} (m : NNReal) (r : Rule X N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : C(X,F)) :
    ∫ x, f x ∂(ruleMeasure m r : Measure X) = (m:ℝ) • r.eval f := by
  rw [ruleMeasure,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
  change m • (∫ x, f x ∂r.toMeasure) = _
  rw [r.integral]
  rfl

theorem continuous_ruleMeasure {N : ℕ} (m : NNReal) :
    Continuous (ruleMeasure (X := X) (N := N) m) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  change Tendsto (fun r' : Rule X N => ∫ x, g.toContinuousMap x ∂(ruleMeasure m r' : Measure X)) _ (𝓝 (∫ x, g.toContinuousMap x ∂(ruleMeasure m r : Measure X)))
  simp_rw [integral_ruleMeasure]
  exact ((continuous_const (y := (m:ℝ))).mul (Rule.continuous_eval g.toContinuousMap)).continuousAt.tendsto

theorem support_ruleMeasure {N : ℕ} (m : NNReal) (r : Rule X N) :
    (ruleMeasure m r : Measure X).support ⊆ range r.2.2 := by
  rw [ruleMeasure,FiniteMeasure.toMeasure_smul]
  exact (Measure.AbsolutelyContinuous.rfl.smul_left _).support_mono.trans r.support_nodes

theorem mass_ruleMeasure {N : ℕ} (m : NNReal) (r : Rule X N) :
    (ruleMeasure m r : Measure X) univ = m := by
  haveI := r.probability
  change ((m:ENNReal) • r.toMeasure) univ = _
  rw [Measure.smul_apply,measure_univ]
  exact mul_one _

/-- Selection for arbitrary finite input mass. Each additional list of tests
has its own selected atomic area measure, with one constant for all lists. -/
theorem finiteCriticalTraces [Nonempty X] [HereditarilyLindelofSpace X]
    {Z : Type*} (μ : FiniteMeasure X) (η : C(X,E)) (trace : Z → ℝ) (D : Z → C(X,ℝ))
    (ht : ∀ z, 0 ≤ trace z)
    (hn : ∀ (r : MomentRule η (∫ x, η x ∂(μ.normalize : Measure X))) z,
      0 ≤ ∫ x, D z x ∂(ruleMeasure μ.mass r.val : Measure X))
    (pointwise : ∀ r : MomentRule η (∫ x, η x ∂(μ.normalize : Measure X)), ∃ l : ℕ,
      ∀ z, trace z ≤ l * ∫ x, D z x ∂(ruleMeasure μ.mass r.val : Measure X)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (f : Fin m → C(X,ℝ)),
      ∃ ν : FiniteMeasure X, (ν : Measure X).support.Finite ∧ ν.mass = μ.mass ∧
        (∫ x, η x ∂(ν : Measure X)) = ∫ x, η x ∂(μ : Measure X) ∧
        (∀ i, (∫ x, f i x ∂(ν : Measure X)) = ∫ x, f i x ∂(μ : Measure X)) ∧
        ∀ z, trace z ≤ K * ∫ x, D z x ∂(ν : Measure X) := by
  let D' (z : Z) := (μ.mass : ℝ) • D z
  have ev {N : ℕ} (r : Rule X N) (z : Z) :
      r.eval (D' z) = ∫ x, D z x ∂(ruleMeasure μ.mass r : Measure X) := by
    rw [integral_ruleMeasure]
    simp [D',Rule.eval,Finset.mul_sum,mul_left_comm]
  obtain ⟨K,hK,hs⟩ := criticalTraces μ.normalize η trace D' ht
    (fun r z => (ev _ _).symm ▸ hn r z) (fun r => by
      obtain ⟨l,h⟩ := pointwise r
      exact ⟨l,fun z => (ev r.val z).symm ▸ h z⟩)
  refine ⟨K,hK,fun m f => ?_⟩
  obtain ⟨ρ,hfin,hη,hf,hT⟩ := hs m f
  let ν := μ.mass • ρ.toFiniteMeasure
  have rescale := μ.self_eq_mass_smul_normalize
  have hν (g : C(X,ℝ)) : (∫ x, g x ∂(ν : Measure X)) = (μ.mass:ℝ) * ∫ x, g x ∂(ρ : Measure X) := by
    exact integral_smul_nnreal_measure _ _
  refine ⟨ν,hfin.subset ((Measure.AbsolutelyContinuous.rfl.smul_left _).support_mono),?_,?_,?_,?_⟩
  · change (μ.mass • ρ.toFiniteMeasure).mass = μ.mass
    apply NNReal.eq
    change (((μ.mass:ENNReal) • (ρ : Measure X)) univ).toReal = _
    rw [Measure.smul_apply,measure_univ]
    change ((μ.mass:ENNReal) * 1).toReal = _
    rw [mul_one]
    rfl
  · change (∫ x, η x ∂((μ.mass:ENNReal) • (ρ : Measure X))) = _
    rw [integral_smul_measure,hη]
    exact (integral_smul_nnreal_measure _ _).symm.trans
      (congrArg (fun m : Measure X => ∫ x, η x ∂m) (congrArg FiniteMeasure.toMeasure rescale.symm))
  · intro i
    rw [hν,hf]
    calc
      _ = ∫ x, f i x ∂((μ.mass:ENNReal) • (μ.normalize : Measure X)) := (integral_smul_nnreal_measure _ _).symm
      _ = _ := congrArg (fun m : Measure X => ∫ x, f i x ∂m)
        (congrArg FiniteMeasure.toMeasure rescale.symm)
  · intro z
    have hh := hT z
    change trace z ≤ K * ∫ x, (μ.mass:ℝ) * D z x ∂(ρ : Measure X) at hh
    rwa [integral_const_mul,← hν] at hh

end AFStability.Quadrature
