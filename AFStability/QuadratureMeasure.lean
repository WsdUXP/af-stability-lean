import AFStability.QuadratureSelection

/-! Conversion from probability rules to finite positive measures of the original
mass and from a finite law of rules to its actual barycenter measure. -/

noncomputable section
open MeasureTheory Set Topology
open scoped BigOperators
namespace AFStability.Quadrature
open AFPart2.Replacement
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Every sample has the target vector moment, as an identity on the measure itself. -/
theorem sample_moment (η : C(X,E)) (b : E) (r : MomentRule η b) :
    ∫ x, η x ∂r.val.toMeasure = b := (r.val.integral η).trans r.property

/-- Barycentric quadrature for an unnormalized measure. Multiply each sample
by m, preserving the original mass and prescribed moments exactly. -/
theorem finiteBarycentricQuadrature [Nonempty X] (μ : FiniteMeasure X) (η : C(X,E)) :
    let b := ∫ x, η x ∂(μ.normalize : Measure X)
    ∃ P : ProbabilityMeasure (MomentRule η b),
      (∀ r : MomentRule η b, ((μ.mass : ENNReal) • r.val.toMeasure) Set.univ = μ.mass) ∧
      (∀ r : MomentRule η b, ∫ x, η x ∂((μ.mass : ENNReal) • r.val.toMeasure) =
        ∫ x, η x ∂(μ : Measure X)) ∧
      ∀ f : C(X,ℝ), (∫ r : MomentRule η b,
        ∫ x, f x ∂((μ.mass : ENNReal) • r.val.toMeasure) ∂(P : Measure _)) =
          ∫ x, f x ∂(μ : Measure X) := by
  dsimp only
  obtain ⟨P,hP⟩ := barycentricQuadrature μ.normalize η
  have rescale : (μ.mass : ENNReal) • (μ.normalize : Measure X) = (μ : Measure X) := by
    exact congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize.symm
  refine ⟨P,fun r => ?_,fun r => ?_, fun f => ?_⟩
  · haveI := r.val.probability
    simp
  · rw [← rescale]
    rw [integral_smul_measure,integral_smul_measure,sample_moment]
  · rw [← rescale]
    simp_rw [integral_smul_measure,smul_eq_mul]
    rw [integral_const_mul, hP]

/-- The finite barycenter of a finite law on rules, as a measure on X. -/
def mixture {Y : Type*} (q : AtomicRule Y) (ν : Y → Measure X) : Measure X :=
  ∑ i, ENNReal.ofReal (q.weight i) • ν (q.point i)

theorem mixture_integral {Y : Type*} (q : AtomicRule Y) (ν : Y → Measure X)
    (hν : ∀ y, IsFiniteMeasure (ν y)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : C(X,F)) :
    ∫ x, f x ∂mixture q ν = q.eval (fun y => ∫ x, f x ∂ν y) := by
  classical
  rw [mixture,integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    simp [integral_smul_measure,ENNReal.toReal_ofReal (q.positive i).le]
  · intro i _
    haveI := hν (q.point i)
    exact (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top

theorem mixture_finite_support {Y : Type*} (q : AtomicRule Y) (ν : Y → Measure X)
    (hν : ∀ y, (ν y).support.Finite) [HereditarilyLindelofSpace X] :
    (mixture q ν).support.Finite := by
  let s := ⋃ i, (ν (q.point i)).support
  have hs : s.Finite := finite_iUnion (fun i => hν (q.point i))
  refine hs.subset (Measure.support_subset_of_isClosed hs.isClosed ?_)
  rw [mem_ae_iff,mixture,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.smul_apply]
  have h : s ∈ ae (ν (q.point i)) :=
    Filter.mem_of_superset (ν (q.point i)).support_mem_ae (subset_iUnion (fun j => (ν (q.point j)).support) i)
  rw [mem_ae_iff] at h
  simp [h]

end AFStability.Quadrature
