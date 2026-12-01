import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter Topology Set
open scoped BigOperators
namespace AFPart2.Replacement

/-- A compact moment image in finite dimension has compact convex hull.
Carathéodory bounds the number of atoms by the dimension plus one. -/
theorem compactConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let combo (m : ℕ) (p : stdSimplex ℝ (Fin m) × (Fin m → s)) : E :=
    ∑ i, (p.1 : Fin m → ℝ) i • (p.2 i : E)
  have hc (m : ℕ) : Continuous (combo m) := by
    unfold combo
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have hu : convexHull ℝ s = ⋃ m : Fin (Module.finrank ℝ E + 2), Set.range (combo m.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, inst, z, w, hzs, hi, hw, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hbound := hi.card_le_finrank_succ
      have hd := (vectorSpan ℝ (range z)).finrank_le
      let m : Fin (Module.finrank ℝ E + 2) := ⟨Fintype.card ι, by omega⟩
      let w' : stdSimplex ℝ (Fin m.val) :=
        ⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans hsum⟩
      let z' (i : Fin m.val) : s := ⟨z (e i), hzs ⟨_, rfl⟩⟩
      apply mem_iUnion.mpr
      exact ⟨m, ⟨(w', z'), (e.sum_comp (fun i => w i • z i)).trans he⟩⟩
    · intro hx
      obtain ⟨m, p, rfl⟩ := mem_iUnion.mp hx
      apply mem_convexHull_of_exists_fintype (ι := Fin m.val)
        (w := p.1.val) (z := fun i => (p.2 i : E))
      exacts [p.1.property.1, p.1.property.2, fun i => (p.2 i).property, rfl]
  rw [hu]
  exact isCompact_iUnion (fun m => isCompact_range (hc m.val))

/-- Positive finite quadrature on the support matching any finite-dimensional
continuous moment map. Including the normal and test values among the
coordinates preserves both centering and the chosen moment conditions. -/
theorem finiteQuadrature {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [HereditarilyLindelofSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : C(X,E)) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (z : Fin m → X),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ μ.support) ∧
      (∑ i, w i • φ (z i)) = ∫ x, φ x ∂μ := by
  have himg : IsCompact (φ '' μ.support) := μ.isClosed_support.isCompact.image φ.continuous
  have hm : (∫ x, φ x ∂μ) ∈ convexHull ℝ (φ '' μ.support) := by
    apply (convex_convexHull ℝ _).integral_mem (compactConvexHull himg).isClosed
    · filter_upwards [μ.support_mem_ae] with x hx
      exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    · exact φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨ι, inst, p, w, hps, _, hpos, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hex (i : ι) : ∃ x ∈ μ.support, φ x = p i := hps ⟨i, rfl⟩
  choose z hz hφ using hex
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => w (e i), fun i => z (e i),
    fun i => hpos _, (e.sum_comp w).trans hsum, fun i => hz _, ?_⟩
  simpa only [hφ] using (e.sum_comp (fun i => w i • p i)).trans he


/-- One finite positive quadrature rule. Repeated locations are allowed. -/
structure AtomicRule (X : Type*) where
  size : ℕ
  point : Fin size → X
  weight : Fin size → ℝ
  positive : ∀ i, 0 < weight i
  sum_one : ∑ i, weight i = 1

def AtomicRule.eval {X E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (q : AtomicRule X) (f : X → E) : E :=
  ∑ i, q.weight i • f (q.point i)

private theorem AtomicRule.eval_projection
    {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {μ : Measure X} (q : AtomicRule X) {φ : X → E}
    (hI : Integrable φ μ) (he : q.eval φ = ∫ x, φ x ∂μ) (L : E →L[ℝ] G) :
    q.eval (fun x => L (φ x)) = ∫ x, L (φ x) ∂μ := by
  rw [L.integral_comp_comm hI, ← he]
  simp [AtomicRule.eval]

private theorem AtomicRule.eval_sub_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (q : AtomicRule X) (f g : C(X,ℝ)) : |q.eval f - q.eval g| ≤ ‖f-g‖ := by
  calc
    _ = |∑ i, q.weight i * (f (q.point i) - g (q.point i))| := by
      simp [AtomicRule.eval, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |q.weight i * (f (q.point i) - g (q.point i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, q.weight i * ‖f - g‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_pos (q.positive i)]
      exact mul_le_mul_of_nonneg_left ((f-g).norm_coe_le_norm _) (q.positive i).le
    _ = ‖f-g‖ := by rw [← Finset.sum_mul, q.sum_one, one_mul]

/-- Positive atomic rules converging against every continuous test function.
Each rule is supported on the original support and exactly preserves a fixed
vector moment, e.g. the first moment of a centered measure on a sphere. -/
theorem centeredAtomicApproximation {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [HereditarilyLindelofSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (η : C(X,E))
    (ψ : ℕ → C(X,ℝ)) (hdense : DenseRange ψ) :
    ∃ q : ℕ → AtomicRule X,
      (∀ j i, (q j).point i ∈ μ.support) ∧
      (∀ j, (q j).eval η = ∫ x, η x ∂μ) ∧
      ∀ f : C(X,ℝ), Tendsto (fun j => (q j).eval f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  have oneRule (j : ℕ) : ∃ q : AtomicRule X,
      (∀ i, q.point i ∈ μ.support) ∧ q.eval η = ∫ x, η x ∂μ ∧
      ∀ k ≤ j, q.eval (ψ k) = ∫ x, ψ k x ∂μ := by
    let Φ : C(X,E × (Fin (j+1) → ℝ)) :=
      ⟨fun x => (η x, fun k => ψ k x), η.continuous.prodMk (continuous_pi (fun k => (ψ k).continuous))⟩
    obtain ⟨m, w, z, hpos, hsum, hsupp, hvec⟩ := finiteQuadrature μ Φ
    let q : AtomicRule X := ⟨m, z, w, hpos, hsum⟩
    have hi := Φ.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    refine ⟨q, hsupp, q.eval_projection hi hvec (ContinuousLinearMap.fst ℝ E _), ?_⟩
    intro k hk
    let l : Fin (j+1) := ⟨k, by omega⟩
    exact q.eval_projection hi hvec
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j+1) => ℝ) l).comp
        (ContinuousLinearMap.snd ℝ E _))
  choose q hsupp hη htest using oneRule
  refine ⟨q, hsupp, hη, ?_⟩
  intro f
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hdist⟩ := Metric.denseRange_iff.mp hdense f (ε/2) (by linarith)
  rw [dist_eq_norm] at hdist
  refine ⟨k, ?_⟩
  intro j hj
  rw [Real.dist_eq]
  have hq := (q j).eval_sub_bound f (ψ k)
  rw [htest j k hj] at hq
  have hintegrable (g : C(X,ℝ)) : Integrable (fun x => g x) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : |(∫ x, f x ∂μ) - (∫ x, ψ k x ∂μ)| ≤ ‖f-ψ k‖ := by
    rw [← integral_sub (hintegrable _) (hintegrable _)]
    simpa [Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun x => f x - ψ k x) (ae_of_all _ (fun x => (f-ψ k).norm_coe_le_norm x)))
  have htri := abs_sub_le ((q j).eval f) (∫ x, ψ k x ∂μ) (∫ x, f x ∂μ)
  rw [abs_sub_comm (∫ x, ψ k x ∂μ) (∫ x, f x ∂μ)] at htri
  linarith


private def finiteDirac {X : Type*} [MeasurableSpace X] (x : X) : FiniteMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

private def AtomicRule.nnWeight {X : Type*} (q : AtomicRule X) (i : Fin q.size) : NNReal :=
  ⟨q.weight i, (q.positive i).le⟩

/-- The actual finite measure corresponding to an atomic quadrature rule. -/
def AtomicRule.toFiniteMeasure {X : Type*} [MeasurableSpace X] (q : AtomicRule X) : FiniteMeasure X :=
  ∑ i, q.nnWeight i • finiteDirac (q.point i)

theorem AtomicRule.integral_toFiniteMeasure {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : AtomicRule X) (φ : C(X,E)) :
    ∫ x, φ x ∂(q.toFiniteMeasure : Measure X) = q.eval φ := by
  unfold toFiniteMeasure
  rw [FiniteMeasure.toMeasure_sum, integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [FiniteMeasure.toMeasure_smul]
    change (∫ x, φ x ∂((q.nnWeight i : ENNReal) • Measure.dirac (q.point i))) = _
    simp [NNReal.smul_def, nnWeight]
    rfl
  · intro i _
    exact φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The approximating measure has mass one. -/
theorem AtomicRule.probability {X : Type*} [MeasurableSpace X] (q : AtomicRule X) :
    IsProbabilityMeasure (q.toFiniteMeasure : Measure X) := by
  constructor
  simp only [AtomicRule.toFiniteMeasure, FiniteMeasure.toMeasure_sum, Measure.finset_sum_apply,
    FiniteMeasure.toMeasure_smul, Measure.smul_apply, finiteDirac, FiniteMeasure.toMeasure_mk,
    measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  change (∑ i, (q.nnWeight i : ENNReal)) = 1
  rw [← ENNReal.coe_finset_sum]
  norm_cast
  exact NNReal.eq (by simpa [nnWeight] using q.sum_one)

/-- All mass of a rule is carried by its finite set of nodes. -/
theorem support_atomicRule {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T1Space X] [OpensMeasurableSpace X] (q : AtomicRule X) :
    (q.toFiniteMeasure : Measure X).support ⊆ range q.point := by
  have hc := (finite_range q.point).isClosed
  apply Measure.support_subset_of_isClosed hc
  rw [mem_ae_iff]
  unfold AtomicRule.toFiniteMeasure
  rw [FiniteMeasure.toMeasure_sum, Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, finiteDirac, FiniteMeasure.toMeasure_mk,
    Measure.dirac_apply' _ hc.isOpen_compl.measurableSet]
  simp

/-- Probability measures with finite support, supported on the original
support, preserving the chosen vector moment exactly and converging weakly. -/
theorem weakAtomicApproximation {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [HereditarilyLindelofSpace X] [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (μ : FiniteMeasure X) [IsProbabilityMeasure (μ : Measure X)] (η : C(X,E))
    (ψ : ℕ → C(X,ℝ)) (hdense : DenseRange ψ) :
    ∃ ν : ℕ → FiniteMeasure X, (∀ j, IsProbabilityMeasure (ν j : Measure X)) ∧
      (∀ j, (ν j : Measure X).support.Finite) ∧
      (∀ j, (ν j : Measure X).support ⊆ (μ : Measure X).support) ∧
      (∀ j, ∫ x, η x ∂(ν j : Measure X) = ∫ x, η x ∂(μ : Measure X)) ∧
      Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨q, hsupp, hm, ht⟩ := centeredAtomicApproximation (μ : Measure X) η ψ hdense
  refine ⟨fun j => (q j).toFiniteMeasure, fun j => (q j).probability,
    fun j => (finite_range (q j).point).subset (support_atomicRule _),
    fun j => (support_atomicRule _).trans (range_subset_iff.mpr (hsupp j)), ?_, ?_⟩
  · intro j
    rw [AtomicRule.integral_toFiniteMeasure, hm]
  · apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    change Tendsto (fun j => ∫ x, g.toContinuousMap x ∂((q j).toFiniteMeasure : Measure X)) _ _
    simp_rw [AtomicRule.integral_toFiniteMeasure]
    exact ht g.toContinuousMap


/-- Finite (unnormalized) version; the geometric moment and total mass are
preserved under rescaling by the original mass. -/
theorem weakFiniteAtomicApproximation {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [HereditarilyLindelofSpace X] [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (μ : FiniteMeasure X) (η : C(X,E)) (ψ : ℕ → C(X,ℝ)) (hdense : DenseRange ψ) :
    ∃ ν : ℕ → FiniteMeasure X, (∀ j, (ν j : Measure X).support.Finite) ∧
      (∀ j, (ν j : Measure X).support ⊆ (μ : Measure X).support) ∧
      (∀ j, ∫ x, η x ∂(ν j : Measure X) = ∫ x, η x ∂(μ : Measure X)) ∧
      Tendsto ν atTop (𝓝 μ) := by
  by_cases hz : μ = 0
  · subst μ
    exact ⟨fun _ => 0, by simp, fun _ => Subset.rfl, fun _ => rfl, tendsto_const_nhds⟩
  have hne : (μ : Measure X) ≠ 0 := by
    intro h
    apply hz
    exact FiniteMeasure.toMeasure_injective h
  haveI : Nonempty X := (Measure.nonempty_support_iff.mpr hne).to_type
  let ρ := μ.normalize.toFiniteMeasure
  haveI : IsProbabilityMeasure (ρ : Measure X) := by
    change IsProbabilityMeasure (μ.normalize : Measure X)
    exact μ.normalize.property
  obtain ⟨ν, _, hfin, hsub, hm, ht⟩ := weakAtomicApproximation ρ η ψ hdense
  have hscaled : μ.mass • ρ = μ := μ.self_eq_mass_smul_normalize.symm
  have hs (m : FiniteMeasure X) : ((μ.mass • m : FiniteMeasure X) : Measure X).support ⊆
      (m : Measure X).support := by
    rw [FiniteMeasure.toMeasure_smul]
    exact (Measure.AbsolutelyContinuous.rfl.smul_left _).support_mono
  have hρ : (ρ : Measure X).support ⊆ (μ : Measure X).support := by
    change (μ.normalize : Measure X).support ⊆ _
    rw [μ.toMeasure_normalize_eq_of_nonzero hz]
    exact (Measure.AbsolutelyContinuous.rfl.smul_left _).support_mono
  refine ⟨fun j => μ.mass • ν j, fun j => (hfin j).subset (hs (ν j)),
    fun j => (hs (ν j)).trans ((hsub j).trans hρ), ?_, ?_⟩
  · intro j
    calc
      _ = μ.mass • ∫ x, η x ∂(ν j : Measure X) := by
        rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
      _ = μ.mass • ∫ x, η x ∂(ρ : Measure X) := by rw [hm]
      _ = ∫ x, η x ∂(μ : Measure X) := by
        nth_rw 2 [← hscaled]
        rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  · simpa [hscaled] using ht.const_smul μ.mass

end AFPart2.Replacement
