import AFPart2.Quadrature
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.LocallyConvex.Separation

/-! Barycentric quadrature with a sample size bound independent of any additional tests.
A scalar separator requires just one extra coordinate in Carathéodory's theorem. -/

noncomputable section
open MeasureTheory Set Topology
open scoped BigOperators
namespace AFStability.Quadrature
open AFPart2.Replacement

/-- All positive, normalized atomic measures with at most N listed nodes.
Zero weights are allowed, so each fixed-size parameter space is compact. -/
abbrev Rule (X : Type*) (N : ℕ) :=
  Σ m : Fin (N+1), stdSimplex ℝ (Fin m.val) × (Fin m.val → X)

def Rule.eval {X E : Type*} {N : ℕ} [AddCommMonoid E] [SMul ℝ E]
    (r : Rule X N) (f : X → E) : E :=
  ∑ i, r.2.1.val i • f (r.2.2 i)

theorem Rule.continuous_eval {X E : Type*} {N : ℕ} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(X,E)) :
    Continuous (fun r : Rule X N => r.eval f) := by
  apply continuous_sigma
  intro m
  change Continuous (fun p : stdSimplex ℝ (Fin m.val) × (Fin m.val → X) => ∑ i : Fin m.val, p.1.val i • f (p.2 i))
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (f.continuous.comp ((continuous_apply i).comp continuous_snd))

def Rule.toMeasure {X : Type*} {N : ℕ} [MeasurableSpace X] (r : Rule X N) : Measure X :=
  ∑ i, ENNReal.ofReal (r.2.1.val i) • Measure.dirac (r.2.2 i)

theorem Rule.probability {X : Type*} {N : ℕ} [MeasurableSpace X] (r : Rule X N) :
    IsProbabilityMeasure r.toMeasure := by
  constructor
  simp only [Rule.toMeasure,Measure.finset_sum_apply,Measure.smul_apply,measure_univ,
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => r.2.1.property.1 i), r.2.1.property.2]
  simp

theorem Rule.integral {X E : Type*} {N : ℕ} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Rule X N) (f : C(X,E)) : ∫ x, f x ∂r.toMeasure = r.eval f := by
  rw [Rule.toMeasure,integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    simp [integral_smul_measure, ENNReal.toReal_ofReal (r.2.1.property.1 i)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem Rule.support_nodes {X : Type*} {N : ℕ} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T1Space X] (r : Rule X N) :
    r.toMeasure.support ⊆ Set.range r.2.2 := by
  have hc := (finite_range r.2.2).isClosed
  apply Measure.support_subset_of_isClosed hc
  rw [mem_ae_iff, Rule.toMeasure, Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hc.isOpen_compl.measurableSet]
  simp

section
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Compact sample space of rules with an exact vector moment. The upper bound
is finrank(E × ℝ)+1 by Carathéodory applied with one auxiliary scalar test. -/
def MomentRule (η : C(X,E)) (target : E) :=
  {r : Rule X (Module.finrank ℝ (E × ℝ) + 1) // r.eval η = target}

instance (η : C(X,E)) (target : E) : TopologicalSpace (MomentRule η target) :=
  inferInstanceAs (TopologicalSpace (Subtype _))
instance (η : C(X,E)) (target : E) : CompactSpace (MomentRule η target) :=
  isCompact_iff_compactSpace.mp ((isClosed_eq (Rule.continuous_eval η) continuous_const).isCompact)
instance (η : C(X,E)) (target : E) : T2Space (MomentRule η target) :=
  inferInstanceAs (T2Space (Subtype _))
instance (η : C(X,E)) (target : E) : MeasurableSpace (MomentRule η target) :=
  borel _
instance (η : C(X,E)) (target : E) : BorelSpace (MomentRule η target) := ⟨rfl⟩

def sampleEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : C(X,E)) (target : E) (f : C(X,F)) : C(MomentRule η target,F) :=
  ⟨fun r => r.1.eval f, (Rule.continuous_eval f).comp continuous_subtype_val⟩

omit [T2Space X] in
private theorem match_one (μ : ProbabilityMeasure X) (η : C(X,E)) (f : C(X,ℝ)) :
    ∃ r : MomentRule η (∫ x, η x ∂(μ : Measure X)),
      r.1.eval f = ∫ x, f x ∂(μ : Measure X) := by
  classical
  let Φ : C(X,E × ℝ) := ⟨fun x => (η x,f x),η.continuous.prodMk f.continuous⟩
  have hI : Integrable (fun x => Φ x) (μ : Measure X) :=
    Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := compactConvexHull (isCompact_range Φ.continuous)
  have hm : (∫ x, Φ x ∂(μ : Measure X)) ∈ convexHull ℝ (range Φ) := by
    exact (convex_convexHull ℝ _).integral_mem hc.isClosed
      (ae_of_all _ (fun x => subset_convexHull ℝ _ (mem_range_self x))) hI
  obtain ⟨ι, _, p, w, hps, hi, hw, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  choose z hz using fun i : ι => hps (mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  have hb := hi.card_le_finrank_succ
  have hd := (vectorSpan ℝ (range p)).finrank_le
  let m : Fin (Module.finrank ℝ (E × ℝ) + 1 + 1) := ⟨Fintype.card ι,by omega⟩
  let r : Rule X (Module.finrank ℝ (E × ℝ) + 1) :=
    ⟨m, ⟨fun i => w (e i),fun i => (hw _).le,(e.sum_comp w).trans hsum⟩,fun i => z (e i)⟩
  have h : r.eval Φ = ∫ x, Φ x ∂(μ : Measure X) := by
    change (∑ i, w (e i) • Φ (z (e i))) = _
    simpa only [hz] using (e.sum_comp (fun i => w i • Φ (z i))).trans (by simpa only [hz] using he)
  have hp := congrArg (ContinuousLinearMap.fst ℝ E ℝ) h
  have hq := congrArg (ContinuousLinearMap.snd ℝ E ℝ) h
  rw [← (ContinuousLinearMap.fst ℝ E ℝ).integral_comp_comm hI] at hp
  rw [← (ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm hI] at hq
  exact ⟨⟨r, by simpa [Rule.eval,Φ] using hp⟩, by simpa [Rule.eval,Φ] using hq⟩

/-- A point in a convex hull is evaluated by an actual finite positive rule. -/
theorem atomicRuleOfHull {Y F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : Y → F) {b : F}
    (hb : b ∈ convexHull ℝ (range Φ)) : ∃ q : AtomicRule Y, q.eval Φ = b := by
  classical
  obtain ⟨ι, _, p, w, hp, _, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hb
  choose z hz using fun i : ι => hp (mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  let q : AtomicRule Y := ⟨Fintype.card ι, fun i => z (e i), fun i => w (e i),
    fun i => hw _, (e.sum_comp w).trans hs⟩
  refine ⟨q,?_⟩
  change ∑ i, w (e i) • Φ (z (e i)) = b
  simpa only [hz] using (e.sum_comp (fun i => w i • Φ (z i))).trans (by simpa only [hz] using he)

private theorem finite_law {Y F : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : C(Y,F)) {b : F} (hb : b ∈ convexHull ℝ (range Φ)) :
    ∃ P : ProbabilityMeasure Y, (∫ r, Φ r ∂(P : Measure Y)) = b := by
  obtain ⟨q,hq⟩ := atomicRuleOfHull Φ hb
  exact ⟨⟨(q.toFiniteMeasure : Measure Y), q.probability⟩, q.integral_toFiniteMeasure Φ |>.trans hq⟩

private theorem match_finite (μ : ProbabilityMeasure X) (η : C(X,E)) {ι : Type*} [Fintype ι]
    (f : ι → C(X,ℝ)) :
    ∃ P : ProbabilityMeasure (MomentRule η (∫ x, η x ∂(μ : Measure X))),
      ∀ i, ∫ r : MomentRule η (∫ x, η x ∂(μ : Measure X)), r.1.eval (f i) ∂(P : Measure _) = ∫ x, f i x ∂(μ : Measure X) := by
  classical
  let b := ∫ x, η x ∂(μ : Measure X)
  let Φ : C(X,ι → ℝ) := ⟨fun x i => f i x,continuous_pi (fun i => (f i).continuous)⟩
  let Ψ := sampleEval η b Φ
  have hI : Integrable (fun x => Φ x) (μ : Measure X) :=
    Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : (∫ x, Φ x ∂(μ : Measure X)) ∈ convexHull ℝ (range Ψ) := by
    by_contra hn
    obtain ⟨L, c, hL, hμ⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (compactConvexHull (isCompact_range Ψ.continuous)).isClosed hn
    let ψ : C(X,ℝ) := ⟨fun x => L (Φ x), L.continuous.comp Φ.continuous⟩
    obtain ⟨r,hr⟩ := match_one μ η ψ
    have eqL : L (Ψ r) = L (∫ x, Φ x ∂(μ : Measure X)) := by
      rw [← L.integral_comp_comm hI]
      change L (Ψ r) = ∫ x, ψ x ∂(μ : Measure X)
      rw [← hr]
      simp [Ψ,sampleEval,Rule.eval,ψ]
    exact (not_lt_of_ge (le_of_lt (hL _ (subset_convexHull ℝ _ (mem_range_self r)))))
      (by simpa only [eqL] using hμ)
  obtain ⟨P,hP⟩ := finite_law Ψ hm
  have hJ : Integrable (fun r => Ψ r) (P : Measure _) :=
    Ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨P,fun i => ?_⟩
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hh := congrArg L hP
  rw [← L.integral_comp_comm hI, ← L.integral_comp_comm hJ] at hh
  simpa [L,Ψ,sampleEval,Rule.eval,Φ,Finset.sum_apply] using hh

/-- Probability law on uniformly bounded atomic rules with exact vector moments.
Its expected value is the input measure, tested against every continuous scalar function. -/
theorem barycentricQuadrature (μ : ProbabilityMeasure X) (η : C(X,E)) :
    ∃ P : ProbabilityMeasure (MomentRule η (∫ x, η x ∂(μ : Measure X))),
      ∀ f : C(X,ℝ), (∫ r : MomentRule η (∫ x, η x ∂(μ : Measure X)), ∫ x, f x ∂r.1.toMeasure ∂(P : Measure _)) =
        ∫ x, f x ∂(μ : Measure X) := by
  classical
  let b := ∫ x, η x ∂(μ : Measure X)
  let Cset (f : C(X,ℝ)) : Set (ProbabilityMeasure (MomentRule η b)) :=
    {P | ∫ r, sampleEval η b f r ∂(P : Measure _) = ∫ x, f x ∂(μ : Measure X)}
  have hc (f) : IsClosed (Cset f) :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap _) continuous_const
  have hf (s : Finset C(X,ℝ)) : (⋂ f ∈ s, Cset f).Nonempty := by
    obtain ⟨P,hP⟩ := match_finite μ η (fun f : s => f.val)
    exact ⟨P,mem_iInter₂.mpr (fun f hf => hP ⟨f,hf⟩)⟩
  obtain ⟨P,hP⟩ := CompactSpace.iInter_nonempty hc hf
  refine ⟨P,fun f => ?_⟩
  simp_rw [Rule.integral]
  exact mem_iInter.mp hP f

end
end AFStability.Quadrature
