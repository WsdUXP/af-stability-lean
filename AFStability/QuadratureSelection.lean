import AFStability.Quadrature

/-! Finite selection preserving additional moments while retaining positive mass
on a good closed event. The trace constant is chosen before the test functions. -/
noncomputable section
open MeasureTheory Set Topology
open scoped BigOperators
namespace AFStability.Quadrature
open AFPart2.Replacement
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- Finite quadrature for continuous moments and a closed event. The new
event probability can only increase. This avoids applying continuous quadrature
to an indicator function. -/
theorem finiteSelection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (P : ProbabilityMeasure Y) (G : Set Y) (hG : IsClosed G)
    (φ : C(Y,F)) :
    ∃ q : AtomicRule Y, q.eval φ = ∫ y, φ y ∂(P : Measure Y) ∧
      (P : Measure Y).real G ≤ q.eval (G.indicator (1 : Y → ℝ)) := by
  classical
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let pt : Y ⊕ G → Y := Sum.elim id Subtype.val
  let tag : Y ⊕ G → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let A (t : Y ⊕ G) := (φ (pt t),tag t)
  have hc : Continuous A := by
    apply continuous_sum_dom.mpr
    exact ⟨φ.continuous.prodMk continuous_const,
      (φ.continuous.comp continuous_subtype_val).prodMk continuous_const⟩
  let F' (y : Y) := (φ y, G.indicator (1 : Y → ℝ) y)
  have hI : Integrable F' (P : Measure Y) :=
    (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).prodMk
      (integrable_indicator_iff hG.measurableSet |>.mpr integrableOn_const)
  have hm : (∫ y, F' y ∂(P : Measure Y)) ∈ convexHull ℝ (range A) := by
    apply (convex_convexHull ℝ _).integral_mem (compactConvexHull (isCompact_range hc)).isClosed _ hI
    apply ae_of_all
    intro y
    apply subset_convexHull
    by_cases h : y ∈ G
    · exact ⟨Sum.inr ⟨y,h⟩, by simp [A,F',pt,tag,h]⟩
    · exact ⟨Sum.inl y,by simp [A,F',pt,tag,h]⟩
  obtain ⟨q,hq⟩ := atomicRuleOfHull A hm
  let q' : AtomicRule Y := ⟨q.size, fun i => pt (q.point i), q.weight,q.positive,q.sum_one⟩
  have h1 := congrArg (ContinuousLinearMap.fst ℝ F ℝ) hq
  have h2 := congrArg (ContinuousLinearMap.snd ℝ F ℝ) hq
  rw [← (ContinuousLinearMap.fst ℝ F ℝ).integral_comp_comm hI] at h1
  rw [← (ContinuousLinearMap.snd ℝ F ℝ).integral_comp_comm hI] at h2
  have ht : q.eval tag = (P : Measure Y).real G := by
    simpa [AtomicRule.eval,A,F',integral_indicator_one hG.measurableSet] using h2
  refine ⟨q', by simpa [AtomicRule.eval,A,F',q'] using h1, ?_⟩
  rw [← ht]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (q.positive i).le
  change tag (q.point i) ≤ G.indicator (1 : Y → ℝ) (pt (q.point i))
  cases q.point i with
  | inl y => simp [tag,pt,Set.indicator_apply]; split <;> norm_num
  | inr y => simp [tag,pt,y.property]

/-- From pointwise finite trace constants and continuous nonnegative deficits,
one constant works for the selected finite barycenter for *every* requested
list of moments. The same constant works for all objects z in the trace inequality. -/
theorem criticalTraceSelection {Z : Type*} (P : ProbabilityMeasure Y)
    (trace : Z → ℝ) (deficit : Z → C(Y,ℝ))
    (hn : ∀ z y, 0 ≤ deficit z y) (ht : ∀ z, 0 ≤ trace z)
    (pointwise : ∀ y, ∃ l : ℕ, ∀ z, trace z ≤ l * deficit z y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (φ : C(Y,F)),
      ∃ q : AtomicRule Y, q.eval φ = ∫ y, φ y ∂(P : Measure Y) ∧
        ∀ z, trace z ≤ K * q.eval (deficit z) := by
  classical
  let good (l : ℕ) := ⋂ z, {y : Y | trace z ≤ (l : ℝ) * deficit z y}
  have closed (l : ℕ) : IsClosed (good l) :=
    isClosed_iInter (fun z => isClosed_le continuous_const (continuous_const.mul (deficit z).continuous))
  have cover : ⋃ l, good l = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨l,hl⟩ := pointwise y
    exact mem_iUnion.mpr ⟨l,mem_iInter.mpr hl⟩
  obtain ⟨l,hl⟩ : ∃ l, (P : Measure Y) (good l) ≠ 0 := by
    by_contra! h
    have := measure_iUnion_null h
    rw [cover,measure_univ] at this
    exact one_ne_zero this
  let p := (P : Measure Y).real (good l)
  have hp : 0 < p := ENNReal.toReal_pos hl (measure_ne_top _ _)
  refine ⟨(l:ℝ)/p, by positivity, ?_⟩
  intro F _ _ _ φ
  obtain ⟨q,hφ,hp'⟩ := finiteSelection P _ (closed l) φ
  refine ⟨q,hφ, fun z => ?_⟩
  have h : p * trace z ≤ l * q.eval (deficit z) := by
    calc
      _ ≤ q.eval ((good l).indicator (1 : Y → ℝ)) * trace z :=
        mul_le_mul_of_nonneg_right hp' (ht z)
      _ = ∑ i, q.weight i * ((good l).indicator (1 : Y → ℝ) (q.point i) * trace z) := by
        simp [AtomicRule.eval,Finset.sum_mul,mul_assoc]
      _ ≤ ∑ i, q.weight i * ((l:ℝ) * deficit z (q.point i)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (q.positive i).le
        by_cases hi : q.point i ∈ good l
        · simpa [hi] using mem_iInter.mp hi z
        · simpa [hi] using mul_nonneg (Nat.cast_nonneg l) (hn z (q.point i))
      _ = _ := by simp [AtomicRule.eval,Finset.mul_sum,mul_left_comm]
  exact (le_div_iff₀ hp).mpr (by simpa [mul_comm] using h) |>.trans_eq (by ring)
end AFStability.Quadrature
