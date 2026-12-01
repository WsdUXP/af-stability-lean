import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic and measure-theoretic steps used for admissible replacements in
Section 6. The area operators, geometric factorization, and facet realizability
are inputs wherever they occur. -/
noncomputable section

namespace AFPart2.Replacement

open MeasureTheory Filter Set
open scoped BigOperators Topology

/-- The one-dimensional obstruction disappears if the ball test vanishes.
The two proportionality hypotheses are (52) and block projection. -/
theorem singleBlockCorrection
    {F M : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup M] [Module ℝ M]
    (area : F →ₗ[ℝ] M) (test : M →ₗ[ℝ] ℝ) (f χ b : F)
    (hf : ∃ t : ℝ, area f = t • area b)
    (hχ : ∃ t : ℝ, area χ = t • area b)
    (heq : test (area f) = test (area χ))
    (hpos : 0 < test (area b)) : area (f - χ) = 0 := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hχ
  rw [hs, ht, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
  have hst : s = t := mul_right_cancel₀ hpos.ne' heq
  rw [map_sub, hs, ht, hst, sub_self]

/-- Two line obstructions with zero diagonal and nonzero off-diagonal pairing
have trivial intersection. -/
theorem independentObstructions {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a b x : M) (test : M →ₗ[ℝ] ℝ)
    (ha : test a = 0) (hb : test b ≠ 0)
    (hxa : ∃ s : ℝ, x = s • a) (hxb : ∃ t : ℝ, x = t • b) : x = 0 := by
  obtain ⟨s, hs⟩ := hxa
  obtain ⟨t, ht⟩ := hxb
  have h := congrArg test (hs.symm.trans ht)
  simp [ha, smul_eq_mul] at h
  rcases h with hz | hz
  · simp [ht, hz]
  · exact (hb hz).elim

/-- The cardinality induction at the end of Proposition sim, for any fixed
choice of replacement in each block. The line hypothesis is one-block
propagation from an erased set. It is applied to two different deletions. -/
theorem compatibleReplacements
    {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
    (residual : Finset ι → M) (ballArea : Finset ι → ι → M)
    (test : ι → M →ₗ[ℝ] ℝ) (empty : residual ∅ = 0)
    (single : ∀ a, residual {a} = 0)
    (step : ∀ I a, a ∈ I → residual (I.erase a) = 0 →
      ∃ t : ℝ, residual I = t • ballArea I a)
    (selfZero : ∀ I a, a ∈ I → test a (ballArea I a) = 0)
    (crossPos : ∀ I a b, a ∈ I → b ∈ I → a ≠ b → 0 < test a (ballArea I b)) :
    ∀ I, residual I = 0 := by
  intro I
  induction I using Finset.strongInductionOn
  rename_i I ih
  by_cases h0 : I.card = 0
  · simpa [Finset.card_eq_zero.mp h0] using empty
  by_cases h1 : I.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact single a
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  exact independentObstructions _ _ _ (test a) (selfZero I a ha)
    (crossPos I a b ha hb hab).ne' (step I a ha (ih _ (Finset.erase_ssubset ha)))
    (step I b hb (ih _ (Finset.erase_ssubset hb)))

/-- Simultaneous correction from the single-block identities. The choices
of corrections precede the arbitrary choice of all replacement bodies. -/
theorem simultaneousCorrection
    {ι P F M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup M] [Module ℝ M]
    (area : P → Finset ι → F →ₗ[ℝ] M) (ball : ι → F) (test : ι → M →ₗ[ℝ] ℝ)
    (ballTest : M →ₗ[ℝ] ℝ)
    (f : F) (degenerate : ι → F → Prop)
    (initial : ∀ p, area p ∅ f = 0)
    (offBlock : ∀ p I a χ, a ∉ I → degenerate a χ → area p I χ = 0)
    (correction : ∀ a, ∃ χ, degenerate a χ ∧ ∀ p,
      (∃ t : ℝ, area p {a} χ = t • area p {a} (ball a)) ∧
      ballTest (area p {a} χ) = ballTest (area p {a} f))
    (step : ∀ p I a x, a ∈ I → area p (I.erase a) x = 0 →
      ∃ t : ℝ, area p I x = t • area p I (ball a))
    (selfZero : ∀ p I a, a ∈ I → test a (area p I (ball a)) = 0)
    (crossPos : ∀ p I a b, a ∈ I → b ∈ I → a ≠ b → 0 < test a (area p I (ball b)))
    (ballPos : ∀ p a, 0 < ballTest (area p {a} (ball a))) :
    ∃ χ : ι → F, (∀ a, degenerate a (χ a)) ∧
      ∀ p I, area p I (f - ∑ a, χ a) = 0 := by
  choose χ hdeg hχ using correction
  refine ⟨χ, hdeg, ?_⟩
  intro p
  apply compatibleReplacements (fun I => area p I (f - ∑ a, χ a))
    (fun I a => area p I (ball a)) test
  · rw [map_sub, map_sum, initial]
    simp [fun a => offBlock p ∅ a (χ a) (by simp) (hdeg a)]
  · intro a
    have hline := step p {a} a f (by simp) (by simpa using initial p)
    have hc := singleBlockCorrection (area p {a}) ballTest f (χ a) (ball a)
      hline (hχ a p).1 (hχ a p).2.symm (ballPos p a)
    rw [map_sub] at hc ⊢
    rw [map_sum, Finset.sum_eq_single a]
    · exact hc
    · intro b _ hba
      exact offBlock p {a} b (χ b) (by simpa using hba) (hdeg b)
    · simp
  · intro I a ha hind
    exact step p I a _ ha hind
  · exact selfZero p
  · exact crossPos p


/-- Facet linearity: if all strictly positive balanced weights annihilate the
facet data, the latter factors through the vector sum of the normals. In the
application Minkowski existence realizes the positive weights. -/
theorem facetLinearity {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (balance : (ι → ℝ) →ₗ[ℝ] E) (datum : (ι → ℝ) →ₗ[ℝ] ℝ)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hbal : balance w = 0)
    (hzero : ∀ v, (∀ i, 0 < v i) → balance v = 0 → datum v = 0) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ.comp balance = datum := by
  classical
  have hk : balance.ker ≤ datum.ker := by
    intro v hv
    change balance v = 0 at hv
    change datum v = 0
    let c := 1 + ∑ i, |v i| / w i
    have hshift : ∀ i, 0 < (v + c • w) i := by
      intro i
      have hle : |v i| / w i ≤ ∑ j, |v j| / w j :=
        Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hpos j).le)
          (Finset.mem_univ i)
      have hh : |v i| / w i < c := by dsimp [c]; linarith
      have hlarge := (div_lt_iff₀ (hpos i)).mp hh
      change 0 < v i + c * w i
      linarith [neg_abs_le (v i)]
    have hz := hzero (v + c • w) hshift (by simp [hbal, hv])
    simpa [hzero w hpos hbal] using hz
  let l : balance.range →ₗ[ℝ] ℝ :=
    (balance.ker.liftQ datum hk).comp balance.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ℓ, he⟩ := l.exists_extend
  refine ⟨ℓ, ?_⟩
  apply LinearMap.ext
  intro v
  have hv := LinearMap.congr_fun he (balance.rangeRestrict v)
  change ℓ (balance v) = _ at hv
  change ℓ (balance v) =
    (balance.ker.liftQ datum hk) (balance.quotKerEquivRange.symm
      ⟨balance v, LinearMap.mem_range_self balance v⟩) at hv
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at hv
  exact hv

/-- A continuous supporting majorant touches the original measure everywhere
on its support. For an admissible centered measure on a smaller support, the
integral of the original function is therefore zero. -/
theorem zeroIntegralOnAdmissible {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HereditarilyLindelofSpace X] [CompactSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] (g ℓ : C(X, ℝ))
    (hmajor : ∀ x, g x ≤ ℓ x) (hg : ∫ x, g x ∂μ = 0)
    (hℓ : ∫ x, ℓ x ∂μ = 0) (hν : ∫ x, ℓ x ∂ν = 0)
    (hadm : ν.support ⊆ μ.support) : ∫ x, g x ∂ν = 0 := by
  have intg := g.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have intl := ℓ.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hgap : ∫ x, (ℓ x - g x) ∂μ = 0 := by rw [integral_sub intl intg, hℓ, hg, sub_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hmajor x))
    (intl.sub intg)).mp hgap
  have touch : μ.support ⊆ {x | ℓ x = g x} := by
    apply Measure.support_subset_of_isClosed (isClosed_eq ℓ.continuous g.continuous)
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp hx
  rw [← hν]
  apply integral_congr_ae
  filter_upwards [ν.support_mem_ae] with x hx
  exact (touch (hadm hx)).symm

/-- Combining facetwise linearity on each maximal block with the fixed-block
representation. The maps here can be linear forms evaluated at directions,
including the extensions from the critical subspaces. -/
theorem linearOnPolytopalReplacement
    {ι E U : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (eval : E →ₗ[ℝ] (U → ℝ)) (S : Set U) (f : U → ℝ) (s : E) (χ : ι → U → ℝ)
    (hrep : ∀ u ∈ S, f u = eval s u + ∑ a, χ a u)
    (hfacet : ∀ a, ∃ v : E, ∀ u ∈ S, χ a u = eval v u) :
    ∃ v : E, ∀ u ∈ S, f u = eval v u := by
  choose v hv using hfacet
  refine ⟨s + ∑ a, v a, ?_⟩
  intro u hu
  simp [hrep u hu, hv _ u hu, Finset.sum_apply]

end AFPart2.Replacement
