import AFPart2.Majorant
import AFPart2.Replacement
import AFPart2.Radical
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The one-dimensional obstruction in Proposition sim. The AF application,
the existence of a majorant, the contact argument on possibly singular
supports and the final conclusion in the dual are all proved here. -/
noncomputable section
open MeasureTheory Set
namespace AFPart2.Replacement
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem corrected_primitive (Q : LinearMap.BilinForm ℝ V) (f b B : V)
    (hb : 0 < Q b B) :
    Q (f - (Q f B / Q b B) • b) B = 0 := by
  simp [div_mul_cancel₀ _ hb.ne']

private theorem corrected_square (Q : LinearMap.BilinForm ℝ V) (f b : V)
    (hs : ∀ x y, Q x y = Q y x) (hfb : Q f b = 0) (hbb : Q b b = 0) (t : ℝ) :
    Q (f-t • b) (f-t • b) = Q f f := by
  simp [hs b f,hfb,hbb]

/-- Equation replacement-nonpositivity for unrestricted replacements. -/
theorem replacementSquare_nonpos (Q : LinearMap.BilinForm ℝ V) (f b B : V)
    (hs : ∀ x y, Q x y = Q y x) (primitive : AFPart2.primitiveNonpos Q B)
    (hb : 0 < Q b B) (hfb : Q f b = 0) (hbb : Q b b = 0) : Q f f ≤ 0 := by
  have h := primitive _ (corrected_primitive Q f b B hb)
  rwa [corrected_square Q f b hs hfb hbb] at h

/-- A zero square in an admissible replacement puts the dual vector on
the ball line, with the coefficient fixed by testing against B. -/
theorem obstruction_of_zero_square (Q : LinearMap.BilinForm ℝ V) (f b B : V)
    (hs : ∀ x y, Q x y = Q y x) (primitive : AFPart2.primitiveNonpos Q B)
    (hB : 0 < Q B B) (hb : 0 < Q b B) (hfb : Q f b = 0) (hbb : Q b b = 0)
    (hff : Q f f = 0) : Q f = (Q f B / Q b B) • Q b := by
  have hr := (AFPart2.inRadical_iff Q hs hB primitive).2
    ⟨corrected_primitive Q f b B hb, (corrected_square Q f b hs hfb hbb _).trans hff⟩
  ext x
  have hx := hr x
  simpa only [map_sub,map_smul,LinearMap.sub_apply,sub_eq_zero] using hx

/-- The balanced-atomic inequality yields contact everywhere on the original
support and transfers its zero integral to *each* admissible measure. -/
theorem contact_transfer {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HereditarilyLindelofSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u : C(X,E)) (g : C(X,ℝ)) (μ ν : Measure X) [IsFiniteMeasure μ]
    (onto : ∀ x : E, ∃ w ∈ nonnegativeWeights X,
      Finsupp.linearCombination ℝ u w = x)
    (hn : ∀ w ∈ nonnegativeWeights X, Finsupp.linearCombination ℝ u w = 0 →
      Finsupp.linearCombination ℝ g w ≤ 0)
    (hcμ : ∀ L : E →ₗ[ℝ] ℝ, (∫ z, L (u z) ∂μ) = 0)
    (hcν : ∀ L : E →ₗ[ℝ] ℝ, (∫ z, L (u z) ∂ν) = 0)
    (hzero : (∫ z, g z ∂μ) = 0) (hadm : ν.support ⊆ μ.support) :
    (∫ z, g z ∂ν) = 0 := by
  classical
  obtain ⟨L,hL⟩ := supportingMajorant _ _ _ onto hn
  let ℓ : C(X,ℝ) := ⟨fun z => L (u z), L.continuous_of_finiteDimensional.comp u.continuous⟩
  apply zeroIntegralOnAdmissible μ ν g ℓ _ hzero (hcμ L) (hcν L) hadm
  intro x
  have hw : Finsupp.single x (1 : ℝ) ∈ nonnegativeWeights X := by
    intro i
    by_cases h : x = i <;> simp [h]
  simpa [ℓ] using hL _ hw

/-- For each positive centered atomic weight, Minkowski realization may first
add the original full-spanning measure. Its g-integral is zero, so this
does not affect the tested square. The abstract family below consists of these
unrestricted replacement forms. The last two scalar identities are the
critical-measure formula for the original and admissible replacement. -/
theorem oneBlockLine {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HereditarilyLindelofSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : LinearMap.BilinForm ℝ V) (f b B : V)
    (hs : ∀ x y, Q x y = Q y x) (primitive : AFPart2.primitiveNonpos Q B)
    (hB : 0 < Q B B) (hb : 0 < Q b B) (hfb : Q f b = 0) (hbb : Q b b = 0)
    (u : C(X,E)) (g : C(X,ℝ)) (μ ν : Measure X) [IsFiniteMeasure μ]
    (onto : ∀ x : E, ∃ w ∈ nonnegativeWeights X, Finsupp.linearCombination ℝ u w = x)
    (atomic : ∀ w ∈ nonnegativeWeights X, Finsupp.linearCombination ℝ u w = 0 →
      ∃ Q' : LinearMap.BilinForm ℝ V, (∀ x y, Q' x y = Q' y x) ∧
        AFPart2.primitiveNonpos Q' B ∧ 0 < Q' b B ∧ Q' f b = 0 ∧ Q' b b = 0 ∧
        Q' f f = Finsupp.linearCombination ℝ g w)
    (hcμ : ∀ L : E →ₗ[ℝ] ℝ, (∫ z, L (u z) ∂μ) = 0)
    (hcν : ∀ L : E →ₗ[ℝ] ℝ, (∫ z, L (u z) ∂ν) = 0)
    (hzero : (∫ z, g z ∂μ) = 0) (hadm : ν.support ⊆ μ.support)
    (hvalue : Q f f = ∫ z, g z ∂ν) :
    ∃ t : ℝ, Q f = t • Q b := by
  have hn (w) (hw : w ∈ nonnegativeWeights X) (hz : Finsupp.linearCombination ℝ u w = 0) :
      Finsupp.linearCombination ℝ g w ≤ 0 := by
    obtain ⟨Q', hsym, hp, hb', hf', hbb', he⟩ := atomic w hw hz
    rw [← he]
    exact replacementSquare_nonpos Q' f b B hsym hp hb' hf' hbb'
  have hff := hvalue.trans (contact_transfer u g μ ν onto hn hcμ hcν hzero hadm)
  exact ⟨_, obstruction_of_zero_square Q f b B hs primitive hB hb hfb hbb hff⟩

end AFPart2.Replacement
