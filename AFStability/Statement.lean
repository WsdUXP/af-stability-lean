import AFPart2.SectionFour
import AFPart2.AreaUniqueness

/-! Theorem 1 of the stability manuscript, with the uniform constant and the
order of all the quantifiers written out. -/
open MeasureTheory
noncomputable section
namespace AFStability
open AFPart2.Geometry
variable {k : ℕ}

def HoldsWith (C : Refs k) (K : ℝ) : Prop :=
  ∀ f : Virtual (k+2), form C f (atom (ball _)) = 0 →
    ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ),
      (∀ a, Degenerate C a (χ a)) ∧ ∀ X : TestBody (k+2), ∀ μ : Area (k+2),
        IsArea C X.val μ →
          (∫ u, |eval f u - linearFn s u - ∑ a, χ a u| ∂(μ : Measure (Dir (k+2)))) ≤
            K * Real.sqrt (-form C f f)

def Stable (C : Refs k) : Prop := ∃ K : ℝ, 0 ≤ K ∧ HoldsWith C K

def TheoremOne : Prop := ∀ (k : ℕ) (C : Refs k), Critical C → Stable C

theorem stable_of_chosen_measures (C : Refs k) (μ : Body (k+2) → Area (k+2))
    (hμ : ∀ X, IsArea C X (μ X))
    (h : ∃ K ≥ (0 : ℝ), ∀ f : Virtual (k+2), form C f (atom (ball _)) = 0 →
      ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ),
        (∀ a, Degenerate C a (χ a)) ∧ ∀ X : TestBody (k+2),
          (∫ u, |eval f u - linearFn s u - ∑ a, χ a u| ∂((μ X.val) : Measure (Dir (k+2)))) ≤
            K * Real.sqrt (-form C f f)) : Stable C := by
  obtain ⟨K,hK,hs⟩ := h
  refine ⟨K,hK,fun f hf => ?_⟩
  obtain ⟨s,χ,hχ,hf⟩ := hs f hf
  exact ⟨s,χ,hχ,fun X ν hν => isArea_unique hν (hμ X.val) ▸ hf X⟩

end AFStability
