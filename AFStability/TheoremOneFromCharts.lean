import AFStability.SelectionReduction
import AFStability.OneBlockAtlas

/-! The exact remaining geometric realization in the proof of Theorem 1.
The chart construction in the stability paper is Lemma 1.7. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry OneBlock

def OneBlockChartExistence : Prop := ∀ (k d : ℕ) (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d), Critical C → centeredRefs C →
    (∀ i ∉ a.val, isPoly (C i)) → PartI.IsCoordinateArea C a e ξ → Nonempty (AtlasFamily C a e ξ)

theorem theoremOne_of_charts (geometry : OneBlockChartExistence) : TheoremOne := by
  apply theoremOne_of_polytopal_outside_selection
  intro k d C a e ξ hc center poly source
  exact lemmaOneEight_of_atlas hc a poly e ξ source (geometry k d C a e ξ hc center poly source).some

end AFStability
