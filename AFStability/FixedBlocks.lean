import AFStability.RegularRefinement
import AFStability.QuantitativeReplacement
import AFStability.IntrinsicPartI

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry Quantitative
variable {k : ℕ}

theorem allBlocksPoly_of_enlarges {P C : Refs k} (hc : Critical P) (hp : ∀ i, isPoly (P i))
    (cover : Enlarges P C) : allBlocksPoly C := by
  obtain ⟨_,hs⟩ := blocks_of_enlarges hc cover
  intro b i hi
  obtain ⟨a,ha⟩ := hs.2.1 b
  rw [cover.2 a i (ha ▸ hi)]
  exact hp i

/-- Stability Proposition 1.9. Only M, dimension, and the positive lower
bound d for the fixed mixed volumes enter the factor multiplying 1+K. -/
theorem propositionOneNine (P C : Refs k) (crit : Critical P) (poly : ∀ i, isPoly (P i))
    (center : centeredRefs P) (cover : Enlarges P C) {M d K : ℝ} (hm : 1 ≤ M)
    (hd : 0 < d) (floor : LowerFloor P d) (outside : ∀ i, C i ≤ M • ball _)
    (hK : 0 ≤ K) (base : HoldsWith P K) : HoldsWith C (replacementFactor k M d * (1+K)) :=
  uniform_replacements P C crit poly center cover hm hd floor outside (regular_refinements _)
    (polytopal_block_space C (blocks_of_enlarges crit cover).1 (allBlocksPoly_of_enlarges crit poly cover))
    hK base

/-- Equality Proposition 7.1, with the same constant for all allowed
enlargements in the given ball. -/
theorem equalitySevenOne (P : Refs k) (crit : Critical P) (poly : ∀ i, isPoly (P i))
    (center : centeredRefs P) {M : ℝ} (hm : 1 ≤ M) :
    ∃ B ≥ (0 : ℝ), ∀ C : Refs k, Enlarges P C → (∀ i, C i ≤ M • ball _) → HoldsWith C B :=
  fixed_blocks_uniform P crit poly center hm (regular_refinements _)
    (fun C h => ⟨polytopal_block_space C (blocks_of_enlarges crit h).1 (allBlocksPoly_of_enlarges crit poly h)⟩)

end AFStability
