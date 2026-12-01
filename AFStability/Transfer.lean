import AFStability.QuantitativeSlot
import AFStability.PartI

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry AFStability.Quantitative
variable {k : ℕ}

/-- The stability paper's first change-of-measure estimate. One coefficient
works for every convex body in the ball, and a radical correction leaves the
square-root term equal to the energy of the original input. -/
theorem uniform_transfer (C : Refs k) (T : Body (k+2)) (ht : 0 < mv C T T)
    (f r : Virtual (k+2)) (hr : inRadical (form C) r)
    (ν : Area (k+2)) (hν : IsArea C T ν)
    (X : TestBody (k+2)) (μ : Area (k+2)) (hμ : IsArea C X.val μ) :
    absMass μ (f-r) ≤ 2 * mv C (ball _) T / min 1 (mv C T T) *
      (absMass ν (f-r) + (k+2 : ℕ) * Real.sqrt |form C f f|) := by
  have he : form C (f-r) (f-r) = form C f f := by
    simp only [map_sub, LinearMap.sub_apply, form_symm C f r, hr f, hr r, sub_zero]
  have h := absMass_compare C T X.val ν μ hν hμ (PartI.locality C) (PartI.zero_eval C)
    (PartI.primitive C ht) ht (PartI.nonnegative C _ _) (PartI.nonnegative C _ _) (f-r)
  rw [he] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (absMass_nonneg _ _) (by positivity))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (PartI.monotone C X.property T) (by norm_num)) (le_min zero_le_one ht.le)

end AFStability
