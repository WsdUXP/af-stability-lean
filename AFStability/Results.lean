import AFStability.QuantitativeBase
import AFStability.GluingStep

/-! The completed cases of the main stability theorem and its induction
on the maximal critical sets containing a nonpolytopal reference body. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry

/-- The full estimate, including a common correction for all bodies in the
unit ball, for supercritical collections of arbitrary convex bodies. -/
theorem supercritical_stability {k : ℕ} (C : Refs k)
    (h : ∀ s : Finset (Fin k), s.Nonempty → s.card+2 ≤ Module.finrank ℝ (blockSpace C s)) :
    Stable C := by
  apply stable_of_polytopal_blocks C (fun s hs => (Nat.le_succ _).trans (h s hs))
  intro a
  have hh := h a.val a.property.1.1
  have he := a.property.1.2
  omega

/-- The planar case follows for every virtual body. -/
theorem planar_stability (C : Refs 0) : Stable C := by
  apply supercritical_stability
  intro s hs
  obtain ⟨i,_⟩ := hs
  exact i.elim0

/-- Deduction of Theorem 1 from the one-exceptional-block case and actual
two-block sampling data. The case with no exceptional block has already
been proved. The remaining arguments are stated in the theorem type. -/
theorem theoremOne_of_one_block_and_sampling
    (one : ∀ k (C : Refs k), Critical C → (exceptional C).card = 1 → Stable C)
    (sampling : ∀ k (C : Refs k), Critical C → ∀ a b : MaxBlock C,
      a ≠ b → a.val ∈ exceptional C → b.val ∈ exceptional C → Nonempty (Gluing.TwoBlockInputs C a b)) :
    TheoremOne := by
  apply theoremOne_of_replacement_step
  · intro k C hc h
    rcases Nat.eq_zero_or_pos (exceptional C).card with hz | hp
    · exact stable_of_zero_exceptional C hc hz
    · exact one k C hc (by omega)
  · intro k C hc a b hab ha hb ih
    exact Gluing.twoBlockStep hc a b hab ha hb (sampling k C hc a b hab ha hb).some ih

end AFStability
