import AFStability.IntrinsicPartI

noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry
variable {k d : ℕ}

/-- The area, mass and covariance conditions in the selection theorem are
handled earlier. Only the exact moment freedom and stability of each
realized replacement enter the passage back to C. -/
def SelectedStability (C : Refs k) (a : MaxBlock C) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (ξ : Area d) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ (m : ℕ) (f : Fin m → C(Dir d,ℝ)), ∃ (A : Body d) (ν : Area d),
    direction A = ⊤ ∧ IsSurfaceArea A ν ∧ (∀ i, moment ν (f i) = moment ξ (f i)) ∧
    HoldsWith (intrinsicReplacement C a e A) K

end AFStability.OneBlock
