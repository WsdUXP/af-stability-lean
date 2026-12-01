import AFStability.GluingInputs
import AFStability.GluingNormalization

/-! The two-block induction step from the Part I classical geometry. -/
noncomputable section
open AFPart2 AFPart2.Geometry
namespace AFStability.Gluing
variable {k : ℕ}

theorem exists_twoBlockInputs {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b) :
    Nonempty (TwoBlockInputs C a b) :=
  twoBlockInputs_of_normalization hc a b hab (normalization_geometry hc a b hab)

/-- The induction step at any two distinct exceptional maximal blocks of the actual tuple. -/
theorem twoBlockStep_from_partI {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (ha : a.val ∈ exceptional C) (hb : b.val ∈ exceptional C)
    (ih : ∀ D : Refs k, Critical D → (exceptional D).card < (exceptional C).card → Stable D) : Stable C :=
  twoBlockStep hc a b hab ha hb (exists_twoBlockInputs hc a b hab).some ih

end AFStability.Gluing
