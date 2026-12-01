import AFStability.GluingFromPartI
import AFStability.Results
import AFStability.OneBlockLift
import AFStability.OneBlockSelected

/-! The general theorem reduces to uniform quadrature on one block with
polytopal outside slots. The several-block induction uses the actual
independent replacement laws constructed from Part I. -/
noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry OneBlock
variable {k : ℕ}

theorem theoremOne_of_one_block
    (one : ∀ k (C : Refs k), Critical C → (exceptional C).card = 1 → Stable C) :
    TheoremOne :=
  theoremOne_of_one_block_and_sampling one (fun _ _ hc a b hab _ _ => Gluing.exists_twoBlockInputs hc a b hab)

def PolytopalOutsideSelection : Prop := ∀ (k d : ℕ) (P : Refs k) (b : MaxBlock P)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace P b.val) (ξ : Area d), Critical P → centeredRefs P →
    (∀ i ∉ b.val, isPoly (P i)) → PartI.IsCoordinateArea P b e ξ → SelectedPolytopes P b e ξ

theorem centered_one_block_of_selection (select : PolytopalOutsideSelection) (C : Refs k)
    (hc : Critical C) (center : centeredRefs C) (one : (exceptional C).card = 1) : Stable C := by
  classical
  obtain ⟨s,hs⟩ := Finset.card_eq_one.mp one
  have mem : s ∈ exceptional C := by rw [hs]; simp
  obtain ⟨⟨a,rfl⟩,_⟩ := (mem_exceptional C _).mp mem
  have others (b : MaxBlock C) (ne : b ≠ a) (i : Fin k) (hi : i ∈ b.val) : isPoly (C i) := by
    by_contra hp
    have hh := (mem_exceptional C b.val).mpr ⟨⟨b,rfl⟩,i,hi,hp⟩
    rw [hs,Finset.mem_singleton] at hh
    exact ne (Subtype.ext hh)
  let e := intrinsicCoordinates C a
  obtain ⟨ξ,source⟩ := PartI.intrinsic_area_exists C hc a e
  exact stable_of_selected hc a others e ξ source (selected_of_polytopal_outside hc a center others e ξ source
    (fun P b eP hP cP poly hi => select _ _ P b eP ξ hP cP poly hi))

theorem theoremOne_of_polytopal_outside_selection (select : PolytopalOutsideSelection) : TheoremOne := by
  apply theoremOne_of_one_block
  intro k C hc one
  apply (stable_recentered C).mpr
  apply centered_one_block_of_selection select _ ((critical_recentered C).mp hc) (centered_recentered C)
  rwa [← exceptional_recentered C]

end AFStability
