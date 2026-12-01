import AFStability.Statement
import AFStability.PartI
import AFPart2.PolyhedralNormals

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

namespace PartI
-- Equality Theorem 3.3, the polytopal equality theorem of Shenfeld and van
-- Handel. Testing the zero signed mixed area measure against all virtual
-- support functions is equivalent to membership in the mixed-volume radical.
axiom polytopal_equality (C : Refs k) (hc : Critical C) (hp : ∀ i, isPoly (C i))
    (f : Virtual (k+2)) (hf : inRadical (form C) f) :
    represented C (area C (ball _)) (eval f)

-- Equality §5.1, the mixed area of compatible bodies is supported on the
-- facet normals of the polytope defining the fan.
axiom support_of_compatible (C : Refs k) (R : Body (k+2)) (hp : isPoly R)
    (hfull : direction R = ⊤) (href : ∀ i, refines R (C i)) :
    supp (area C R) ⊆ facetNormals R
end PartI

/-- Equality §6: stability for polytopal references with a common simple
refining polytope given by its facet inequalities. -/
theorem stable_of_refining_polytope (C : Refs k) (hc : Critical C)
    (hp : ∀ i, isPoly (C i)) (R : Body (k+2)) (hs : simple R)
    (H : FacetHalfspaces R) (href : ∀ i, refines R (C i)) : Stable C := by
  obtain ⟨fan⟩ := fanPresentation_of_facet_halfspaces C R hs H (PartI.area C)
    (PartI.area_spec C) (PartI.maximal_support C)
    (PartI.support_of_compatible C R hs.1 hs.2.1 href)
  apply stable_of_chosen_measures C (PartI.area C) (PartI.area_spec C)
  exact polytopal_stability_from_fan C R _ (PartI.area_spec C) (PartI.maximal_support C)
    (PartI.add C) (PartI.smul C) (PartI.body_AF C) (PartI.nonnegative C)
    (fun T X => PartI.monotone C X.property T) (PartI.ball_positive C hc)
    (PartI.full_positive C hc R hs.2.1) (PartI.locality C) fan (PartI.polytopal_equality C hc hp)

end AFStability
