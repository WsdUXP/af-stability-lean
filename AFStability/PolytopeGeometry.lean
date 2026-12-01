import AFStability.PolytopalBase
import AFPart2.FaceDescent
import AFPart2.Endgame

/-! Supporting-halfspace descriptions and the polytopal stability estimate. -/
noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry Set

/-- Unit supporting directions at the maximizer of a linear functional are
nonnegative combinations of its incident facet directions. Thus the finite
facet inequalities test containment, including at the boundary. -/
def halfspacesOfFacetRays {n : ℕ} (R : Body n) (F : FacetRayGeneration R) : FacetHalfspaces R where
  rays := F.rays
  facets := F.facets
  intersects := by
    intro z
    constructor
    · exact fun hz i => inner_le_supportFn R i.val hz
    intro h
    have hl : supportFn (pointBody z) ≤ supportFn R := by
      rw [supportFn_pointBody]
      intro u
      obtain ⟨x, hx, hu⟩ := exists_supportPoint R u
      obtain ⟨a, ha, active, decomp⟩ := F.generate x hx u hu
      have hsum (p : Space n) : linearFn p u = ∑ i, a i * linearFn p i.val := by
        simp [linearFn, decomp, inner_sum, real_inner_smul_right]
      change linearFn z u ≤ supportFn R u
      rw [← hu, ← show linearFn x u = inner ℝ x (u : Space n) from rfl, hsum, hsum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left ((h i).trans_eq (active i hi).symm) (ha i)
    exact body_le_of_supportFn_le hl (show z ∈ (pointBody z).carrier by simp [pointBody])

/-- Polytopal stability when the common simple refinement is supplied through
its ordinary normal-cone rays. -/
theorem stable_of_refining_facet_rays {k : ℕ} (C : Refs k) (hc : Critical C)
    (hp : ∀ i, isPoly (C i)) (R : Body (k+2)) (hs : simple R)
    (F : FacetRayGeneration R) (href : ∀ i, refines R (C i)) : Stable C :=
  stable_of_refining_polytope C hc hp R hs (halfspacesOfFacetRays R F) href

end AFStability
