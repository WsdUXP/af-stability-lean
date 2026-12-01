import AFStability.GraphArcSubcone
import AFStability.GraphEdgeSpace

/-! The common two-plane of a shorter arc, at its endpoints and at
every point and oriented tangent of a subdivided edge. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem arcPlane_rank (u : Dir n) (a : TangentDir u) : Module.finrank ℝ (arcPlane u a) = 2 := by
  let V := ℝ ∙ u.val
  let x := a.val.val
  have hn : ‖x‖ = 1 := by change ‖a.val‖=1; simp
  have xn : x ≠ 0 := by intro h; simp [h] at hn
  have un : u.val ≠ 0 := by
    intro h
    have unit : ‖u.val‖ = 1 := by simp
    simp [h] at unit
  have out : x ∉ V := by
    intro hi
    have h := (Submodule.mem_orthogonal _ _).mp a.val.property x hi
    change inner ℝ x x = 0 at h
    simp [xn] at h
  have rank := V.finrank_sup_add_finrank_inf_eq (ℝ ∙ x)
  rw [(Submodule.disjoint_span_singleton_of_notMem out).eq_bot,finrank_bot,add_zero,finrank_span_singleton xn] at rank
  have one : Module.finrank ℝ V = 1 := finrank_span_singleton un
  change Module.finrank ℝ ↥(V ⊔ (ℝ ∙ x)) = 2
  omega

namespace MinorArc
variable {u v : Dir n} (q : MinorArc u v)

private theorem generators_in : u.val ∈ arcPlane u q.tangent ∧ q.tangent.val.val ∈ arcPlane u q.tangent :=
  ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self _),Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩

theorem point_in_plane (t : ℝ) : (q.point t).val ∈ arcPlane u q.tangent :=
  (arcPlane u q.tangent).add_mem ((arcPlane u q.tangent).smul_mem _ q.generators_in.1) ((arcPlane u q.tangent).smul_mem _ q.generators_in.2)

theorem velocity_in_plane (t : ℝ) : q.velocity t ∈ arcPlane u q.tangent :=
  (arcPlane u q.tangent).add_mem ((arcPlane u q.tangent).smul_mem _ q.generators_in.1) ((arcPlane u q.tangent).smul_mem _ q.generators_in.2)

theorem plane_at (t : ℝ) : arcPlane (q.point t) (q.tangentAt t) = arcPlane u q.tangent := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (q.point_in_plane t))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (q.velocity_in_plane t))
  · rw [arcPlane_rank,arcPlane_rank]

theorem plane_back : arcPlane v q.incoming = arcPlane u q.tangent := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rw [q.endpoint]
      exact q.point_in_plane _
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rw [q.backward]
      exact (arcPlane u q.tangent).sub_mem ((arcPlane u q.tangent).smul_mem _ q.generators_in.1)
        ((arcPlane u q.tangent).smul_mem _ q.generators_in.2)
  · rw [arcPlane_rank,arcPlane_rank]

end MinorArc
end AFStability.Graph
