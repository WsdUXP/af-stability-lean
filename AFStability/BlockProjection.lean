import AFStability.PartI
import AFPart2.BlockVariation

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k : ℕ}

/-- The complementary factor of the saturated projection formula (2.5):
the single ambient test and the unchanged reference slots, orthogonally
projected into the Euclidean orthogonal complement. -/
def complementVolume (C : Refs k) (s : Finset (Fin k)) (E : Submodule ℝ (Space (k+2)))
    (Z : Body (k+2)) : ℝ :=
  polarization volume ((Eᗮ.orthogonalProjection '' Z.carrier) ::
    ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => Eᗮ.orthogonalProjection '' (C i).carrier))

namespace PartI
-- Equality (2.5), with all d = |s|+1 slots in E listed separately.
axiom saturated_projection (C : Refs k) (s : Finset (Fin k))
    (E : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ E = s.card+1)
    (localRefs : ∀ i ∈ s, direction (C i) ≤ E) (Y Z : Body (k+2))
    (localY : Y.carrier ⊆ (E : Set (Space (k+2)))) :
    mv C Y Z = intrinsicFor C s E Y * complementVolume C s E Z /
      (Nat.choose (k+2) (s.card+1) : ℝ)
end PartI

theorem complementVolume_congr {C D : Refs k} {s : Finset (Fin k)} (E : Submodule ℝ (Space (k+2)))
    (outside : ∀ i, i ∉ s → C i = D i) (Z : Body (k+2)) :
    complementVolume C s E Z = complementVolume D s E Z := by
  unfold complementVolume
  apply congrArg (fun L => polarization volume ((Eᗮ.orthogonalProjection '' Z.carrier)::L))
  apply List.map_congr_left
  intro i hi
  rw [outside i (by simpa using hi)]

theorem subspaceBall_eq_one {n : ℕ} (E : Submodule ℝ (Space n)) (u : Dir n)
    (hu : (u : Space n) ∈ E) : supportFn (subspaceBall E) u = 1 := by
  have hn : ‖(u : Space n)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
  obtain ⟨x,hx,he⟩ := exists_supportPoint (subspaceBall E) u
  apply le_antisymm
  · rw [←he]
    simpa using inner_le_supportFn (ball _) u hx.1
  · have hm : (u : Space n) ∈ (subspaceBall E).carrier := ⟨by simp [Metric.mem_closedBall,hn],hu⟩
    simpa [real_inner_self_eq_norm_sq,hn] using inner_le_supportFn (subspaceBall E) u hm

theorem intrinsic_ball_mass {C : Refs k} {s : Finset (Fin k)} {E : Submodule ℝ (Space (k+2))}
    {μ : Area (k+2)} (h : IsIntrinsicArea C s E μ) :
    (μ.mass : ℝ) = (Module.finrank ℝ E : ℝ) * intrinsicFor C s E (subspaceBall E) := by
  have he := h.2 (subspaceBall E) (fun _ hx => hx.2)
  rw [← he]
  calc
    _ = ∫ _ : Dir (k+2), (1:ℝ) ∂(μ : Measure _) := by simp [FiniteMeasure.mass, integral_const,measureReal_def]; rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_mem_supp μ] with u hu
      exact (subspaceBall_eq_one E u (h.1 u hu)).symm

/-- Equality of the actual ambient measures tested by the ball of the
changed block, for every replacement with the same intrinsic mass. -/
theorem area_blockBall_eq_of_mass {C D : Refs k} (s : Finset (Fin k))
    (E : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ E = s.card+1)
    (old : ∀ i ∈ s, direction (C i) ≤ E) (new : ∀ i ∈ s, direction (D i) ≤ E)
    (outside : ∀ i, i ∉ s → C i = D i)
    {μ ν : Area (k+2)} (hμ : IsIntrinsicArea C s E μ) (hν : IsIntrinsicArea D s E ν)
    (mass : μ.mass = ν.mass) :
    PartI.area C (subspaceBall E) = PartI.area D (subspaceBall E) := by
  apply isArea_unique (PartI.area_spec C _)
  intro Z
  rw [PartI.area_spec D _ Z,mv_symm D Z _, mv_symm C Z _]
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by rw [rank]; positivity
  have he : intrinsicFor C s E (subspaceBall E) = intrinsicFor D s E (subspaceBall E) := by
    apply mul_left_cancel₀ hd
    rw [←intrinsic_ball_mass hμ, ←intrinsic_ball_mass hν,mass]
  have hB : (subspaceBall E).carrier ⊆ (E : Set _) := fun _ hx => hx.2
  rw [PartI.saturated_projection D s E rank new _ Z hB,
    PartI.saturated_projection C s E rank old _ Z hB,
    he,complementVolume_congr E outside Z]

end AFStability
