import AFStability.GraphEquatorialWeight

/-! The projected mixed face volume is nonnegative, so the real edge
coefficient is the density of a positive arclength measure. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k : ℕ}

theorem planeDiskArea_pos (P : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ P = 2) :
    0 < planeDiskArea P := by
  let e : Space 2 ≃ₗᵢ[ℝ] P := ((stdOrthonormalBasis ℝ P).reindex (finCongr rank)).repr.symm
  let B := ball 2
  have he : Subtype.val ⁻¹' (subspaceBall P).carrier = e '' B.carrier := by
    ext x; constructor
    · intro h
      refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
      change dist (e.symm x) 0 ≤ 1
      rw [dist_zero_right,e.symm.norm_map]
      simpa only [Metric.mem_closedBall,dist_zero_right] using h.1
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,(e y).property⟩
      change dist (e y).val 0 ≤ 1
      rw [dist_zero_right]
      change ‖e y‖ ≤ 1
      rw [e.norm_map]
      simpa [B,ball,Metric.mem_closedBall] using hy
  let T : Refs 0 := fun _ => B
  have hc : Critical T := by intro I hI; obtain ⟨i,_⟩ := hI; exact Fin.elim0 i
  have hp := PartI.ball_positive T hc
  change 0 < polarization volume [B.carrier,B.carrier] at hp
  have tr := polarization_isometry e [B.carrier,B.carrier]
  unfold planeDiskArea
  rw [he]
  simpa only [List.map_cons,List.map_nil] using tr.symm ▸ hp

theorem projectedEdgeVolume_nonneg (P : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ P = 2)
    (T : Refs k) (i : Fin k) : 0 ≤ projectedEdgeVolume P T := by
  have h := PartI.nonnegative T (subspaceBall P) (subspaceBall P)
  rw [disk_volume_factor P rank T i] at h
  have hc : 0 < (Nat.choose (k+2) 2 : ℝ) := by exact_mod_cast Nat.choose_pos (show 2 ≤ k+2 by omega)
  have hh := (le_div_iff₀ hc).mp h
  rw [zero_mul] at hh
  exact (mul_nonneg_iff_of_pos_left (planeDiskArea_pos P rank)).mp hh
end AFStability.Graph
