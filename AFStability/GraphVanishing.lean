import AFStability.GraphEquatorialWeight

/-! A projected edge coefficient vanishes as soon as the reference faces
span fewer than n−2 dimensions. The two-dimensional disk test turns this
into the rank criterion of Part I. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

theorem projectedEdgeVolume_zero_of_rank_lt (P : Submodule ℝ (Space (k+2)))
    (hP : Module.finrank ℝ P = 2) (T : Refs k) (U : Submodule ℝ (Space (k+2)))
    (faces : ∀ i, direction (T i) ≤ U) (low : Module.finrank ℝ U < k) :
    projectedEdgeVolume P T = 0 := by
  let i : Fin k := ⟨0,by omega⟩
  by_contra nonzero
  have choose_ne : (Nat.choose (k+2) 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show 2 ≤ k+2 by omega)).ne'
  have nz : mv T (subspaceBall P) (subspaceBall P) ≠ 0 := by
    rw [disk_volume_factor P hP T i]
    exact div_ne_zero (mul_ne_zero (planeDiskArea_ne_zero P hP i) nonzero) choose_ne
  have hd := ((PartI.dimension_criterion k T _ _).2.mp
    (lt_of_le_of_ne (PartI.nonnegative T _ _) nz.symm) Finset.univ).1
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  have sub : blockSpace T Finset.univ ≤ U := iSup₂_le (fun i _ => faces i)
  exact low.not_ge (hd.trans (Submodule.finrank_mono sub))

theorem projectedEdgeVolume_zero_of_three_normals (P : Submodule ℝ (Space (k+2)))
    (hP : Module.finrank ℝ P = 2) (T : Refs k) (N : Submodule ℝ (Space (k+2)))
    (normals : 3 ≤ Module.finrank ℝ N) (faces : ∀ i, direction (T i) ≤ Nᗮ) :
    projectedEdgeVolume P T = 0 := by
  apply projectedEdgeVolume_zero_of_rank_lt P hP T Nᗮ faces
  have h := N.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h
  omega

end AFStability.Graph
