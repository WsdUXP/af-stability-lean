import AFStability.GraphLabelledPieces
import AFStability.GraphPositiveCell
import AFStability.GraphPositivePieces

/-! The entire ray, including its endpoint at parameter zero, lies in the
chart face determined by the complete exposed-face pattern at parameter one. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
variable {n m : ℕ} {C : Fin m → Body n} (P : PolytopeVertices C)
variable {E : Submodule ℝ (Space n)} {v : Dir n} {labels : Finset P.FaceLabel}

theorem LabelledPieces.full_ray (Q : P.LabelledPieces Eᗮ v labels) (hv : v.val ∈ E)
    {x d : Space n} (hp : StraightPiece.ray x d ∈ Q.pieces) :
    ∀ t ≥ (0:ℝ), x+t•d ∈ P.chartFace Eᗮ v.val (P.maximumPattern (chartDirection v (x+d)).val) := by
  let p := StraightPiece.ray x d
  let u := chartDirection v (x+d)
  obtain ⟨A,hA⟩ := Q.provenance hp
  have within := (Q.cell A).subface hA
  have realized := Q.realized A.val A.property
  obtain ⟨y,hy,he⟩ := realized.1
  have pop (j : Fin m) : (A.val j).Nonempty := by
    obtain ⟨s,hs,eq,_⟩ := P.maxEq j (v.val+y)
    rw [he]
    exact ⟨⟨s,hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
  let F := P.chartFace Eᗮ v.val (P.maximumPattern u.val)
  let f (t : ℝ) := x+t•d
  have map : Ioi (0 : ℝ) ⊆ f ⁻¹' F := by
    intro t ht
    have hu : (1:ℝ) ∈ interior p.domain := by simp [p,StraightPiece.domain]
    have ht' : t ∈ interior p.domain := by simpa [p,StraightPiece.domain] using ht
    have hpat := P.maximumPattern_of_exposed_eq (P.exposed_constant_in_piece hv pop within hu ht')
    have fixed : P.maximumPattern u.val = P.maximumPattern (chartDirection v (f t)).val := by
      simpa only [u,f,p,StraightPiece.point,StraightPiece.start,StraightPiece.axis,one_smul] using hpat
    have hx : f t ∈ Eᗮ := (within ⟨t,le_of_lt (show 0 < t from ht),rfl⟩).1
    change f t ∈ P.chartFace Eᗮ v.val (P.maximumPattern u.val)
    rw [fixed]
    refine ⟨hx,fun j s hs => ?_⟩
    exact (chartDirection_maximizes _ _ _ _ (chartDirection_ne hv hx)).mp (Finset.mem_filter.mp hs).2
  have op : IsClosed (f ⁻¹' F) := (P.chartFace_regular Eᗮ v.val _).1.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have all := closure_minimal map op
  rw [closure_Ioi] at all
  exact fun t ht => all ht

end AFStability.Graph.PolytopeVertices
