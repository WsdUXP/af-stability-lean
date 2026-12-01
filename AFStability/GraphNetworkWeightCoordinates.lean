import AFStability.GraphChartReplacementWeight
import AFStability.GraphPieceOwnership
import AFStability.GraphActualNetworks
import AFStability.GraphMarkedWeights
import AFStability.GraphPieceParameters

/-! Spherical planes and affine-face data in the interiors of actual positive
network pieces. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
variable {n m : ℕ}

theorem chartDirection_of_positive (v u : Dir n) (x : Space n) (r : ℝ) (hr : 0 < r)
    (hu : u.val = r • (v.val+x)) : chartDirection v x = u := by
  have hn := congrArg norm hu
  rw [norm_smul,Real.norm_of_nonneg hr.le,show ‖u.val‖=1 by simp] at hn
  have ne : ‖v.val+x‖ ≠ 0 := by intro h; rw [h,mul_zero] at hn; exact one_ne_zero hn
  have inv : ‖v.val+x‖⁻¹ = r := by field_simp [ne]; linarith
  apply Subtype.ext
  simpa [chartDirection,dif_neg (norm_ne_zero_iff.mp ne),inv] using hu.symm

theorem network_chart_plane {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)}
    (N : AffineFiberNetworks E atoms) (μ : Area n) (i : atoms) (j : N.S i ⊕ N.R i) :
    let A := N.directions μ
    let L := (N.net i).line j
    arcPlane (A.sourceDir ⟨i,j⟩) (A.sourceTangent ⟨i,j⟩) =
      (lineFacePlane (i.val.val+L.origin) L.axis)ᗮ := by
  intro A L
  let v := i.val.val
  let M := lineFacePlane (v+L.origin) L.axis
  let P := arcPlane (A.sourceDir ⟨i,j⟩) (A.sourceTangent ⟨i,j⟩)
  have vn : ‖v‖ = 1 := by simp [v]
  have vp : inner ℝ v L.origin = 0 := N.perp.origin i j
  have va : inner ℝ v L.axis = 0 := N.perp.axis i j
  have pne : v+L.origin ≠ 0 := by
    intro h
    have hh := congrArg (inner ℝ v) h
    simp [inner_add_right,vp,vn] at hh
  have ane : L.axis ≠ 0 := by
    intro h; have hh := L.unit; rw [h,norm_zero] at hh; exact zero_ne_one hh
  have pa : inner ℝ (v+L.origin) L.axis = 0 := by rw [inner_add_left,va,L.perpendicular,add_zero]
  have mr := lineFacePlane_rank _ _ pne ane pa
  have mr' := M.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at mr'
  have p_mem : v+L.origin ∈ Mᗮ := (Submodule.mem_orthogonal _ _).mpr (fun z hz =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz.1)
  have axis_mem : L.axis ∈ Mᗮ := (Submodule.mem_orthogonal _ _).mpr (fun z hz =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz.2)
  have base_mem : L.base v ∈ Mᗮ := Mᗮ.smul_mem _ p_mem
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Mᗮ.add_mem (Mᗮ.smul_mem _ base_mem) (Mᗮ.smul_mem _ axis_mem)
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Mᗮ.add_mem (Mᗮ.smul_mem _ base_mem) (Mᗮ.smul_mem _ axis_mem)
  · rw [arcPlane_rank]
    change Module.finrank ℝ M+2=n at mr
    change Module.finrank ℝ Mᗮ ≤ 2
    omega

namespace PolytopeVertices.LabelledPieces
variable {C : Fin m → Body n} {P : PolytopeVertices C} {E : Submodule ℝ (Space n)} {v : Dir n}
    {labels : Finset P.FaceLabel} (Q : P.LabelledPieces Eᗮ v labels)

/-- All slots have faces orthogonal to the line direction throughout a marked
piece, including on the two open halves when a whole line was split. -/
theorem piece_face_data {p : StraightPiece n} (hp : p ∈ Q.pieces) (hv : v.val ∈ E)
    {t : ℝ} (ht : t ∈ interior p.domain) :
    p.weightAt Eᗮ C v t = p.actualWeight Eᗮ C v ∧
    ∀ j, ∀ x ∈ (exposedBody (C j) (chartDirection v (p.point t))).carrier,
      ∀ y ∈ (exposedBody (C j) (chartDirection v (p.point t))).carrier, inner ℝ (x-y) p.axis = 0 := by
  classical
  obtain ⟨A,hA⟩ := Q.provenance hp
  obtain ⟨z,_,he⟩ := (Q.realized A.val A.property).1
  have nonempty (j) : (A.val j).Nonempty := by
    obtain ⟨x,hx,hm,_⟩ := P.maxEq j (v.val+z)
    exact ⟨⟨x,hx⟩,by simp [he,PolytopeVertices.maximumPattern,hm]⟩
  have sub := (Q.cell A).subface hA
  refine ⟨P.piece_weight_constant hv nonempty sub (Q.strict hp) ht,?_⟩
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht)
  let t' := t+ε/2
  have ht' : t' ∈ interior p.domain := ball (by
    simp only [Metric.mem_ball,Real.dist_eq,t',add_sub_cancel_left,abs_of_pos (half_pos hε)]
    linarith)
  have cert (s : ℝ) (hs : s ∈ interior p.domain) :
      ∃ c > (0:ℝ), (chartDirection v (p.point s)).val = c • ((v.val+p.start)+s•p.axis) := by
    have mem : p.point s ∈ p.carrier := p.carrier_as_image ▸ mem_image_of_mem _ (interior_subset hs)
    have ne := chartDirection_ne hv (sub mem).1
    refine ⟨_,inv_pos.mpr (norm_pos_iff.mpr ne),?_⟩
    rw [chartDirection,dif_neg ne]
    simp only [StraightPiece.point,add_assoc]
  obtain ⟨c,hc,ct⟩ := cert t ht
  obtain ⟨b,hb,bt⟩ := cert t' ht'
  intro j
  apply parallel_of_equal_chart_faces (C j) (v.val+p.start) p.axis _ (chartDirection v (p.point t')) t t' c b hc hb
    (by change t ≠ t+ε/2; linarith) ct bt
  exact P.exposed_constant_in_piece hv nonempty sub ht ht' j

end PolytopeVertices.LabelledPieces
end AFStability.Graph
