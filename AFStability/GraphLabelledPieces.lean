import AFStability.GraphLineDecomposition

/-! Enumerated pieces of all selected, realized one-dimensional chart
faces, their labels, their directions and their uniform endpoint bound. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
open scoped Classical Pointwise
variable {n : ℕ}

namespace LineDecomposition
variable {F : Set (Space n)} (D : LineDecomposition F)

theorem subface {p : StraightPiece n} (hp : p ∈ D.pieces) : p.carrier ⊆ F := by
  rw [D.cover]
  exact subset_iUnion_of_subset p (subset_iUnion_of_subset hp subset_rfl)

theorem axis_mem_span {p : StraightPiece n} (hp : p ∈ D.pieces) : p.axis ∈ Submodule.span ℝ (F-F) := by
  let V := Submodule.span ℝ (F-F)
  have ex : ∃ t > (0:ℝ), t ∈ p.domain := by
    cases p with
    | segment x d l hl => exact ⟨l,D.strict _ hp rfl,hl,le_rfl⟩
    | ray x d => exact ⟨1,zero_lt_one,(zero_le_one : (0:ℝ) ≤ 1)⟩
  have zero : (0 : ℝ) ∈ p.domain := by cases p with
    | segment _ _ _ l => exact ⟨le_rfl,l⟩
    | ray x d => exact (le_refl (0:ℝ))
  obtain ⟨t,ht,htp⟩ := ex
  have mem (s) (hs : s ∈ p.domain) : p.point s ∈ F :=
    D.subface hp (p.carrier_as_image ▸ mem_image_of_mem _ hs)
  have hd : p.point t-p.point 0 ∈ V := Submodule.subset_span ⟨_,mem _ htp,_,mem _ zero,rfl⟩
  have h := V.smul_mem t⁻¹ hd
  simpa only [StraightPiece.point,zero_smul,add_zero,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using h

end LineDecomposition

namespace PolytopeVertices
variable {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)
abbrev FaceLabel := (j : J) → Finset (↥(P.nodes j))

def RealizedOneFace (W : Submodule ℝ (Space n)) (v : Dir n) (A : P.FaceLabel) : Prop :=
  (∃ x ∈ W, A = P.maximumPattern (v.val+x)) ∧ Module.finrank ℝ (Submodule.span ℝ
    (P.chartFace W v.val A-P.chartFace W v.val A)) = 1

structure LabelledPieces (W : Submodule ℝ (Space n)) (v : Dir n) (labels : Finset P.FaceLabel) where
  cell : ∀ A : labels, LineDecomposition (P.chartFace W v.val A.val)
  realized : ∀ A ∈ labels, P.RealizedOneFace W v A

def realizedFaces (W : Submodule ℝ (Space n)) (v : Dir n) (labels : Finset P.FaceLabel)
    (actual : ∀ A ∈ labels, P.RealizedOneFace W v A) : P.LabelledPieces W v labels where
  realized := actual
  cell A := by
    have h := actual A.val A.property
    let x := h.1.choose
    have hx := h.1.choose_spec.1
    have he := h.1.choose_spec.2
    have mem : x ∈ P.chartFace W v.val A.val := by
      refine ⟨hx,fun j u hu => ?_⟩
      rw [he] at hu
      exact (Finset.mem_filter.mp hu).2
    exact (P.chartFace_lineShape W v.val A.val ⟨x,mem⟩ h.2).decompose

namespace LabelledPieces
variable {P} {W : Submodule ℝ (Space n)} {v : Dir n} {labels : Finset P.FaceLabel}
variable (Q : P.LabelledPieces W v labels)

def pieces : Finset (StraightPiece n) := Finset.univ.biUnion (fun A => (Q.cell A).pieces)

omit [Fintype J] in
theorem provenance {p : StraightPiece n} (hp : p ∈ Q.pieces) : ∃ A : labels, p ∈ (Q.cell A).pieces := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
  exact ⟨j,hj⟩

omit [Fintype J] in
theorem unit {p : StraightPiece n} (hp : p ∈ Q.pieces) : ‖p.axis‖ = 1 := by
  obtain ⟨A,hA⟩ := Q.provenance hp
  exact (Q.cell A).unit p hA

omit [Fintype J] in
theorem strict {p : StraightPiece n} (hp : p ∈ Q.pieces) (hs : p.bounded = true) : 0 < p.length := by
  obtain ⟨A,hA⟩ := Q.provenance hp
  exact (Q.cell A).strict p hA hs

theorem axis_mem_lineAxes {p : StraightPiece n} (hp : p ∈ Q.pieces) : p.axis ∈ P.lineAxes W := by
  obtain ⟨A,hA⟩ := Q.provenance hp
  have real := Q.realized A.val A.property
  obtain ⟨x,hx,he⟩ := real.1
  exact P.axis_mem_lineAxes hx he real.2 ((Q.cell A).axis_mem_span hA) ((Q.cell A).unit _ hA)

theorem card_le : Q.pieces.card ≤ 2*Fintype.card P.FaceLabel := calc
  _ ≤ ∑ A : labels, (Q.cell A).pieces.card := Finset.card_biUnion_le
  _ ≤ ∑ _ : labels, 2 := Finset.sum_le_sum (fun i _ => (Q.cell i).card)
  _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 labels.card_le_univ

theorem vertex_count : (ChartNetwork.endpoints Q.pieces).card ≤ 4*Fintype.card P.FaceLabel := by
  have h := ChartNetwork.endpoints_card Q.pieces
  have H := Q.card_le
  omega

end LabelledPieces

set_option maxHeartbeats 1400000 in
/-- All geometric endpoints of every realization, including the centers
used to split whole lines, obey one radius bound for fixed outside bodies. -/
theorem labelled_vertex_radius (W : Submodule ℝ (Space n)) :
    ∃ B ≥ (0:ℝ), ∀ (v : Dir n) (labels : Finset P.FaceLabel) (Q : P.LabelledPieces W v labels)
      (x : Space n), x ∈ ChartNetwork.endpoints Q.pieces → ‖x‖ ≤ B := by
  obtain ⟨B,hB,vertices⟩ := P.uniform_face_vertices W
  obtain ⟨M,hM,anchors⟩ := P.uniform_face_anchors W
  refine ⟨max B M,hB.trans (le_max_left _ _),?_⟩
  intro v labels Q x hx
  obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨A,hA⟩ := Q.provenance hp
  have real := Q.realized A.val A.property
  obtain ⟨z,hz,hpattern⟩ := real.1
  have both := (Q.cell A).source p hA
  rcases both with exactFace | ⟨y,d,ray,orth,split⟩
  · have populated (j : J) : (A.val j).Nonempty := by
      obtain ⟨t,ht,hmax,_⟩ := P.maxEq j (v.val+z)
      rw [hpattern]
      exact ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax⟩⟩
    apply (vertices v A.val populated x _).trans (le_max_left _ _)
    rw [exactFace]
    exact p.ends_extreme ((Q.cell A).unit _ hA) ((StraightPiece.endSet_mem p x).mp hx)
  · subst p
    have he : x = y := by simpa [StraightPiece.endSet] using hx
    subst x
    have hy : y ∈ P.chartFace W v.val A.val := (Q.cell A).subface hA
      ⟨0,(le_refl (0:ℝ)),by simp⟩
    have hd := (Q.cell A).axis_mem_span hA
    have rank := real.2
    have hn : ‖d‖ = 1 := (Q.cell A).unit (.ray y d) hA
    have dne : d ≠ 0 := by intro h;simp [h] at hn
    rw [P.chartFace_direction W v.val z hz A.val hpattern] at hd rank
    have eq : ℝ ∙ d = P.faceDirection W A.val :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
        (by rw [show Module.finrank ℝ (P.faceDirection W A.val) = 1 from rank,finrank_span_singleton dne])
    apply (anchors v A.val y hy _).trans (le_max_right _ _)
    rw [←eq]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro w hw
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [real_inner_smul_right,orth]

end PolytopeVertices
end AFStability.Graph
