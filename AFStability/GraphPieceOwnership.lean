import AFStability.GraphLabelledPieces
import AFStability.GraphPositivePieces

/-! No two distinct affine cells selected by the actual vertex labels can
contain the same relatively interior chart point. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n m : ℕ}

namespace LineDecomposition
theorem entire_line_parameter {F : Set (Space n)} (D : LineDecomposition F) {p : StraightPiece n}
    (hp : p ∈ D.pieces) {x : Space n} (hx : x ∈ F) : ∃ t : ℝ, p.point t = x := by
  rcases D.source _ hp with whole | ⟨y,d,rfl,_,split⟩
  · rw [whole,p.carrier_as_image] at hx
    exact ⟨hx.choose,hx.choose_spec.2⟩
  · rw [split] at hx
    rcases hx with ⟨s,_,rfl⟩ | ⟨s,_,rfl⟩
    · exact ⟨s,rfl⟩
    · exact ⟨-s,by simp [StraightPiece.point,StraightPiece.start,StraightPiece.axis]⟩
end LineDecomposition

namespace PolytopeVertices
variable {J : Type*} [Fintype J] {C : J → Body n} {P : PolytopeVertices C}
variable {W : Submodule ℝ (Space n)} {v : Dir n} {labels : Finset P.FaceLabel}
variable (Q : P.LabelledPieces W v labels)

theorem LabelledPieces.interior_label (A : labels) (p : StraightPiece n) (hp : p ∈ (Q.cell A).pieces)
    {s : ℝ} (hs : s ∈ interior p.domain) : P.maximumPattern (v.val+p.point s) = A.val := by
  classical
  obtain ⟨x,hx,he⟩ := (Q.realized A.val A.property).1
  have xF : x ∈ P.chartFace W v.val A.val := by
    refine ⟨hx,fun j y hy => ?_⟩
    rw [he] at hy
    exact (Finset.mem_filter.mp hy).2
  obtain ⟨r,hr⟩ := (Q.cell A).entire_line_parameter hp xF
  have face (t) (ht : t ∈ p.domain) : p.point t ∈ P.chartFace W v.val A.val :=
    (Q.cell A).subface hp (p.carrier_as_image ▸ ⟨t,ht,rfl⟩)
  funext j
  ext y
  constructor
  · intro act
    have act' : inner ℝ y.val (v.val+p.point s) = homogeneousSupport (C j) (v.val+p.point s) :=
      (Finset.mem_filter.mp act).2
    obtain ⟨z,hz,maxZ,_⟩ := P.maxEq j (v.val+x)
    let z' : ↥(P.nodes j) := ⟨z,hz⟩
    have zA : z' ∈ A.val j := by rw [he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,maxZ⟩
    let a := inner ℝ (z-y.val) (v.val+p.start)
    let b := inner ℝ (z-y.val) p.axis
    have eq (t : ℝ) : a+t*b = inner ℝ z (v.val+p.point t)-inner ℝ y.val (v.val+p.point t) := by
      simp only [a,b,StraightPiece.point,inner_sub_left,inner_add_right,real_inner_smul_right]; ring
    have zm (t) (ht : t ∈ p.domain) : inner ℝ z (v.val+p.point t) = homogeneousSupport (C j) (v.val+p.point t) :=
      (face t ht).2 j z' zA
    have nn (t) (ht : t ∈ p.domain) : 0 ≤ a+t*b := by
      obtain ⟨z₀,_,h₀,hm⟩ := P.maxEq j (v.val+p.point t)
      rw [eq,zm t ht]
      exact sub_nonneg.mpr ((hm y.val y.property).trans_eq h₀)
    have all := affine_zero_extend hs nn (by rw [eq,act',zm _ (interior_subset hs),sub_self]) r
    rw [eq,hr,maxZ] at all
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sub_eq_zero.mp all).symm⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(face _ (interior_subset hs)).2 j y h⟩

theorem LabelledPieces.open_unique {p q : StraightPiece n} (hp : p ∈ Q.pieces) (hq : q ∈ Q.pieces)
    {s t : ℝ} (hs : s ∈ interior p.domain) (ht : t ∈ interior q.domain)
    (same : p.point s = q.point t) : p = q := by
  obtain ⟨A,hA⟩ := Q.provenance hp
  obtain ⟨B,hB⟩ := Q.provenance hq
  have label : A = B := Subtype.ext (by rw [←Q.interior_label A p hA hs,←Q.interior_label B q hB ht,same])
  subst B
  exact (Q.cell A).open_unique p hA q hB s hs t ht same

end PolytopeVertices
end AFStability.Graph
