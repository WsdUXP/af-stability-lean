import AFStability.GraphLineCells

/-! Simultaneous finite enumeration of the segments, rays and their endpoints
in any selection of one-dimensional positive chart faces. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

namespace StraightPiece
def endSet : StraightPiece n → Finset (Space n) := by
  classical
  exact fun P => match P with
    | .segment x d l _ => {x,x+l•d}
    | .ray x _ => {x}
@[simp] theorem endSet_mem (P : StraightPiece n) (x : Space n) : x ∈ P.endSet ↔ x ∈ P.ends := by
  cases P <;> simp [endSet,ends]
theorem endSet_card (P : StraightPiece n) : P.endSet.card ≤ 2 := by
  classical
  cases P with
  | segment x d l h => exact (Finset.card_insert_le _ _).trans (by simp)
  | ray x d => simp [endSet]
end StraightPiece

theorem LineShape.finite_pieces {A : Set (Space n)} (h : LineShape A) :
    ∃ S : Finset (StraightPiece n), S.card ≤ 2 ∧
      (∀ s ∈ S, ‖s.axis‖ = 1) ∧ A = ⋃ s ∈ S, s.carrier := by
  classical
  cases h with
  | segment x d l hd hl he => exact ⟨{.segment x d l hl.le},by simp,by simpa [StraightPiece.axis] using hd,by simpa using he⟩
  | ray x d hd he => exact ⟨{.ray x d},by simp,by simpa [StraightPiece.axis] using hd,by simpa using he⟩
  | line x d hd hper he =>
    let p : StraightPiece n := .ray x d
    let q : StraightPiece n := .ray x (-d)
    refine ⟨{p,q},(Finset.card_insert_le _ _).trans (by simp),?_,?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hd
      · rw [Finset.mem_singleton.mp hs]; simpa [q,StraightPiece.axis] using hd
    · simpa [p,q] using he

namespace PolytopeVertices
open scoped Pointwise Classical
variable {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

/-- The factor 2 permits the split of a whole-line cell. The uniform
cardinality bound only uses the fixed finite vertex labels. The final bound
counts all distinct finite endpoints after those subdivisions. -/
theorem enumerate_one_faces (W : Submodule ℝ (Space n)) (v : Space n)
    (labels : Finset ((j : J) → Finset (↥(P.nodes j))))
    (nonempty : ∀ A ∈ labels, (P.chartFace W v A).Nonempty)
    (rank : ∀ A ∈ labels, Module.finrank ℝ (Submodule.span ℝ (P.chartFace W v A - P.chartFace W v A)) = 1) :
    ∃ (S : Finset (StraightPiece n)) (V : Finset (Space n)),
      S.card ≤ 2 * Fintype.card ((j : J) → Finset (↥(P.nodes j))) ∧
      V.card ≤ 4 * Fintype.card ((j : J) → Finset (↥(P.nodes j))) ∧
      (∀ p ∈ S, ‖p.axis‖ = 1) ∧ (⋃ A ∈ labels, P.chartFace W v A) = ⋃ p ∈ S, p.carrier ∧
      (∀ x, x ∈ V ↔ ∃ p ∈ S, x ∈ p.ends) := by
  classical
  choose pieces card unit sets using fun A : ↥labels =>
    (P.chartFace_lineShape W v A.val (nonempty _ A.property) (rank _ A.property)).finite_pieces
  let S := Finset.univ.biUnion pieces
  let V := S.biUnion StraightPiece.endSet
  have num : S.card ≤ 2 * Fintype.card ((j : J) → Finset (↥(P.nodes j))) := calc
    _ ≤ ∑ A : ↥labels, (pieces A).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ↥labels, 2 := Finset.sum_le_sum (fun i _ => card i)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 labels.card_le_univ
  have nv : V.card ≤ 4 * Fintype.card ((j : J) → Finset (↥(P.nodes j))) := calc
    _ ≤ ∑ p ∈ S, p.endSet.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum (fun p _ => p.endSet_card)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      change S.card * 2 ≤ 4 * Fintype.card ((j : J) → Finset (↥(P.nodes j)))
      omega
  refine ⟨S,V,num,nv,?_,?_,?_⟩
  · intro p hp
    obtain ⟨A,_,hA⟩ := Finset.mem_biUnion.mp hp
    exact unit A p hA
  · ext x
    simp only [mem_iUnion,exists_prop]
    constructor
    · rintro ⟨A,hA,hx⟩
      have h := hx
      rw [sets ⟨A,hA⟩] at h
      obtain ⟨p,hp,hx'⟩ := (by simpa only [mem_iUnion,exists_prop] using h : ∃ p ∈ pieces ⟨A,hA⟩, x ∈ p.carrier)
      exact ⟨p,Finset.mem_biUnion.mpr ⟨⟨A,hA⟩,Finset.mem_univ _,hp⟩,hx'⟩
    · rintro ⟨p,hp,hx⟩
      obtain ⟨A,_,hA⟩ := Finset.mem_biUnion.mp hp
      exact ⟨A.val,A.property,(sets A).symm ▸ mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hA,hx⟩⟩⟩
  · intro x; simp [V]
end PolytopeVertices
end AFStability.Graph
