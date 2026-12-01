import AFStability.GraphCells
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The actual common polyhedral subdivision of the affine chart `v + W`,
for finitely many fixed reference polytopes. The cells cover the whole chart;
their finite descriptions and the bound on their vertices are uniform in `v`. -/
noncomputable section
open AFPart2.Geometry Set
namespace AFStability.Graph
variable {n : ℕ} {J : Type*} [Fintype J]

structure PolytopeVertices (C : J → Body n) where
  nodes : J → Finset (Space n)
  nonempty : ∀ j, (nodes j).Nonempty
  inside : ∀ j y, y ∈ nodes j → y ∈ (C j).carrier
  maxEq : ∀ j x, ∃ y ∈ nodes j, inner ℝ y x = homogeneousSupport (C j) x ∧
    ∀ z ∈ nodes j, inner ℝ z x ≤ inner ℝ y x

/-- A fixed finite vertex set represents each support function on the
whole ambient space, including the zero direction. -/
def verticesOfPoly (C : J → Body n) (hp : ∀ j, isPoly (C j)) : PolytopeVertices C := by
  classical
  choose V hV using hp
  have hn j : (V j).Nonempty := by
    by_contra he
    have H := (C j).nonempty'
    rw [hV,Finset.not_nonempty_iff_eq_empty.mp he] at H
    simp at H
  refine ⟨V,hn,fun j y hy => hV j ▸ subset_convexHull _ _ hy,?_⟩
  intro j x
  obtain ⟨y,hy,hh⟩ := (V j).exists_max_image (fun z => inner ℝ z x) (hn j)
  refine ⟨y,hy,?_,hh⟩
  let L := (innerSL ℝ x).toLinearMap
  have hhalf : (C j).carrier ⊆ {w | L w ≤ inner ℝ y x} := by
    rw [hV]
    apply convexHull_min _ (convex_halfSpace_le L.isLinear _)
    intro z hz
    change inner ℝ x z ≤ inner ℝ y x
    rw [real_inner_comm]
    exact hh z hz
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨y,hV j ▸ subset_convexHull _ _ hy,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (real_inner_comm x w).le.trans (hhalf hw)

namespace PolytopeVertices
variable {C : J → Body n} (P : PolytopeVertices C)
abbrev Choices := (j : J) → ↥(P.nodes j)
abbrev Row := (j : J) × (↥(P.nodes j) × ↥(P.nodes j))

def cell (W : Submodule ℝ (Space n)) (v : Space n) (p : P.Choices) : Set W :=
  {x | ∀ j, inner ℝ (p j).val (v+x.val) = homogeneousSupport (C j) (v+x.val)}

omit [Fintype J] in
/-- The same finite set of labels covers each chart as `v` varies. -/
theorem covers (W : Submodule ℝ (Space n)) (v : Space n) (x : W) :
    ∃ p : P.Choices, x ∈ P.cell W v p := by
  choose y hy hm _ using fun j => P.maxEq j (v+x.val)
  exact ⟨fun j => ⟨y j,hy j⟩,hm⟩

def slope (W : Submodule ℝ (Space n)) (i : P.Row) : W := W.orthogonalProjection (i.2.1.val-i.2.2.val)
def offset (v : Space n) (i : P.Row) := inner ℝ (i.2.2.val-i.2.1.val) v

def rows (p : P.Choices) : Finset P.Row := by
  classical
  exact Finset.univ.filter fun i => i.2.2 = p i.1

omit [Fintype J] in
private theorem affine_pair (W : Submodule ℝ (Space n)) (v : Space n) (i : P.Row) (x : W) :
    inner ℝ x (P.slope W i) ≤ P.offset v i ↔
      inner ℝ i.2.1.val (v+x.val) ≤ inner ℝ i.2.2.val (v+x.val) := by
  have h := W.inner_orthogonalProjection_eq_of_mem_right x (i.2.1.val-i.2.2.val)
  rw [real_inner_comm, slope,h,offset]
  simp only [inner_sub_left,inner_add_right]
  constructor <;> intro H <;> linarith

/-- In each chart only the offsets change. The normals in the halfspace
presentation are projections of fixed vertex differences. -/
theorem cell_eq (W : Submodule ℝ (Space n)) (v : Space n) (p : P.Choices) :
    P.cell W v p = polyhedralCell (P.slope W) (P.rows p) (P.offset v) := by
  ext x
  constructor
  · intro hx i hi
    have hrow : i.2.2 = p i.1 := (Finset.mem_filter.mp hi).2
    apply (P.affine_pair W v i x).mpr
    obtain ⟨y,hy,he,hm⟩ := P.maxEq i.1 (v+x.val)
    rw [hrow,hx i.1,← he]
    exact hm _ i.2.1.property
  · intro hx j
    obtain ⟨y,hy,he,hm⟩ := P.maxEq j (v+x.val)
    refine le_antisymm ((hm _ (p j).property).trans_eq he) ?_
    let i : P.Row := ⟨j,⟨⟨y,hy⟩,p j⟩⟩
    have hi : i ∈ P.rows p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    rw [← he]
    exact (P.affine_pair W v i x).mp (hx i hi)

/-- All finite vertices of full chart cells lie in a fixed ball, even as the
intrinsic direction crosses walls of the normal fan. -/
theorem uniform_cell_vertices (W : Submodule ℝ (Space n)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (v : Dir n) (p : P.Choices) (x : W),
      x ∈ (P.cell W v.val p).extremePoints ℝ → ‖x‖ ≤ R := by
  classical
  obtain ⟨K,hK,hh⟩ := uniform_vertex_radius (P.slope W)
  let M := ∑ i : P.Row, ‖i.2.2.val-i.2.1.val‖
  refine ⟨Real.sqrt (K*M^2),Real.sqrt_nonneg _,?_⟩
  intro v p x hx
  rw [P.cell_eq] at hx
  have hb (i : P.Row) (_ : i ∈ P.rows p) : |P.offset v.val i| ≤ M := by
    let y := i.2.2.val-i.2.1.val
    have hv : ‖v.val‖ = 1 := by simp
    have hu := real_inner_le_norm y v.val
    have hl := real_inner_le_norm (-y) v.val
    have h : |inner ℝ y v.val| ≤ ‖y‖ := abs_le.mpr ⟨by simpa [hv,inner_neg_left] using (neg_le_neg hl),by simpa [hv] using hu⟩
    exact h.trans (Finset.single_le_sum (f := fun i : P.Row => ‖i.2.2.val-i.2.1.val‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hK (sq_nonneg _))).mpr (hh _ _ _ hb x hx)

end PolytopeVertices
end AFStability.Graph
