import AFStability.GraphCellDirections
import AFStability.GraphVanishing
import AFStability.GraphFiniteWeights

/-! A nonzero ambient mixed-face coefficient forces the transverse chart
cell through an interior spherical edge point to be one-dimensional. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
open scoped Pointwise
variable {n k : ℕ} {J : Type*}

namespace PolytopeVertices
variable {C : J → Body n} (P : PolytopeVertices C)

theorem maximumPattern_smul (q : Space n) (t : ℝ) (ht : 0 < t) :
    P.maximumPattern (t • q) = P.maximumPattern q := by
  classical
  funext j
  ext p
  simp only [maximumPattern,Finset.mem_filter,Finset.mem_univ,true_and,
    real_inner_smul_right,homogeneousSupport_smul _ _ ht.le,mul_right_inj' ht.ne']

/-- All convex combinations of the active vertices remain contact points
in every direction of the closed affine cell, including its boundary. -/
theorem contact_on_cell (W : Submodule ℝ (Space n)) (v : Space n) (u : Dir n)
    (j : J) {p : Space n} (hp : p ∈ (exposedBody (C j) u).carrier) {z : Space n}
    (hz : z ∈ P.chartFace W v (P.maximumPattern u.val)) :
    inner ℝ p (v+z) = homogeneousSupport (C j) (v+z) := by
  classical
  let c := homogeneousSupport (C j) (v+z)
  let H := {p : Space n | inner ℝ p (v+z) = c}
  have cv : Convex ℝ H := by
    intro x hx y hy a b _ _ hsum
    change inner ℝ (a•x+b•y) (v+z) = c
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hx,hy,← add_mul,hsum,one_mul]
  have sub : (P.activeNodes j u : Set (Space n)) ⊆ H := by
    intro p hp
    obtain ⟨pn,pa⟩ := Finset.mem_filter.mp (show p ∈ (P.nodes j).filter _ from hp)
    apply hz.2 j ⟨p,pn⟩
    simpa [maximumPattern] using pa
  exact convexHull_min sub cv (P.exposed_hull_active j u ▸ hp)

theorem cell_perpendicular_exposed (W : Submodule ℝ (Space n)) (v : Space n) (u : Dir n) (j : J) :
    let F := P.chartFace W v (P.maximumPattern u.val)
    direction (exposedBody (C j) u) ≤ (Submodule.span ℝ (F-F))ᗮ := by
  let F := P.chartFace W v (P.maximumPattern u.val)
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,q,hq,rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro d hd
  have sub : Submodule.span ℝ (F-F) ≤ (ℝ ∙ (p-q))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,x,hx,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have cz := (P.contact_on_cell W v u j hp hz).trans (P.contact_on_cell W v u j hq hz).symm
    have cx := (P.contact_on_cell W v u j hp hx).trans (P.contact_on_cell W v u j hq hx).symm
    simp only [inner_add_right] at cz cx
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    linarith
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sub hd)

end PolytopeVertices

private theorem face_perp_normal (K : Body n) (u : Dir n) :
    direction (exposedBody K u) ≤ (ℝ ∙ u.val)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  exact (inner_sub_left _ _ _).trans (sub_eq_zero.mpr (hx.2.trans hy.2.symm))

/-- If the ambient edge coefficient is nonzero and the point is transverse,
a second independent transverse tangent would force all exposed bodies
into a common space of codimension at least three. -/
theorem finite_chart_rank_le_one (E : Submodule ℝ (Space (k+2))) (v : Space (k+2))
    (C : Refs k) (B : J → Body (k+2)) (P : PolytopeVertices B) (u : Dir (k+2))
    (away : u.val ∉ Eᗮ)
    (slots : ∀ i, direction (exposedBody (C i) u) ≤ E ∨ ∃ j, C i = B j)
    (plane : Submodule ℝ (Space (k+2))) (rk : Module.finrank ℝ plane = 2)
    (nz : projectedEdgeVolume plane (fun i => exposedBody (C i) u) ≠ 0) :
    let F := P.chartFace Eᗮ v (P.maximumPattern u.val)
    Module.finrank ℝ (Submodule.span ℝ (F-F)) ≤ 1 := by
  let F := P.chartFace Eᗮ v (P.maximumPattern u.val)
  let D := Submodule.span ℝ (F-F)
  have incl : D ≤ Eᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Eᗮ.sub_mem hx.1 hy.1
  have un : u.val ∉ D := fun h => away (incl h)
  have n0 : u.val ≠ 0 := fun h => away (by rw [h]; exact Eᗮ.zero_mem)
  let N := D ⊔ ℝ ∙ u.val
  have dim : Module.finrank ℝ N = Module.finrank ℝ D+1 := by
    have h := D.finrank_sup_add_finrank_inf_eq (ℝ ∙ u.val)
    rw [(Submodule.disjoint_span_singleton_of_notMem un).eq_bot,finrank_span_singleton n0] at h
    simpa [N] using h
  change Module.finrank ℝ D ≤ 1
  by_contra! h
  apply nz
  apply projectedEdgeVolume_zero_of_three_normals plane rk _ N (by omega)
  intro i x hx
  have left : x ∈ Dᗮ := by
    rcases slots i with localSlot|⟨j,hj⟩
    · exact (Submodule.orthogonal_le incl) (by simpa using localSlot hx)
    · rw [hj] at hx
      exact P.cell_perpendicular_exposed Eᗮ v u j hx
  have right := face_perp_normal (C i) u hx
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  obtain ⟨d,hd,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  simp only [inner_add_left,(Submodule.mem_orthogonal _ _).mp left d hd,
    (Submodule.mem_orthogonal _ _).mp right z hz,add_zero]

end AFStability.Graph
