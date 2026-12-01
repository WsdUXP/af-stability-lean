import AFStability.GraphComponentCells

/-! Incidence of closed faces in the actual common polytopal fiber subdivision. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ} {J : Type*} [Fintype J] {C : J → Body n}
namespace PolytopeVertices

/-- A face label specifies a nonempty collection of vertices from each
summand, all required to maximize its support function. -/
def chartFace (P : PolytopeVertices C) (W : Submodule ℝ (Space n)) (v : Space n)
    (A : ∀ j, Finset (↥(P.nodes j))) : Set (Space n) :=
  {x | x ∈ W ∧ ∀ j, ∀ a ∈ A j, inner ℝ a.val (v+x) = homogeneousSupport (C j) (v+x)}

omit [Fintype J] in
theorem chartFace_inter (P : PolytopeVertices C) (W : Submodule ℝ (Space n)) (v : Space n)
    (A B : ∀ j, Finset (↥(P.nodes j))) [∀ j, DecidableEq (↥(P.nodes j))] :
    P.chartFace W v A ∩ P.chartFace W v B = P.chartFace W v (fun j => A j ∪ B j) := by
  ext x
  simp only [chartFace,mem_inter_iff,mem_setOf_eq,Finset.mem_union]
  constructor
  · rintro ⟨⟨hx,ha⟩,_,hb⟩
    exact ⟨hx, fun j a h => h.elim (ha j a) (hb j a)⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun j a ha => h j a (Or.inl ha)⟩,hx,fun j a hb => h j a (Or.inr hb)⟩

theorem chartFace_eq_loss (P : PolytopeVertices C) (W : Submodule ℝ (Space n)) (v : Space n)
    (A : ∀ j, Finset (↥(P.nodes j))) :
    P.chartFace W v A = (W : Set (Space n)) ∩ {x | rowLoss (chartFaceRows P A) (v+x) = 0} := by
  ext x
  exact and_congr_right (fun _ => (mem_chartFaceRows P A (v+x)).symm)

omit [Fintype J] in
/-- A closed face meeting another cell cuts out a face in that cell. If an
interior point of a segment of the first cell belongs to the second, both
endpoints satisfy all the defining exposed-face equalities of the second. -/
theorem chartFace_inter_isExtreme (P : PolytopeVertices C) (W : Submodule ℝ (Space n)) (v : Space n)
    (A B : ∀ j, Finset (↥(P.nodes j))) (hne : ∀ j, (A j).Nonempty) :
    IsExtreme ℝ (P.chartFace W v A) (P.chartFace W v A ∩ P.chartFace W v B) := by
  refine ⟨inter_subset_left,?_⟩
  rintro x hx y hy w hw ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨hx,hx.1,?_⟩
  intro j z hz
  obtain ⟨p,hp⟩ := hne j
  have eq (s : Space n) (hs : s ∈ P.chartFace W v A) :
      inner ℝ p.val (v+s) = homogeneousSupport (C j) (v+s) := hs.2 j p hp
  have le (s : Space n) (hs : s ∈ P.chartFace W v A) : inner ℝ z.val (v+s) ≤ inner ℝ p.val (v+s) := by
    obtain ⟨m,_,hm,hmax⟩ := P.maxEq j (v+s)
    exact ((hmax _ z.property).trans_eq hm).trans_eq (eq s hs).symm
  have hl := le x hx
  have hl' := le y hy
  have hmid := (hw.2.2 j z hz).trans (eq _ hw.1).symm
  rw [← eq x hx]
  apply le_antisymm hl
  by_contra! hlt
  have hrepr : v+(a•x+b•y) = a•(v+x)+b•(v+y) := by
    simp only [smul_add]; rw [add_add_add_comm,← add_smul,hab,one_smul]
  rw [hrepr,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right] at hmid
  nlinarith only [hmid,mul_pos ha (sub_pos.mpr hlt),mul_nonneg hb.le (sub_nonneg.mpr hl')]

end PolytopeVertices
end AFStability.Graph
