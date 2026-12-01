import AFStability.RegularRefinement
import AFStability.PatchSimplicity
import AFPart2.BlockPositivity
import AFPart2.InnerPolytope
import AFPart2.FaceEstimates

/-! A common simple refinement can be required to have any finitely many
prescribed unit directions among its actual facet normals. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ}

theorem polytope_with_facet (u : Dir n) : ∃ P : Body n, isPoly P ∧ u ∈ facetNormals P := by
  let E := faceSpace u
  obtain ⟨P,hP,_,hPE,dir,_⟩ := innerPolytopeApproximation (subspaceBall E)
    (show (0 : Space n) ∈ (subspaceBall E).carrier from ⟨Metric.mem_closedBall_self zero_le_one,E.zero_mem⟩)
  have orth (x : Space n) (hx : x ∈ P.carrier) : linearFn x u = 0 := by
    have mem : x ∈ (ℝ ∙ u.val)ᗮ := (hPE hx).2
    exact (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).mp mem _ (Submodule.mem_span_singleton_self _))
  obtain ⟨x,hx,he⟩ := exists_supportPoint P u
  have hs : supportFn P u = 0 := he.symm.trans (orth x hx)
  have face : faceAt P u = P.carrier := Set.ext fun y => ⟨And.left,fun hy => ⟨hy,(orth y hy).trans hs.symm⟩⟩
  refine ⟨P,hP,?_⟩
  change Module.finrank ℝ (Submodule.span ℝ (faceAt P u - faceAt P u))+1=n
  rw [face]
  change Module.finrank ℝ (direction P)+1=n
  rw [dir,direction_subspaceBall]
  have hn : u.val ≠ 0 := by
    intro h
    have unit : ‖u.val‖=1 := by simp
    simp [h] at unit
  have hr := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,finrank_euclideanSpace_fin] at hr
  change Module.finrank ℝ (ℝ ∙ u.val)ᗮ+1=n
  omega

theorem marked_refinement {ι : Type*} [Fintype ι] (C : ι → Body n)
    (poly : ∀ i, isPoly (C i)) (marks : Finset (Dir n)) :
    ∃ R : Body n, simple R ∧ 0 ∈ interior R.carrier ∧ R ≤ ball n ∧
      (∀ i, refines R (C i)) ∧ ∀ u ∈ marks, u ∈ facetNormals R := by
  classical
  choose P hP hfac using polytope_with_facet (n:=n)
  let D : ι ⊕ ↥marks → Body n := Sum.elim C (fun m => P m.val)
  obtain ⟨R,hs,h0,hball,ref⟩ := Quantitative.finiteRefinement (regular_refinements n) D
    (fun i => by cases i with | inl i => exact poly i | inr m => exact hP m.val)
  refine ⟨R,hs,h0,hball,fun i => ref (.inl i),fun u hu => ?_⟩
  exact Quantitative.facet_subset_of_refining_simple hs (ref (.inr ⟨u,hu⟩)) (hfac u)

end AFStability.Graph
