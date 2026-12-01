import AFStability.GraphFaceIncidence
import AFPart2.FaceDescent
import AFPart2.InnerPolytope
import Mathlib.Analysis.Convex.KreinMilman

/-! The finite polytope labels determine the actual exposed-face bodies, not
just their support numbers. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
variable {n : ℕ} {J : Type*} {C : J → Body n} (P : PolytopeVertices C)

theorem carrier_hull (j : J) : (C j).carrier = convexHull ℝ (P.nodes j : Set (Space n)) := by
  let K := hullBody (P.nodes j) (P.nonempty j)
  have sub : K.carrier ⊆ (C j).carrier := convexHull_min (P.inside j) (C j).convex'
  have le : C j ≤ K := by
    apply body_le_of_supportFn_le
    intro u
    obtain ⟨y,hy,he,_⟩ := P.maxEq j u.val
    exact (show supportFn (C j) u = inner ℝ y u.val from he.symm).trans_le
      (inner_le_supportFn K u (subset_convexHull ℝ _ hy))
  exact Subset.antisymm le sub

def activeNodes (j : J) (u : Dir n) : Finset (Space n) := by
  classical
  exact (P.nodes j).filter (fun x => inner ℝ x u.val = supportFn (C j) u)

/-- The active vertices suffice even if the original vertex list also
contains redundant points. -/
theorem exposed_hull_active (j : J) (u : Dir n) :
    (exposedBody (C j) u).carrier = convexHull ℝ (P.activeNodes j u : Set (Space n)) := by
  classical
  let K := C j
  let F := exposedBody K u
  let A := P.activeNodes j u
  have face : IsExtreme ℝ K.carrier F.carrier := by
    refine ⟨fun _ h => h.1,?_⟩
    rintro x hx y hy w hw ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx,?_⟩
    have he := hw.2
    change inner ℝ (a•x+b•y) u.val = supportFn K u at he
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at he
    apply le_antisymm (inner_le_supportFn K u hx)
    by_contra! hlt
    nlinarith only [he,mul_pos ha (sub_pos.mpr hlt),mul_nonneg hb.le (sub_nonneg.mpr (inner_le_supportFn K u hy)),
      congrArg (fun t : ℝ => t * supportFn K u) hab]
  have subA : (A : Set (Space n)) ⊆ F.carrier := by
    intro x hx
    have h := Finset.mem_filter.mp (show x ∈ (P.nodes j).filter _ from hx)
    exact ⟨P.inside j x h.1,h.2⟩
  apply Subset.antisymm _ (convexHull_min subA F.convex')
  change F.carrier ⊆ convexHull ℝ (A : Set (Space n))
  rw [← closure_convexHull_extremePoints F.isCompact' F.convex']
  apply closure_minimal _ (A.finite_toSet.isCompact_convexHull ℝ).isClosed
  apply convexHull_mono
  intro x hx
  have hK := face.extremePoints_subset_extremePoints hx
  rw [show K.carrier = convexHull ℝ (P.nodes j : Set (Space n)) from P.carrier_hull j] at hK
  exact Finset.mem_filter.mpr ⟨extremePoints_convexHull_subset hK,(extremePoints_subset hx).2⟩

theorem exposed_eq_of_same_pattern (j : J) {u v : Dir n}
    (h : P.activeNodes j u = P.activeNodes j v) : exposedBody (C j) u = exposedBody (C j) v := by
  ext x
  change (x ∈ (exposedBody (C j) u).carrier) ↔ x ∈ (exposedBody (C j) v).carrier
  rw [P.exposed_hull_active j u,P.exposed_hull_active j v,h]

include P in
/-- All exposed-face tuples lie in one finite family, independent of the
intrinsic chart direction and of the replacement measure. -/
theorem finite_exposed_tuples [Fintype J] :
    (range (fun u : Dir n => fun j => exposedBody (C j) u)).Finite := by
  classical
  let L := range (fun u : Dir n => fun j => exposedBody (C j) u)
  let lab (p : L) (j : J) : Finset (↥(P.nodes j)) := Finset.univ.filter
    (fun x => x.val ∈ p.val j)
  haveI := Finite.of_injective lab (by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ he
    apply Subtype.ext; funext j
    apply P.exposed_eq_of_same_pattern
    ext x
    simp only [activeNodes,Finset.mem_filter]
    by_cases hx : x ∈ P.nodes j
    · have heq := congrFun he j
      have hm := Finset.ext_iff.mp heq (⟨x,hx⟩ : ↥(P.nodes j))
      simp only [lab,Finset.mem_filter,Finset.mem_univ,true_and] at hm
      change (x ∈ (C j).carrier ∧ inner ℝ x u.val = supportFn (C j) u) ↔
        (x ∈ (C j).carrier ∧ inner ℝ x v.val = supportFn (C j) v) at hm
      simpa [hx,P.inside j x hx] using hm
    · simp [hx])
  exact Set.toFinite L

end AFStability.Graph.PolytopeVertices
