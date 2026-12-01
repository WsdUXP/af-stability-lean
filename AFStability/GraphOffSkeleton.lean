import AFStability.GraphRefinedCones
import AFPart2.FaceEstimates

/-! Outside the one-dimensional spherical skeleton, at least three
independent support normals are common to the faces of every coarsened
polytope. This yields the common orthogonal subspace for vanishing weights. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
open scoped RealInnerProductSpace
variable {n : ℕ}

def onSkeleton (R : Body n) (w : Dir n) : Prop :=
  w ∈ facetNormals R ∨ ∃ u v, IncidentPair R u v ∧ w ∈ twoCone u v

theorem off_skeleton_normal_span {R : Body n} (hr : simple R) {w : Dir n} (off : ¬ onSkeleton R w) :
    ∃ N : Submodule ℝ (Space n), 3 ≤ Module.finrank ℝ N ∧ ∀ K : Body n, refines R K → direction (exposedBody K w) ≤ Nᗮ := by
  classical
  obtain ⟨z,hz,hzw⟩ := exists_supportPoint R w
  have hw : w ∈ normalsAt R z := hzw
  let H := facetHalfspacesOfFullPolytope R hr.1 hr.2.1
  let ind := simple_incident_independent H hr z hz
  let G := generation_of_independent_active_normals H (simple_incident_independent H hr)
  obtain ⟨c,hc,act,exp⟩ := G.generate z hz w hw
  let S := Finset.univ.filter (fun i : ↥G.rays => c i ≠ 0)
  have mem (i : ↥G.rays) : i ∈ S ↔ c i ≠ 0 := by simp [S]
  let rays (i : ↥S) : Space n := i.val.val
  let N := Submodule.span ℝ (Set.range rays)
  have rep : w.val = ∑ i ∈ S, c i • (i.val : Space n) := by
    rw [exp]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have h := not_not.mp (mt (mem i).mpr hi)
      simp [h])).symm
  have pos : 0 < S.card := by
    apply Finset.card_pos.mpr
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at rep
    have e := congrArg norm rep
    simp at e
  have three : 3 ≤ S.card := by
    by_contra hi
    apply off
    by_cases one : S.card=1
    · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
      rw [eq,Finset.sum_singleton] at rep
      have v : c i=1 := by simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc i)] using (congrArg norm rep).symm
      rw [v,one_smul] at rep
      exact Or.inl ((Subtype.ext rep : w=i.val) ▸ (show i.val ∈ facetNormals R from G.facets ▸ i.property))
    · obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
      have inorm (p : ↥G.rays) (hp : p ∈ S) : p.val ∈ incident R z := ⟨act p ((mem p).mp hp),G.facets ▸ p.property⟩
      exact Or.inr ⟨i.val,j.val,⟨fun h => ne (Subtype.ext h),z,hz,inorm i (by simp [eq]),inorm j (by simp [eq])⟩,
        c i,hc i,c j,hc j,by simpa [eq,ne] using rep⟩
  let inc (i : ↥S) : incident R z := ⟨i.val.val,act i.val ((mem i.val).mp i.property),G.facets ▸ i.val.property⟩
  have inj : Function.Injective inc := fun i j h => Subtype.ext (Subtype.ext (congrArg (fun q : incident R z => q.val) h))
  let m (i : ↥S) : N := ⟨rays i,Submodule.subset_span (mem_range_self _)⟩
  have independent : LinearIndependent ℝ m := (ind.comp inc inj).of_comp N.subtype
  refine ⟨N,three.trans (by simpa using independent.fintype_card_le_finrank),?_⟩
  intro K hK
  obtain ⟨x,_,map⟩ := hK z hz
  have share (y : Space n) (hy : y ∈ (exposedBody K w).carrier) (i : ↥S) : i.val.val ∈ normalsAt K y :=
    positive_ray_shared (fun j : ↥G.rays => j.val) c hc exp hy.1 (fun j h => map (act j h)) (map hw) hy.2 i.val ((mem i.val).mp i.property)
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,z',hz',rfl⟩
  apply (N.mem_orthogonal' _).mpr
  have le : N ≤ (innerSL ℝ (y-z')).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change inner ℝ (y-z') (i.val.val : Space n) = 0
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((share y hy i).trans (Eq.symm (share z' hz' i)))
  exact fun v hv => le hv

end AFStability.Graph
