import AFStability.GraphEquatorialWeight

/-! The common codimension-two Euclidean face space can be viewed either
as a subspace of a facet hyperplane or directly as a subspace of the
ambient space. The identification preserves the actual face projections. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

def arcPlane (u : Dir n) (a : TangentDir u) : Submodule ℝ (Space n) :=
  (ℝ ∙ u.val) ⊔ (ℝ ∙ a.val.val)

private theorem mem_arcPlane_orthogonal (u : Dir n) (a : TangentDir u) (x : Space n) :
    x ∈ (arcPlane u a)ᗮ ↔ x ∈ faceSpace u ∧ inner ℝ a.val.val x = 0 := by
  constructor
  · intro hx
    have H := (Submodule.mem_orthogonal _ _).mp hx
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (H u.val (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))),?_⟩
    exact H a.val.val (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rintro ⟨hu,ha⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hy
    have eqp := (Submodule.mem_orthogonal _ _).mp hu p hp
    have hai : x ∈ (ℝ ∙ a.val.val)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ha
    rw [inner_add_left,eqp,(Submodule.mem_orthogonal _ _).mp hai q hq,add_zero]

/-- Iterated tangent vectors and ambient vectors orthogonal to the arc
plane represent the same Euclidean space, with no volume scaling. -/
def nestedPlaneEquiv (u : Dir n) (a : TangentDir u) :
    ↥((ℝ ∙ a.val)ᗮ) ≃ₗᵢ[ℝ] ↥((arcPlane u a)ᗮ) := by
  let W : Submodule ℝ (faceSpace u) := (ℝ ∙ a.val)ᗮ
  let f : W →ₗᵢ[ℝ] (arcPlane u a)ᗮ :=
    { toFun := fun x => ⟨x.val.val,(mem_arcPlane_orthogonal u a _).mpr
        ⟨x.val.property,show inner ℝ a.val x.val = 0 from Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  apply LinearIsometryEquiv.ofSurjective f
  intro y
  obtain ⟨hy,ha⟩ := (mem_arcPlane_orthogonal u a _).mp y.property
  refine ⟨⟨⟨y.val,hy⟩,?_⟩,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ha

theorem nestedPlaneEquiv_val (u : Dir n) (a : TangentDir u) (x : ↥((ℝ ∙ a.val)ᗮ)) :
    ((nestedPlaneEquiv u a) x).val = x.val.val := rfl

theorem nested_projection (u : Dir n) (a : TangentDir u) (p : Space n) :
    let W := (ℝ ∙ a.val)ᗮ
    nestedPlaneEquiv u a (W.orthogonalProjection ((faceSpace u).orthogonalProjection p)) =
      (arcPlane u a)ᗮ.orthogonalProjection p := by
  let W : Submodule ℝ (faceSpace u) := (ℝ ∙ a.val)ᗮ
  let e := nestedPlaneEquiv u a
  change e (W.orthogonalProjection _) = _
  apply ext_inner_right ℝ
  intro y
  obtain ⟨q,rfl⟩ := e.surjective y
  calc
    _ = inner ℝ (W.orthogonalProjection ((faceSpace u).orthogonalProjection p)) q :=
      e.inner_map_map _ _
    _ = inner ℝ ((faceSpace u).orthogonalProjection p) q.val := W.inner_orthogonalProjection_eq_of_mem_right q _
    _ = inner ℝ p q.val.val := (faceSpace u).inner_orthogonalProjection_eq_of_mem_right q.val _
    _ = _ := ((arcPlane u a)ᗮ.inner_orthogonalProjection_eq_of_mem_right (e q) p).symm

end AFStability.Graph
