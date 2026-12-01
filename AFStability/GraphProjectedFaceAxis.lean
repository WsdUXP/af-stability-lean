import AFStability.GraphChartFacet
import AFStability.GraphOrthogonalSplit
import AFStability.GraphFiniteWeights

/-! The singleton mass of the transverse mixed area at an ambient unit vector
in the transverse plane is the mixed volume of its ambient exposed faces. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
variable {n m : ℕ}

def subspaceNormal (W : Submodule ℝ (Space n)) : C(PartI.UnitNormal W,Dir n) where
  toFun := fun u => ⟨u.val.val,by simpa only [Metric.mem_sphere,dist_zero_right] using
    (show ‖u.val‖=1 by simp)⟩
  continuous_toFun := by fun_prop

theorem normalSupport_project (W : Submodule ℝ (Space n)) (K : Body n) (u : PartI.UnitNormal W) :
    PartI.normalSupport (projectBody W K) u = supportFn K (subspaceNormal W u) := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(Submodule.inner_orthogonalProjection_eq_of_mem_right u.val x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨W.orthogonalProjection x,⟨x,hx,rfl⟩,Submodule.inner_orthogonalProjection_eq_of_mem_right u.val x⟩

def axisPlaneEquiv (W : Submodule ℝ (Space n)) (a : PartI.UnitNormal W) :
    ↥(W ⊓ (ℝ ∙ a.val.val)ᗮ) ≃ₗᵢ[ℝ] ↥((ℝ ∙ a.val)ᗮ) where
  toFun := fun x => ⟨⟨x.val,x.property.1⟩,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (show inner ℝ x.val a.val.val = 0 from Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property.2)⟩
  invFun := fun y => ⟨y.val.val,y.val.property,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (show inner ℝ y.val a.val = 0 from Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  norm_map' := fun _ => rfl

theorem axis_nested_projection (W : Submodule ℝ (Space n)) (a : PartI.UnitNormal W) (x : Space n) :
    (ℝ ∙ a.val)ᗮ.orthogonalProjection (W.orthogonalProjection x) =
      axisPlaneEquiv W a ((W ⊓ (ℝ ∙ a.val.val)ᗮ).orthogonalProjection x) := by
  let e := axisPlaneEquiv W a
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  calc
    _ = inner ℝ (W.orthogonalProjection x) (e z).val :=
      Submodule.inner_orthogonalProjection_eq_of_mem_right _ _
    _ = inner ℝ x (e z).val.val := Submodule.inner_orthogonalProjection_eq_of_mem_right _ _
    _ = inner ℝ x z.val := rfl
    _ = inner ℝ ((W ⊓ (ℝ ∙ a.val.val)ᗮ).orthogonalProjection x) z :=
      (Submodule.inner_orthogonalProjection_eq_of_mem_right _ _).symm
    _ = _ := rfl

theorem flatFace_project (W : Submodule ℝ (Space n)) (K : Body n) (a : PartI.UnitNormal W) :
    PartI.flatFace (projectBody W K) a = axisPlaneEquiv W a ''
      ((W ⊓ (ℝ ∙ a.val.val)ᗮ).orthogonalProjection '' (exposedBody K (subspaceNormal W a)).carrier) := by
  ext w
  constructor
  · rintro ⟨_,⟨⟨x,hx,rfl⟩,hm⟩,rfl⟩
    refine ⟨_,⟨x,⟨hx,?_⟩,rfl⟩,(axis_nested_projection W a x).symm⟩
    change inner ℝ x a.val.val = _
    rw [←normalSupport_project,←hm]
    exact (Submodule.inner_orthogonalProjection_eq_of_mem_right a.val x).symm
  · rintro ⟨_,⟨x,⟨hx,hm⟩,rfl⟩,rfl⟩
    refine ⟨W.orthogonalProjection x,⟨⟨x,hx,rfl⟩,?_⟩,axis_nested_projection W a x⟩
    rw [normalSupport_project]
    exact (Submodule.inner_orthogonalProjection_eq_of_mem_right a.val x).trans hm

set_option backward.isDefEq.respectTransparency false in
theorem axis_face_polarization (W : Submodule ℝ (Space n)) (F : Fin m → Body n) (a : PartI.UnitNormal W) :
    polarization volume (List.ofFn fun i => PartI.flatFace (projectBody W (F i)) a) =
      fiberEdgeWeight W a.val.val (fun i => exposedBody (F i) (subspaceNormal W a)) := by
  let H := W ⊓ (ℝ ∙ a.val.val)ᗮ
  let L := List.ofFn fun i => H.orthogonalProjection '' (exposedBody (F i) (subspaceNormal W a)).carrier
  refine Eq.trans ?_ (polarization_isometry (V := ↥H) (W := ↥((ℝ ∙ a.val)ᗮ)) (axisPlaneEquiv W a) L)
  simp [L,List.map_ofFn,Function.comp_def,flatFace_project,H]

end AFStability.Graph
