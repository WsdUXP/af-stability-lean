import AFStability.GraphPartIFaceLaws
import AFStability.GraphTiltPlane
import AFStability.GraphFaceMeasure
import AFPart2.Recentering

/-! The local saturated mixed-volume factor of a chart computes the mass of its
intrinsic area atom. All maps use the induced Euclidean volumes. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
open scoped Pointwise
variable {d n : ℕ}

theorem polytopal_surface_area_face (hd : 2 ≤ d) (A : Body d) (poly : isPoly A)
    (ξ : Area d) (area : IsSurfaceArea A ξ) (u : Dir d) :
    (ξ : Measure (Dir d)).real {u} =
      polarization volume (List.replicate (d-1) (projectedFace A u).carrier) := by
  let r := d-1
  have hr : r+1 = d := by dsimp [r]; omega
  obtain ⟨σ,rep,_,atoms⟩ := PartI.polyhedral_area (V := Space d) (r := r)
    (by dsimp [r]; omega) (by rw [finrank_euclideanSpace_fin,hr]) (fun _ => A) (fun _ => poly)
  have eq : σ = ξ := by
    apply eq_of_supportFn_integrals
    intro K
    rw [area]
    have h := rep K
    rw [List.ofFn_const] at h
    simpa [PartI.normalSupport,supportFn,←Nat.cast_add_one,hr,r] using h
  subst ξ
  simpa only [List.ofFn_const,r] using atoms u

theorem exposed_embedded_on_chart (L : Submodule ℝ (Space n)) (e : Space d ≃ₗᵢ[ℝ] L)
    (A : Body d) (v : Dir d) (u : Dir n) (x : Space n) (hx : x ∈ Lᗮ)
    (c : ℝ) (hc : 0 < c) (chart : u.val = c • ((e v.val : Space n)+x)) :
    exposedBody (embeddedBody e A) u = embeddedBody e (exposedBody A v) := by
  have h (y : Space d) : inner ℝ (e y : Space n) u.val = c * inner ℝ y v.val := by
    rw [chart,real_inner_smul_right,inner_add_right,
      (Submodule.mem_orthogonal L _).mp hx _ (e y).property,add_zero]
    exact congrArg (c * ·) (e.inner_map_map _ _)
  obtain ⟨w,⟨z,hz,rfl⟩,hz'⟩ := exists_supportPoint (embeddedBody e A) u
  obtain ⟨y,hy,hy'⟩ := exists_supportPoint A v
  have high := inner_le_supportFn (embeddedBody e A) u (show (e y : Space n) ∈ (embeddedBody e A).carrier from ⟨y,hy,rfl⟩)
  rw [←hz',h,h] at high
  have eq : supportFn (embeddedBody e A) u = c * supportFn A v := by
    rw [←hz',h]
    exact le_antisymm (mul_le_mul_of_nonneg_left (inner_le_supportFn A v hz) hc.le)
      (by rw [←hy']; exact high)
  ext w
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,he⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    change inner ℝ (e y : Space n) u.val = _ at he
    rw [h,eq] at he
    exact mul_left_cancel₀ hc.ne' he
  · rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(h y).trans ((congrArg (c * ·) he).trans eq.symm)⟩

def facetEmbedding (L : Submodule ℝ (Space n)) (e : Space d ≃ₗᵢ[ℝ] L) (v : Dir d) :
    faceSpace v ≃ₗᵢ[ℝ] blockFacetPlane L (e v.val) := by
  let l : faceSpace v →ₗᵢ[ℝ] blockFacetPlane L (e v.val) :=
    { toFun := fun x => ⟨e x.val,(e x.val).property,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ((e.inner_map_map x.val v.val).trans
           (Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property))⟩
      map_add' := fun x y => Subtype.ext (congrArg (fun z : L => (z : Space n)) (e.map_add x.val y.val))
      map_smul' := fun c x => Subtype.ext (congrArg (fun z : L => (z : Space n)) (e.map_smul c x.val))
      norm_map' := fun x => e.norm_map x.val }
  apply LinearIsometryEquiv.ofSurjective l
  intro y
  let w : L := ⟨y.val,y.property.1⟩
  let z := e.symm w
  have he : e z = w := e.apply_symm_apply w
  have hz : z ∈ faceSpace v := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [←e.inner_map_map z v.val,he]
    exact (show inner ℝ y.val (e v.val : Space n) = 0 from Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property.2)
  exact ⟨⟨z,hz⟩,Subtype.ext (congrArg (fun z : L => (z : Space n)) he)⟩

theorem finrank_facet {L : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] L) (v : Dir d) :
    Module.finrank ℝ (blockFacetPlane L (e v.val)) = d-1 := by
  have hv : v.val ≠ 0 := by
    intro h
    have hn : ‖v.val‖ = 1 := by simp
    rw [h,norm_zero] at hn
    exact zero_ne_one hn
  have hr := (ℝ ∙ v.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv,finrank_euclideanSpace_fin] at hr
  rw [←(facetEmbedding L e v).toLinearEquiv.finrank_eq]
  change Module.finrank ℝ (ℝ ∙ v.val)ᗮ = d-1
  omega

def localFacet {L : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] L) (A : Body d) (v : Dir d) :=
  embeddedBody e (recenteredBody (exposedBody A v))

theorem relative_facet_inside (A : Body d) (v : Dir d) :
    (recenteredBody (exposedBody A v)).carrier ⊆ faceSpace v := by
  intro z hz
  rw [recentered_carrier] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  rw [inner_sub_left,sub_eq_zero]
  exact hy.2.trans (exposedBody A v).nonempty'.choose_spec.2.symm

theorem localFacet_inside {L : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] L) (A : Body d) (v : Dir d) :
    (localFacet e A v).carrier ⊆ blockFacetPlane L (e v.val) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ((facetEmbedding L e v) ⟨x,relative_facet_inside A v hx⟩).property

theorem projected_recentered_facet (A : Body d) (v : Dir d) :
    Translated (projectedFace A v).carrier
      (Subtype.val ⁻¹' (recenteredBody (exposedBody A v)).carrier : Set (faceSpace v)) := by
  let F := exposedBody A v
  let M := faceSpace v
  let p := F.nonempty'.choose
  have h (x : Space d) (hx : x ∈ F.carrier) : x - p ∈ M :=
    relative_facet_inside A v (by rw [recentered_carrier]; exact ⟨x,hx,rfl⟩)
  refine ⟨-M.orthogonalProjection p,?_⟩
  rw [Set.singleton_add]
  ext w
  constructor
  · intro hw
    change w.val ∈ (recenteredBody F).carrier at hw
    rw [recentered_carrier] at hw
    obtain ⟨x,hx,he⟩ := hw
    refine ⟨M.orthogonalProjection x,⟨x,hx,rfl⟩,?_⟩
    change -M.orthogonalProjection p + M.orthogonalProjection x = w
    change x-p = w.val at he
    rw [add_comm,← sub_eq_add_neg,← map_sub,he]
    simp
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change ↑(-M.orthogonalProjection p + M.orthogonalProjection x) ∈ (recenteredBody F).carrier
    rw [add_comm,← sub_eq_add_neg,← map_sub,recentered_carrier]
    exact ⟨x,hx,(congrArg Subtype.val
      (M.orthogonalProjection_mem_subspace_eq_self (⟨x-p,h x hx⟩ : M))).symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem localFacet_volume_atom {L : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] L) (A : Body d) (v : Dir d)
    (hd : 2 ≤ d) (poly : isPoly A) (ξ : Area d) (area : IsSurfaceArea A ξ) :
    polarization volume (List.replicate (d-1)
      (Subtype.val ⁻¹' (localFacet e A v).carrier : Set (blockFacetPlane L (e v.val)))) =
      (ξ : Measure (Dir d)).real {v} := by
  let K := recenteredBody (exposedBody A v)
  let l := facetEmbedding L e v
  have he : (Subtype.val ⁻¹' (localFacet e A v).carrier : Set (blockFacetPlane L (e v.val))) =
      l '' (Subtype.val ⁻¹' K.carrier : Set (faceSpace v)) := by
    ext x
    constructor
    · rintro ⟨y,hy,hx⟩
      exact ⟨⟨y,relative_facet_inside A v hy⟩,hy,Subtype.ext hx⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  rw [he,← List.map_replicate (f := fun S => l '' S),polarization_isometry (W := ↥(blockFacetPlane L (e v.val))) l,
    polytopal_surface_area_face hd A poly ξ area v]
  symm
  apply polarization_of_translated
  have hr (m : ℕ) : List.Forall₂ Translated (List.replicate m (projectedFace A v).carrier)
      (List.replicate m (Subtype.val ⁻¹' K.carrier : Set (faceSpace v))) := by
    induction m with
    | zero => exact .nil
    | succ m ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons (projected_recentered_facet A v) ih
  exact hr _

theorem localFacet_translate {L : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] L) (A : Body d) (v : Dir d) :
    Translated (embeddedBody e (exposedBody A v)).carrier (localFacet e A v).carrier := by
  let F := exposedBody A v
  let p := F.nonempty'.choose
  refine ⟨-(e p : Space n),?_⟩
  rw [Set.singleton_add]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [recentered_carrier] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    refine ⟨(e y : Space n),⟨y,hy,rfl⟩,?_⟩
    change -(e p : Space n) + ↑(e y) = ↑(e (y-p))
    rw [map_sub]; change _ = (e y : Space n) - (e p : Space n); abel
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨y-p,?_,?_⟩
    · rw [recentered_carrier]; exact ⟨y,hy,rfl⟩
    · change (e (y-p) : Space n) = -(e p : Space n) + (e y : Space n)
      rw [map_sub]; change (e y : Space n) - (e p : Space n) = _; abel

end AFStability.Graph
