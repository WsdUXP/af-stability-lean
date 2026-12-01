import AFStability.IsometryVolume
import AFStability.BlockProjection

/-! Equality (2.5) on arbitrary Euclidean face planes by isometric coordinate transport. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
open scoped Pointwise
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

def isometryBody (e : V ≃ₗᵢ[ℝ] U) (K : ConvexBody V) : ConvexBody U where
  carrier := e '' K.carrier
  nonempty' := K.nonempty.image _
  convex' := K.convex.linear_image e.toLinearEquiv.toLinearMap
  isCompact' := K.isCompact.image e.continuous

theorem isometry_projection (e : V ≃ₗᵢ[ℝ] U) (S : Submodule ℝ V) (x : V) :
    (S.map e.toLinearEquiv.toLinearMap).orthogonalProjection (e x) =
    (e.submoduleMap S) (S.orthogonalProjection x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨w,rfl⟩ := (e.submoduleMap S).surjective y
  calc
    _ = inner ℝ (e x) (e w.val) := Submodule.inner_orthogonalProjection_eq_of_mem_right _ _
    _ = inner ℝ x w.val := e.inner_map_map _ _
    _ = inner ℝ (S.orthogonalProjection x) w := (Submodule.inner_orthogonalProjection_eq_of_mem_right _ _).symm
    _ = _ := ((e.submoduleMap S).inner_map_map _ _).symm

def isometryPerp (e : V ≃ₗᵢ[ℝ] U) (E : Submodule ℝ V) :
    Eᗮ ≃ₗᵢ[ℝ] (E.map e.toLinearEquiv.toLinearMap)ᗮ :=
  (e.submoduleMap Eᗮ).trans (LinearIsometryEquiv.ofEq _ _ (E.map_orthogonal_equiv e))

theorem isometry_perp_projection (e : V ≃ₗᵢ[ℝ] U) (E : Submodule ℝ V) (x : V) :
    (E.map e.toLinearEquiv.toLinearMap)ᗮ.orthogonalProjection (e x) =
      isometryPerp e E (Eᗮ.orthogonalProjection x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨w,rfl⟩ := (isometryPerp e E).surjective y
  calc
    _ = inner ℝ (e x) (e w.val) := Submodule.inner_orthogonalProjection_eq_of_mem_right _ _
    _ = inner ℝ x w.val := e.inner_map_map _ _
    _ = inner ℝ (Eᗮ.orthogonalProjection x) w := (Submodule.inner_orthogonalProjection_eq_of_mem_right _ _).symm
    _ = _ := ((isometryPerp e E).inner_map_map _ _).symm

variable [MeasurableSpace V] [BorelSpace V]

/-- Both saturated factors and all projected bodies are computed with the true Lebesgue
measures of their Euclidean subspaces. One distinguished slot is in each group. -/
theorem saturated_in_face_plane {k : ℕ} (rank : Module.finrank ℝ V = k+2)
    (F : Fin k → ConvexBody V) (Y Z : ConvexBody V) (s : Finset (Fin k))
    (E : Submodule ℝ V) (dimE : Module.finrank ℝ E = s.card+1)
    (ys : Y.carrier ⊆ E) (fs : ∀ i ∈ s, (F i).carrier ⊆ E) :
    polarization volume (Y.carrier :: Z.carrier :: List.ofFn (fun i => (F i).carrier)) =
    polarization volume ((Subtype.val ⁻¹' Y.carrier : Set E) ::
      (s.sort (· ≤ ·)).map (fun i => Subtype.val ⁻¹' (F i).carrier)) *
    polarization volume ((Eᗮ.orthogonalProjection '' Z.carrier) ::
      ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => Eᗮ.orthogonalProjection '' (F i).carrier)) /
      (Nat.choose (k+2) (s.card+1) : ℝ) := by
  classical
  let e := ((stdOrthonormalBasis ℝ V).reindex (finCongr rank)).repr
  let E' := E.map e.toLinearEquiv.toLinearMap
  let C : Refs k := fun i => isometryBody e (F i)
  let Y' := isometryBody e Y
  let Z' := isometryBody e Z
  have inside {K : ConvexBody V} (h : K.carrier ⊆ E) : (isometryBody e K).carrier ⊆ E' := by
    rintro _ ⟨x,hx,rfl⟩; exact ⟨x,h hx,rfl⟩
  have dir (i) (hi : i ∈ s) : direction (C i) ≤ E' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact E'.sub_mem (inside (fs i hi) hx) (inside (fs i hi) hy)
  have dimE' : Module.finrank ℝ E' = s.card+1 := ((e.submoduleMap E).toLinearEquiv.finrank_eq).symm.trans dimE
  have pull (K : ConvexBody V) : (Subtype.val ⁻¹' (isometryBody e K).carrier : Set E') =
      e.submoduleMap E '' (Subtype.val ⁻¹' K.carrier : Set E) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨z,hz,hz'⟩ := x.property
      change e z = x.val at hz'
      have h := e.injective (he.trans hz'.symm)
      subst y
      exact ⟨⟨z,hz⟩,hy,Subtype.ext hz'⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  have proj (K : ConvexBody V) : E'ᗮ.orthogonalProjection '' (isometryBody e K).carrier =
      isometryPerp e E '' (Eᗮ.orthogonalProjection '' K.carrier) := by
    change _ '' (e '' _) = _
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr (fun _ _ => isometry_perp_projection e E _)
  have lhs := polarization_isometry e (Y.carrier :: Z.carrier :: List.ofFn (fun i => (F i).carrier))
  have lhs' : mv C Y' Z' = polarization volume (Y.carrier :: Z.carrier :: List.ofFn (fun i => (F i).carrier)) := by
    simpa [mv,C,Y',Z',isometryBody,List.map_ofFn,Function.comp_def] using lhs
  rw [← lhs',PartI.saturated_projection C s E' dimE' dir _ Z' (inside ys)]
  congr 2
  · have eq (i) (hi : i ∈ s) : referenceIn E' (C i) =
        e.submoduleMap E '' (Subtype.val ⁻¹' (F i).carrier : Set E) := by
      rw [referenceIn_of_subset _ (inside (fs i hi)),pull]
    unfold intrinsicFor
    rw [pull]
    rw [←polarization_isometry (e.submoduleMap E) ((Subtype.val ⁻¹' Y.carrier : Set E) ::
      (s.sort (· ≤ ·)).map (fun i => Subtype.val ⁻¹' (F i).carrier))]
    simp only [List.map_cons,List.map_map]
    congr 2
    exact List.map_congr_left (fun i hi => eq i (by simpa using hi))
  · unfold complementVolume
    rw [←polarization_isometry (isometryPerp e E) ((Eᗮ.orthogonalProjection '' Z.carrier) ::
      ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => Eᗮ.orthogonalProjection '' (F i).carrier))]
    simp [C,Z',proj,List.map_map,Function.comp_def]

end AFStability.Graph
