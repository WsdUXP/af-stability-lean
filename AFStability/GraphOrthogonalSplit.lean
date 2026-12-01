import AFStability.GraphFaceProjection

/-! Transporting both factors of a saturated projection from a face plane to
subspaces of the original ambient Euclidean space. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
variable {n : ℕ}

def insideEquiv {E M : Submodule ℝ (Space n)} (h : E ≤ M) :
    E ≃ₗᵢ[ℝ] E.comap M.subtype :=
  { toFun := fun x => ⟨⟨x.val,h x.property⟩,x.property⟩
    invFun := fun x => ⟨x.val.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }

def insidePerpEquiv {E T M : Submodule ℝ (Space n)} (span : M = E ⊔ T) (orth : T ≤ Eᗮ) :
    T ≃ₗᵢ[ℝ] (E.comap M.subtype)ᗮ := by
  let hT : T ≤ M := span ▸ le_sup_right
  let hE : E ≤ M := span ▸ le_sup_left
  let l : T →ₗᵢ[ℝ] (E.comap M.subtype)ᗮ :=
    { toFun := fun x => ⟨⟨x.val,hT x.property⟩,(Submodule.mem_orthogonal _ _).mpr (fun y hy =>
        (Submodule.mem_orthogonal E _).mp (orth x.property) y.val hy)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  apply LinearIsometryEquiv.ofSurjective l
  intro x
  have hx : x.val.val ∈ E ⊔ T := span ▸ x.val.property
  obtain ⟨s,hs,t,ht,hst⟩ := Submodule.mem_sup.mp hx
  have hxs : inner ℝ s x.val.val = 0 :=
    (Submodule.mem_orthogonal _ _).mp x.property (⟨s,hE hs⟩ : M) hs
  have hts := (Submodule.mem_orthogonal _ _).mp (orth ht) s hs
  rw [← hst,inner_add_right,hts,add_zero] at hxs
  have hs0 := inner_self_eq_zero.mp hxs
  subst s
  rw [zero_add] at hst
  exact ⟨⟨t,ht⟩,Subtype.ext (Subtype.ext hst)⟩

theorem nested_perp_projection {E T M : Submodule ℝ (Space n)}
    (span : M = E ⊔ T) (orth : T ≤ Eᗮ) (x : Space n) :
    (E.comap M.subtype)ᗮ.orthogonalProjection (M.orthogonalProjection x) =
      insidePerpEquiv span orth (T.orthogonalProjection x) := by
  let e := insidePerpEquiv span orth
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  calc
    _ = inner ℝ (M.orthogonalProjection x) (e z).val :=
      Submodule.inner_orthogonalProjection_eq_of_mem_right _ _
    _ = inner ℝ x (e z).val.val := Submodule.inner_orthogonalProjection_eq_of_mem_right _ _
    _ = inner ℝ x z.val := rfl
    _ = inner ℝ (T.orthogonalProjection x) z := (Submodule.inner_orthogonalProjection_eq_of_mem_right _ _).symm
    _ = _ := rfl

def projectBody (S : Submodule ℝ (Space n)) (K : Body n) : ConvexBody S where
  carrier := S.orthogonalProjection '' K.carrier
  nonempty' := K.nonempty.image _
  convex' := K.convex.linear_image S.orthogonalProjection.toLinearMap
  isCompact' := K.isCompact.image S.orthogonalProjection.continuous

set_option backward.isDefEq.respectTransparency false in
/-- Two distinguished slots are displayed. Every saturated slot in the local
factor is the same body, contained in the local facet plane. All outside
slots are arbitrary ambient convex bodies. -/
theorem repeated_saturated_split {k : ℕ} (M E T : Submodule ℝ (Space n))
    (span : M = E ⊔ T) (orth : T ≤ Eᗮ) (rank : Module.finrank ℝ M = k+2)
    (s : Finset (Fin k)) (dimE : Module.finrank ℝ E = s.card+1)
    (D Z : Body n) (inside : D.carrier ⊆ E) (F : Fin k → Body n)
    (localF : ∀ i ∈ s, F i = D) :
    polarization volume ((M.orthogonalProjection '' D.carrier) :: (M.orthogonalProjection '' Z.carrier) ::
      List.ofFn (fun i => M.orthogonalProjection '' (F i).carrier)) =
    polarization volume (List.replicate (s.card+1) (Subtype.val ⁻¹' D.carrier : Set E)) *
      polarization volume ((T.orthogonalProjection '' Z.carrier) ::
        ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => T.orthogonalProjection '' (F i).carrier)) /
      (Nat.choose (k+2) (s.card+1) : ℝ) := by
  classical
  have hE : E ≤ M := span ▸ le_sup_left
  let S : Submodule ℝ M := E.comap M.subtype
  let e := insideEquiv hE
  let t := insidePerpEquiv span orth
  have hD (x : Space n) (hx : x ∈ D.carrier) : (M.orthogonalProjection x).val = x :=
    congrArg Subtype.val (M.orthogonalProjection_mem_subspace_eq_self (⟨x,hE (inside hx)⟩ : M))
  have inD : (projectBody M D).carrier ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    change ↑(M.orthogonalProjection x) ∈ E
    rw [hD x hx]; exact inside hx
  have pull : (Subtype.val ⁻¹' (projectBody M D).carrier : Set S) =
      e '' (Subtype.val ⁻¹' D.carrier : Set E) := by
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      refine ⟨⟨y,inside hy⟩,hy,Subtype.ext (Subtype.ext ?_)⟩
      exact (hD y hy).symm.trans (congrArg Subtype.val hyx)
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,Subtype.ext (hD y.val hy)⟩
  have proj (K : Body n) : Sᗮ.orthogonalProjection '' (projectBody M K).carrier =
      t '' (T.orthogonalProjection '' K.carrier) := by
    change _ '' (_ '' _) = _
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr (fun _ _ => nested_perp_projection span orth _)
  have hc := saturated_in_face_plane rank (fun i => projectBody M (F i)) (projectBody M D)
    (projectBody M Z) s S (e.toLinearEquiv.finrank_eq.symm.trans dimE) inD (fun i hi => by simpa only [localF i hi] using inD)
  refine hc.trans ?_
  congr 2
  · refine Eq.trans ?_ (polarization_isometry (V := ↥E) (W := ↥S) e (List.replicate (s.card+1) (Subtype.val ⁻¹' D.carrier : Set E)))
    rw [List.map_replicate,List.replicate_succ,pull]
    congr 2
    have eq := List.map_congr_left (l := s.sort (· ≤ ·)) (g := fun _ => e '' (Subtype.val ⁻¹' D.carrier : Set E))
      (f := fun i => (Subtype.val ⁻¹' (projectBody M (F i)).carrier : Set S))
      (fun i hi => by dsimp only; rw [localF i (by simpa using hi)]; exact pull)
    simpa using eq
  · refine Eq.trans ?_ (polarization_isometry (V := ↥T) (W := ↥Sᗮ) t ((T.orthogonalProjection '' Z.carrier) ::
      ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => T.orthogonalProjection '' (F i).carrier)))
    simp [proj,List.map_map,Function.comp_def]
    rfl

end AFStability.Graph
