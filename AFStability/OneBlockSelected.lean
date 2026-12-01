import AFStability.OneBlockSelection
import AFStability.OneBlockSections
import AFStability.OneBlockNormal
import AFStability.OneBlockMatching
import AFStability.OneBlockRemoval
import AFStability.GluingSplit

/-! Transfer the common-primitive estimate from selected replacements to
the original collection by intrinsic duality and exact finite moments. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Gluing Set MeasureTheory
variable {k d : ℕ}

theorem selected_correction {C : Refs k} (hc : Critical C) (a : MaxBlock C) (W : Submodule ℝ (Virtual (k+2)))
    (hw : W ≤ unchangedVirtuals C a) (points : ∀ s, atom (pointBody s) ∈ W)
    (reps : ∀ b : MaxBlock C, b ≠ a → ∀ χ, Degenerate C b χ →
      ∃ w ∈ W, ∀ T, (∀ i ∈ b.val, T i = C i) → ∀ u ∈ supp (PartI.area T (ball _)), eval w u = χ u)
    (L : LocalBody C a) {K : ℝ} (stable : HoldsWith (overwriteBlock C a L.val) K)
    (g : Virtual (k+2)) (hg : g ∈ commonPrimitives C a) :
    let T := overwriteBlock C a L.val
    ∃ w ∈ W, absIntegral (PartI.area T (ball _)) (virtualTrace _ (g-w)) ≤ 2*K*Real.sqrt (-form T g g) := by
  let T := overwriteBlock C a L.val
  obtain ⟨perm,idp⟩ : ∃ t : MaxBlock C ≃ MaxBlock T, ∀ b, (t b).val = b.val := pairBlocks_equiv hc a a (some L) none
  let b := perm a
  let e := intrinsicCoordinates T b
  let E := blockSpace C a.val
  have spaces := overwrite_geometry hc (D := C) (fun _ => le_rfl) (fun _ => rfl) a L.property.2
  have hT : Critical T := critical_of_blockDimensions_le hc (fun i => Submodule.finrank_mono (iSup₂_mono fun j _ => spaces.1 j))
  have eqsp (t : MaxBlock C) : blockSpace T (perm t).val = blockSpace C t.val := by rw [idp]; exact spaces.2 t
  have fixed (t : MaxBlock C) (ne : t ≠ a) (i) (hi : i ∈ t.val) : T i = C i := by
    have ha : i ∉ a.val := fun ha => ne (maxBlock_eq_of_common_index hc t a hi ha)
    simp [T,overwriteBlock,ha]
  have change (A : Body (blockDim T b)) (full : direction A = ⊤) :
      ∃ J : LocalBody C a, intrinsicReplacement T b e A = overwriteBlock C a J.val := by
    let J : LocalBody C a := ⟨embeddedBody e A,(eqsp a) ▸ embeddedBody_inside e A,
      (embeddedBody_full e A full).trans (eqsp a)⟩
    refine ⟨J,?_⟩
    funext j
    by_cases hj : j ∈ a.val <;> simp [intrinsicReplacement,T,b,idp,overwriteBlock,hj,J]
  apply remove_exceptional_correction hT b e (PartI.blockDim_ge_two b) W points _ _ g (hg (some L)).1 _ stable
  · intro j hj χ hχ
    let t := perm.symm j
    have tj : perm t = j := perm.apply_symm_apply j
    have ta : t ≠ a := fun h => hj (tj.symm.trans (congrArg perm h))
    have hj' : Degenerate T (perm t) χ := tj ▸ hχ
    obtain ⟨P,Q,hP,hQ,hm,he⟩ := hj'
    have pair (Y) : intrinsic T (perm t) Y = intrinsic C t Y := by
      unfold intrinsic
      rw [eqsp,idp,intrinsicFor_congr (fixed t ta)]
    have old : Degenerate C t χ := ⟨P,Q,eqsp t ▸ hP,eqsp t ▸ hQ,
      (pair P).symm.trans (hm.trans (pair Q)),he⟩
    obtain ⟨w,hw',hit⟩ := reps t ta χ old
    exact ⟨w,hw',hit T (fixed t ta)⟩
  · intro w hw' A full
    obtain ⟨J,he⟩ := change A full
    rw [he]
    apply unchanged_radical a _ _ (hw hw')
    intro c hca i hi
    have ha : i ∉ a.val := fun ha => hca (maxBlock_eq_of_common_index hc c a hi ha)
    simp [overwriteBlock,ha]
  · intro A full
    obtain ⟨J,he⟩ := change A full
    rw [he]
    exact (hg (some J)).1

theorem stable_of_selected_and_sections {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ)
    (selection : SelectedStability C a e ξ)
    (W : Submodule ℝ (Virtual (k+2))) (hw : W ≤ unchangedVirtuals C a)
    [FiniteDimensional ℝ (W.map (virtualTrace (k+2)))]
    (points : ∀ s, atom (pointBody s) ∈ W)
    (reps : ∀ b : MaxBlock C, b ≠ a → ∀ χ, Degenerate C b χ →
      ∃ w ∈ W, ∀ T, (∀ i ∈ b.val, T i = C i) → ∀ u ∈ supp (PartI.area T (ball _)), eval w u = χ u) :
    Stable C := by
  classical
  obtain ⟨K,hK,hs⟩ := selection
  obtain ⟨H⟩ := actual_normal_family hc a
  choose η hη using PartI.intrinsic_area_ambient_exists hc
  let B := atom (ball (k+2))
  let V := mv C (ball _) (ball _)
  let A := form C B (criticalBall C a)
  have hV : 0 < V := PartI.ball_positive C hc
  have hA : 0 < A := by
    rw [show A = form C (criticalBall C a) B from form_symm _ _ _]
    exact (blockBall_tests_of_spaces (T := C) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  have hm := lt_min hV hA
  refine ⟨_,fullConstant_nonneg hm hV.le (by positivity : 0 ≤ 4*K),
    holdsWith_of_commonPrimitive a _ W H hη (hw.trans (unchanged_le_full a hη))
    (fun w h => unchanged_radical a C (fun _ _ _ _ => rfl) (hw h)) hm (by positivity : 0 ≤ 4*K)
    (min_le_right _ _) ⟨min_le_left _ _,le_rfl⟩ ?_⟩
  intro g hg
  let U := W ⊔ ℝ ∙ g
  letI : FiniteDimensional ℝ (U.map (virtualTrace (k+2))) := by
    dsimp [U]
    rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    infer_instance
  obtain ⟨m,f,test⟩ := matching_moments C hc a e ξ source g U
  obtain ⟨A,ν,full,surf,matched,hS⟩ := hs m f
  let T := intrinsicReplacement C a e A
  have hmeasure : PartI.HasBlockMeasure C a e T ν :=
    .repeated A full (fun j hj => by simp [T,intrinsicReplacement,hj]) surf
  obtain ⟨energy,tbound⟩ := test T ν (fun i hi => by simp [T,intrinsicReplacement,hi]) hmeasure matched
  let L : LocalBody C a := ⟨embeddedBody e A,embeddedBody_inside e A,embeddedBody_full e A full⟩
  obtain ⟨w,hw',bound⟩ := selected_correction hc a W hw points reps L hS g hg
  have hu : g-w ∈ U := U.sub_mem ((show ℝ ∙ g ≤ U from le_sup_right) (Submodule.mem_span_singleton_self g))
    ((show W ≤ U from le_sup_left) hw')
  refine ⟨w,hw',(tbound (g-w) hu).trans ?_⟩
  change _ ≤ 4*K*Real.sqrt (-form C g g)
  change absIntegral (PartI.area T (ball _)) (virtualTrace _ (g-w)) ≤ 2*K*Real.sqrt (-form T g g) at bound
  rw [energy] at bound
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
theorem stable_of_selected {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (others : ∀ b : MaxBlock C, b ≠ a → ∀ i ∈ b.val, isPoly (C i))
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ)
    (selection : SelectedStability C a e ξ) : Stable C := by
  obtain ⟨W,hw,finite,points,reps⟩ := finite_unchanged_sections C hc a others
  letI := finite
  exact stable_of_selected_and_sections hc a e ξ source selection W hw points reps

end AFStability.OneBlock
