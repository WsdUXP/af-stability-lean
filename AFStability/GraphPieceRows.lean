import AFStability.GraphVertexConnectivity

/-! Every affine segment or ray has a finite homogeneous halfspace
description in a transverse chart, including a half of a split whole line. -/
noncomputable section
namespace AFStability.Graph.StraightPiece
open AFPart2.Geometry Set
variable {n : ℕ}

private def uppers : StraightPiece n → Finset ℝ
  | .segment _ _ l _ => {l}
  | .ray _ _ => ∅

private theorem domain_iff (P : StraightPiece n) (t : ℝ) :
    t ∈ P.domain ↔ 0 ≤ t ∧ ∀ l ∈ P.uppers, t ≤ l := by
  cases P <;> simp [domain,uppers]

theorem homogeneous_rows (P : StraightPiece n) (unit : ‖P.axis‖ = 1) (v : Dir n) :
    ∃ rows : Finset (Space n), ∀ x : Space n, inner ℝ v.val x = 0 →
      (x ∈ P.carrier ↔ rowLoss rows (v.val+x) = 0) := by
  classical
  let d := P.axis
  let W := (ℝ ∙ d)ᗮ
  let b := Module.finBasis ℝ W
  let law (r : Space n) (c : ℝ) := r-(inner ℝ r (v.val+P.start)+c)•v.val
  let eqRows := Finset.univ.biUnion (fun j => {law (b j).val 0,law (-(b j).val) 0})
  let rows := insert (law (-d) 0) (eqRows ∪ P.uppers.image (law d))
  refine ⟨rows,fun x hv => ?_⟩
  let y := x-P.start
  have vn : inner ℝ v.val v.val=1 := by simp
  have test (r : Space n) (c : ℝ) : inner ℝ (law r c) (v.val+x) = inner ℝ r y-c := by
    simp only [law,y,inner_sub_left,real_inner_smul_left,inner_add_right,inner_sub_right,vn,hv];ring
  have middle : (∀ r ∈ eqRows, inner ℝ r (v.val+x) ≤ 0) ↔ y ∈ (ℝ ∙ d) := by
    constructor
    · intro h
      have hb (j) : inner ℝ (b j).val y = 0 := by
        have h1 := h _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_insert_self _ _⟩)
        have h2 := h _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        rw [test,sub_zero] at h1
        rw [test,sub_zero,inner_neg_left] at h2
        linarith
      let L := ((innerSL ℝ y).toLinearMap.comp W.subtype).ker
      have hL : Submodule.span ℝ (range b) ≤ L := by
        apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩
        change inner ℝ y (b j).val = 0
        rw [real_inner_comm,hb]
      rw [b.span_eq] at hL
      have hy : y ∈ Wᗮ := (W.mem_orthogonal _).mpr (fun z hz =>
        (real_inner_comm _ _).trans (hL (show (⟨z,hz⟩ : W) ∈ (⊤ : Submodule ℝ W) from trivial)))
      simpa only [W,Submodule.orthogonal_orthogonal] using hy
    · intro hy r hr
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
      have hb := ((ℝ ∙ d).mem_orthogonal (b j).val).mp (b j).property y hy
      rcases Finset.mem_insert.mp hj with he|he
      · rw [he,test,sub_zero,real_inner_comm,hb]
      · rw [Finset.mem_singleton.mp he,test,inner_neg_left,real_inner_comm,hb];norm_num
  have coord : x ∈ P.carrier ↔ y ∈ (ℝ ∙ d) ∧ inner ℝ d y ∈ P.domain := by
    rw [P.carrier_as_image]; constructor
    · rintro ⟨t,ht,rfl⟩
      change P.point t - P.start ∈ (ℝ ∙ d) ∧ inner ℝ d (P.point t-P.start) ∈ P.domain
      constructor
      · simpa [point,d] using (Submodule.smul_mem (ℝ ∙ d) t (Submodule.mem_span_singleton_self d))
      · change inner ℝ P.axis (P.point t-P.start) ∈ P.domain
        rw [real_inner_comm,P.parameter unit];exact ht
    · rintro ⟨hy,ht⟩
      obtain ⟨t,h⟩ := Submodule.mem_span_singleton.mp hy
      have he : x=P.point t := by change x=P.start+t•d;rw [h];dsimp [y];abel
      refine ⟨t,?_,he.symm⟩
      rw [←h,real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖d‖=1 from unit] at ht
      simpa using ht
  rw [coord,rowLoss_zero,P.domain_iff]
  constructor
  · rintro ⟨hy,hl,hupper⟩ r hr
    rcases Finset.mem_insert.mp hr with he|he
    · rw [he,test,inner_neg_left];linarith
    rcases Finset.mem_union.mp he with hm|hm
    · exact middle.mpr hy _ hm
    obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hm
    rw [test];exact sub_nonpos.mpr (hupper l hl')
  · intro h
    have low := h _ (Finset.mem_insert_self _ _)
    rw [test,inner_neg_left,sub_zero] at low
    refine ⟨middle.mp (fun _ hm => h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))),neg_nonpos.mp low,?_⟩
    intro l hl
    have upper := h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem (law d) hl)))
    rw [test] at upper;exact sub_nonpos.mp upper
end AFStability.Graph.StraightPiece
