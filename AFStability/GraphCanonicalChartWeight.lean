import AFStability.GraphOutsideEnumeration
import AFStability.GraphChartWholeLine

/-! The weight formula with the numerator in the original slot order and
the exterior family in the canonical enumeration used by the networks. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
variable {k d : ℕ}

theorem chart_weight_canonical (C : Refs k) (b : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C b.val) (A : Body d) (poly : isPoly A)
    (ν : Area d) (area : IsSurfaceArea A ν) (v : Dir d)
    (a : Space (k+2)) (axis : a ∈ (blockSpace C b.val)ᗮ) (unit : ‖a‖ = 1)
    (x₀ : ↥((blockSpace C b.val)ᗮ ⊓ (ℝ ∙ a)ᗮ))
    (u : Dir (k+2)) (t c : ℝ) (hc : 0 < c)
    (chart : u.val = c • ((e v.val : Space (k+2)) + (x₀ : Space (k+2)) + t • a))
    (parallel : ∀ i ∉ b.val, ∀ x ∈ (exposedBody (C i) u).carrier, ∀ y ∈ (exposedBody (C i) u).carrier,
        inner ℝ (x-y) a = 0) :
    let M := lineFacePlane ((e v.val : Space (k+2)) + (x₀ : Space (k+2))) a
    projectedEdgeVolume Mᗮ (fun i => exposedBody (intrinsicReplacement C b e A i) u) =
      (ν : Measure (Dir d)).real {v} * (fiberEdgeWeight (blockSpace C b.val)ᗮ a
        (fun i => exposedBody ((outerSlots C b.val).get i) u) / (Nat.choose k b.val.card : ℝ) *
        Real.sqrt (1 + ‖x₀‖^2)) := by
  classical
  intro M
  have dd : d = b.val.card+1 := by rw [← b.property.1.2,← e.toLinearEquiv.finrank_eq,finrank_euclideanSpace_fin]
  by_cases all : b.val = Finset.univ
  · have card : b.val.card = k := by simp [all]
    have dim : d = k+1 := by omega
    have nonempty := Finset.card_pos.mpr b.property.1.1
    have H := chart_weight_all_local dim (by omega) _ e A poly ν area v a axis unit x₀ u t c hc chart
    obtain ⟨xz,empty,H⟩ := H
    have he : ∀ i, intrinsicReplacement C b e A i = embeddedBody e A := by intro i; simp [intrinsicReplacement,all]
    have hz : (outerSlots C b.val).length = 0 := by rw [outerSlots_length,card,Nat.sub_self]
    have emptyW : fiberEdgeWeight (blockSpace C b.val)ᗮ a (fun i => exposedBody ((outerSlots C b.val).get i) u) =
        fiberEdgeWeight (blockSpace C b.val)ᗮ a (fun i : Fin 0 => i.elim0) := by
      dsimp only [fiberEdgeWeight]
      rw [List.ofFn_zero,show (List.ofFn fun i => ((blockSpace C b.val)ᗮ ⊓ (ℝ ∙ a)ᗮ).orthogonalProjection ''
        (exposedBody ((outerSlots C b.val).get i) u).carrier) = [] from List.length_eq_zero_iff.mp (List.length_ofFn.trans hz)]
    simp only [he,emptyW,empty,card,Nat.choose_self,Nat.cast_one,div_one,xz,norm_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero,Real.sqrt_one,mul_one] at ⊢
    exact (div_left_inj' (show (k+1:ℝ) ≠ 0 by positivity)).mp H
  · obtain ⟨i,hi⟩ := b.property.1.1
    obtain ⟨j,hj⟩ : ∃ j, j ∉ b.val := by by_contra! h; exact all (Finset.eq_univ_of_forall h)
    have ne : i ≠ j := by rintro rfl; exact hj hi
    have many : 2 ≤ k := by
      have hh := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr all)
      have hh' := Finset.card_pos.mpr b.property.1.1
      simp only [Fintype.card_fin] at hh
      omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' many
    obtain ⟨o,ho,hj'⟩ := exists_chart_order i j ne
    have h1 : o 0 ∈ b.val := ho ▸ hi
    have h2 : o (0 : Fin (r+1)).succ ∉ b.val := hj' ▸ hj
    have H := replacement_chart_weight C b e A poly ν area v o h1 h2 a axis unit x₀ u t c hc chart parallel
    rw [orderedOutside_weight _ o h1 h2] at H
    have hp : (r+3:ℝ) ≠ 0 := by positivity
    have eq := congrArg (fun z : ℝ => z*(r+3)) H
    dsimp only at eq
    rw [div_mul_cancel₀ _ hp] at eq
    refine eq.trans ?_
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp

end AFStability.Graph
