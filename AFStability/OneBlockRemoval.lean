import AFStability.IntrinsicPartI
import AFStability.OneBlockFinish

/-! Removing the exceptional-block correction from a stable replacement
by intrinsic duality, with the remaining corrections represented in W. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k d : ℕ}

theorem remove_exceptional_correction {T : Refs k} (hc : Critical T) (a : MaxBlock T)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace T a.val) (hd : 2 ≤ d) (W : Submodule ℝ (Virtual (k+2)))
    (points : ∀ s, atom (pointBody s) ∈ W)
    (represent : ∀ b : MaxBlock T, b ≠ a → ∀ χ, Degenerate T b χ →
      ∃ w ∈ W, ∀ u ∈ supp (PartI.area T (ball _)), eval w u = χ u)
    (annihilate : ∀ w ∈ W, ∀ A, direction A = ⊤ → form (intrinsicReplacement T a e A) w (atom (ball _)) = 0)
    (g : Virtual (k+2)) (primitive : form T g (atom (ball _)) = 0)
    (common : ∀ A, direction A = ⊤ → form (intrinsicReplacement T a e A) g (atom (ball _)) = 0)
    {K : ℝ} (stable : HoldsWith T K) :
    ∃ w ∈ W, absIntegral (PartI.area T (ball _)) (virtualTrace _ (g-w)) ≤ 2*K*Real.sqrt (-form T g g) := by
  classical
  let μ := PartI.area T (ball _)
  obtain ⟨s,χ,hχ,err⟩ := stable g primitive
  obtain ⟨ψ,hψ,evalψ⟩ := degenerate_lift (hχ a)
  have reduced (b : MaxBlock T) : ∃ w ∈ W, b ≠ a → ∀ u ∈ supp μ, eval w u = χ b u := by
    by_cases h : b = a
    · exact ⟨0,W.zero_mem,fun hn => (hn h).elim⟩
    · obtain ⟨w,hw,eq⟩ := represent b h (χ b) (hχ b)
      exact ⟨w,hw,fun _ => eq⟩
  choose v hv he using reduced
  let w := atom (pointBody s) + ∑ b ∈ Finset.univ.erase a, v b
  have hw : w ∈ W := W.add_mem (points _) (W.sum_mem fun i _ => hv i)
  have expansion (u) (hu : u ∈ supp μ) : eval (w+ψ) u = linearFn s u + ∑ b, χ b u := by
    simp only [w,map_add,map_sum,Pi.add_apply,Finset.sum_apply,eval_atom,supportFn_pointBody,evalψ]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun b hb => he b (Finset.ne_of_mem_erase hb) u hu
  obtain ⟨H⟩ := PartI.mixed_area_duality_family hc a e (ball _)
  have hμ : H.S = μ := isArea_unique H.original (PartI.area_spec _ _)
  obtain ⟨t,_,h⟩ := intrinsic_cancellation a _ H (PartI.minkowski_intrinsic d hd) g w ψ hψ (fun A hA => by
    simp [annihilate w hw A hA,common A hA])
  rw [hμ] at h
  have chosen := err ⟨ball _,Subset.rfl⟩ μ (PartI.area_spec _ _)
  have small : (∫ u, |eval g u - eval (w+ψ) u| ∂(μ : Measure _)) ≤ K*Real.sqrt (-form T g g) := by
    apply le_of_eq_of_le _ chosen
    apply integral_congr_ae
    filter_upwards [ae_mem_supp μ] with u hu
    rw [expansion u hu,sub_add_eq_sub_sub]
  refine ⟨w+atom (pointBody t),W.add_mem hw (points _),?_⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2))
  simpa only [absIntegral,virtualTrace,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,
    map_sub,map_add,Pi.sub_apply,Pi.add_apply,eval_atom,supportFn_pointBody,mul_assoc] using hh

end AFStability.OneBlock
