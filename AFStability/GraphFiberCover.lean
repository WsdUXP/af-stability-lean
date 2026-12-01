import AFStability.GraphFiberNonempty

/-! The projection formula detects the entire transverse support by bounded
intrinsic interpolation, including for non-polytopal ambient test bodies. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k n : ℕ}

theorem block_trace_zero_on_ambient {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (X : Body (k+2))
    {z : Virtual (k+2)} (hz : z ∈ blockVirtual (blockSpace C a.val))
    (hzero : ∀ v ∈ supp ξ, eval z v = 0) :
    ∀ u ∈ supp (PartI.area C X), eval z u = 0 := by
  obtain ⟨w,hw,he⟩ := blockVirtual_abs _ hz
  obtain ⟨c,hc⟩ := Gluing.frozen_original_projection a hi X
  have hint : blockIntegral ξ w = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_supp ξ] with v hv
    simp [he, hzero v hv]
  have h : absIntegral (PartI.area C X) (virtualTrace _ z) = 0 := by
    change (∫ u, |eval z u| ∂((PartI.area C X) : Measure _)) = 0
    simp_rw [← he]
    rw [virtual_area_representation C X _ (PartI.area_spec _ _) w,hc w hw,hint,mul_zero,mul_zero]
  exact eq_zero_on_support_of_absIntegral_eq_zero _ _ h

/-- Write any direction away from the equator uniquely along a positive
radial half-plane. Only existence is needed here. -/
theorem transverse_coordinates (E : Submodule ℝ (Space n)) (u : Dir n)
    (hu : u.val ∉ Eᗮ) :
    ∃ (v : Dir n), v.val ∈ E ∧ ∃ t > (0:ℝ), ∃ x ∈ Eᗮ, u.val = t • (v.val+x) := by
  let p := E.orthogonalProjection u.val
  have orth : u.val-p.val ∈ Eᗮ := E.sub_starProjection_mem_orthogonal _
  have hn : p ≠ 0 := by
    intro he
    apply hu
    simpa [he] using orth
  let t := ‖p‖
  have ht : 0 < t := norm_pos_iff.mpr hn
  let v : Dir n := ⟨t⁻¹ • p.val,by
    simp only [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'⟩
  let x := t⁻¹ • (u.val-p.val)
  refine ⟨v,E.smul_mem _ p.property,t,ht,x,Eᗮ.smul_mem _ orth,?_⟩
  change u.val = t • (t⁻¹ • p.val + t⁻¹ • (u.val-p.val))
  rw [←smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  abel

/-- If the finite set of directions contains the intrinsic area support,
every ambient support direction lies on the equator or over an element of
that very same set. -/
theorem finite_intrinsic_fiber_cover {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ)
    (atoms : Finset (Dir (k+2))) (inE : ∀ v ∈ atoms, v.val ∈ blockSpace C a.val)
    (covers : ∀ v ∈ supp ξ, v ∈ atoms) (X : Body (k+2)) (u : Dir (k+2))
    (hu : u ∈ supp (PartI.area C X)) :
    u.val ∈ (blockSpace C a.val)ᗮ ∨
      ∃ v ∈ atoms, ∃ t > (0:ℝ), ∃ x ∈ (blockSpace C a.val)ᗮ, u.val = t • (v.val+x) := by
  classical
  by_cases eqt : u.val ∈ (blockSpace C a.val)ᗮ
  · exact Or.inl eqt
  obtain ⟨v,hv,t,ht,x,hx,coord⟩ := transverse_coordinates _ u eqt
  refine Or.inr ⟨v,?_,t,ht,x,hx,coord⟩
  by_contra outside
  let S := insert v atoms
  have localS (w) (hw : w ∈ S) : w.val ∈ blockSpace C a.val := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hv
    · exact inE _ hw
  obtain ⟨z,hz,hval,_⟩ := intrinsic_chart_interpolation _ S localS (fun w => if w = v then 1 else 0)
  have zero_on (w : Dir (k+2)) (hw : w ∈ supp ξ) : eval z w = 0 := by
    have mem := covers w hw
    have hne : w ≠ v := fun h => outside (h ▸ mem)
    simpa [homogeneousEval_dir,hne] using hval w (Finset.mem_insert_of_mem mem) 0 (Submodule.zero_mem _)
  have zero_at := block_trace_zero_on_ambient a hi X (mem_blockVirtual_of_support z (fun K hK => (hz K hK).2)) zero_on u hu
  rw [←homogeneousEval_dir,coord,homogeneousEval_smul _ _ ht.le,hval v (Finset.mem_insert_self _ _) x hx] at zero_at
  exact ht.ne' (by simpa using zero_at)

end AFStability.Graph
