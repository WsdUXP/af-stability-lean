import AFStability.GraphFiberConnectivity
import AFStability.GluingProjections

/-! A positive intrinsic area atom has a nonempty transverse fiber in the
support of the ambient mixed area. This follows directly by testing the
saturated mixed-volume projection with shrinking virtual support functions. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry MeasureTheory Set Filter Topology
variable {k n : ℕ}

private theorem block_pos_part (E : Submodule ℝ (Space n)) {z : Virtual n} (hz : z ∈ blockVirtual E) :
    ∃ b ∈ blockVirtual E, ∀ u, eval b u = max (eval z u) 0 := by
  obtain ⟨w,hw,he⟩ := blockVirtual_abs E hz
  refine ⟨(2:ℝ)⁻¹ • (z+w),(blockVirtual E).smul_mem _ ((blockVirtual E).add_mem hz hw),?_⟩
  intro u
  simp only [map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,he]
  by_cases h : 0 ≤ eval z u
  · rw [abs_of_nonneg h,max_eq_left h]; ring
  · rw [abs_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h)]; ring

theorem subspaceBall_support_norm (E : Submodule ℝ (Space n)) (u : Dir n) :
    supportFn (subspaceBall E) u = ‖E.orthogonalProjection u.val‖ := by
  let p := E.orthogonalProjection u.val
  have calcVal (a : E) : inner ℝ (a.val : Space n) u.val = inner ℝ a p := by
    rw [real_inner_comm,← real_inner_comm a p]
    exact (E.inner_orthogonalProjection_eq_of_mem_right a u.val).symm
  obtain ⟨x,hx,he⟩ := exists_supportPoint (subspaceBall E) u
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx.1
  apply le_antisymm
  · rw [← he,calcVal ⟨x,hx.2⟩]
    exact (real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg p))
  by_cases hn : p = 0
  · rw [show E.orthogonalProjection u.val = 0 from hn,norm_zero]
    simpa using inner_le_supportFn (subspaceBall E) u (show 0 ∈ (subspaceBall E).carrier from
      ⟨Metric.mem_closedBall_self zero_le_one,E.zero_mem⟩)
  let a := ‖p‖⁻¹ • p
  have hp := norm_pos_iff.mpr hn
  have hnorma : ‖a‖ = 1 := by
    change ‖‖p.val‖⁻¹ • p.val‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (show ‖p.val‖ ≠ 0 from hp.ne')]
  have hain : a.val ∈ (subspaceBall E).carrier := ⟨by simpa [Metric.mem_closedBall] using hnorma.le,a.property⟩
  have h := inner_le_supportFn (subspaceBall E) u hain
  rw [calcVal a] at h
  have hh : inner ℝ a p = ‖p‖ := by
    change inner ℝ (‖p.val‖⁻¹ • p.val) p.val = ‖p.val‖
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  exact hh ▸ h

/-- The area atom gives an ambient support direction whose orthogonal
projection is a *positive* multiple of the chosen atom. In particular this
direction cannot have escaped to the equator. -/
theorem positive_atom_fiber {C : Refs k} (a : MaxBlock C) (hc : Critical C)
    {ξ : Area (k+2)} (intrinsic : IsIntrinsicArea C a.val (blockSpace C a.val) ξ)
    (v : Dir (k+2)) (hv : v.val ∈ blockSpace C a.val) (mass : 0 < (ξ : Measure _).real {v}) :
    ∃ u ∈ supp (PartI.area C (ball _)), ∃ t > (0:ℝ), ∃ x ∈ (blockSpace C a.val)ᗮ,
      u.val = t • (v.val+x) := by
  classical
  let E := blockSpace C a.val
  let B := subspaceBall E
  let b := atom B
  let d := atom (pointBody v.val)
  let μ := PartI.area C (ball _)
  have bE : b ∈ blockVirtual E := atom_mem_blockVirtual (fun _ hx => hx.2)
  have dE : d ∈ blockVirtual E := atom_mem_blockVirtual (by simpa [pointBody] using hv)
  obtain ⟨c,proj⟩ := Gluing.frozen_original_projection a intrinsic (ball _)
  have massB : 0 < form C b (atom (ball _)) :=
    (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion k) (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  have cpos : 0 < c := by
    rw [proj b bE] at massB
    apply pos_of_mul_pos_left massB
    apply integral_nonneg
    intro u
    simpa [b,B] using inner_le_supportFn (subspaceBall E) u (show 0 ∈ (subspaceBall E).carrier from
      ⟨Metric.mem_closedBall_self zero_le_one,E.zero_mem⟩)
  have vnorm : ‖v.val‖ = 1 := by simp
  have vB : v.val ∈ B.carrier := ⟨by simp [Metric.mem_closedBall],hv⟩
  have hb (u : Dir (k+2)) : 0 ≤ supportFn B u := by
    simpa using inner_le_supportFn B u (show 0 ∈ B.carrier from ⟨Metric.mem_closedBall_self zero_le_one,E.zero_mem⟩)
  have gap (u : Dir (k+2)) : linearFn v.val u ≤ supportFn B u := inner_le_supportFn B u vB
  let f (m : ℕ) := b - (m:ℝ) • (b-d)
  choose g hG hg using fun m : ℕ => block_pos_part E (z:=f m)
    ((blockVirtual E).sub_mem bE ((blockVirtual E).smul_mem _ ((blockVirtual E).sub_mem bE dE)))
  have ev (m : ℕ) (u : Dir (k+2)) : eval (g m) u = max
      (supportFn B u - (m:ℝ) * (supportFn B u - linearFn v.val u)) 0 := by
    simp [hg,f,b,d]
  have bound (m : ℕ) (u : Dir (k+2)) : eval (g m) u ≤ supportFn B u := by
    rw [ev]; exact max_le (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr (gap u)))) (hb u)
  have nonneg (m : ℕ) (u : Dir (k+2)) : 0 ≤ eval (g m) u := ev m u ▸ le_max_right _ _
  have atv (m : ℕ) : eval (g m) v = 1 := by simp [ev,B,subspaceBall_eq_one E v hv,linearFn,vnorm]
  have lower (m : ℕ) : (ξ : Measure _).real {v} ≤ blockIntegral ξ (g m) := by
    have h := integral_mono_measure (μ := (ξ : Measure _).restrict {v}) (ν := (ξ : Measure _))
      Measure.restrict_le_self (ae_of_all _ (nonneg m)) (integrable_eval _ ξ)
    simpa [blockIntegral,integral_singleton,atv] using h
  have exists_exact : ∃ u ∈ supp μ, 0 < supportFn B u ∧ supportFn B u = linearFn v.val u := by
    by_contra! hfail
    have tends (u : Dir (k+2)) (hu : u ∈ supp μ) : Tendsto (fun m => eval (g m) u) atTop (𝓝 0) := by
      by_cases h0 : supportFn B u = 0
      · have h (m) := le_antisymm ((bound m u).trans h0.le) (nonneg m u)
        simp [h]
      have strict : 0 < supportFn B u - linearFn v.val u :=
        sub_pos.mpr (lt_of_le_of_ne (gap u) (Ne.symm (hfail u hu (lt_of_le_of_ne (hb u) (Ne.symm h0)))))
      obtain ⟨N,hN⟩ := exists_nat_gt (supportFn B u / (supportFn B u-linearFn v.val u))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with m hm
      have hh := (div_lt_iff₀ strict).mp (hN.trans_le (show (N:ℝ) ≤ (m:ℝ) by exact_mod_cast hm))
      exact ((ev m u).trans (max_eq_right (sub_nonpos.mpr hh.le))).symm
    have lim := tendsto_integral_of_dominated_convergence (μ:=(μ : Measure _)) (supportFn B)
      (fun m => (continuous_eval (g m)).aestronglyMeasurable)
      ((continuous_supportFn B).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun m => ae_of_all _ fun u => by simpa [Real.norm_eq_abs,abs_of_nonneg (nonneg m u)] using bound m u)
      ((ae_mem_supp μ).mono tends)
    have lo (m : ℕ) : ((k+2:ℕ):ℝ) * (c*(ξ : Measure _).real {v}) ≤
        ∫ u, eval (g m) u ∂(μ : Measure _) := by
      rw [virtual_area_representation C _ μ (PartI.area_spec _ _) _,proj _ (hG m)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lower m) cpos.le) (by positivity)
    have bad := ge_of_tendsto lim (Eventually.of_forall lo)
    simp only [integral_zero] at bad
    exact (not_le_of_gt (mul_pos (by positivity : 0 < ((k+2:ℕ):ℝ)) (mul_pos cpos mass))) bad
  obtain ⟨u,hu,ht,exactVal⟩ := exists_exact
  let t := supportFn B u
  let p := E.orthogonalProjection u.val
  let v' : E := ⟨v.val,hv⟩
  have hp : ‖p‖ = t := (subspaceBall_support_norm E u).symm
  have htt : inner ℝ p v' = t := by
    rw [show inner ℝ p v' = inner ℝ u.val v.val from E.inner_orthogonalProjection_eq_of_mem_right v' u.val,real_inner_comm]
    exact exactVal.symm
  have hpeq : p.val = t • v.val := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,real_inner_smul_right,show inner ℝ p.val v.val = t from htt,
      show ‖p.val‖ = t from hp,norm_smul,Real.norm_eq_abs,abs_of_pos ht,vnorm]; ring
  let x := t⁻¹ • (u.val-p.val)
  have orth : u.val-p.val ∈ Eᗮ := E.sub_starProjection_mem_orthogonal _
  refine ⟨u,hu,t,ht,x,Eᗮ.smul_mem _ orth,?_⟩
  change u.val = t • (v.val + t⁻¹ • (u.val-p.val))
  rw [smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,← hpeq]; abel

/-- If the positive cells cover the maximal mixed-area support in this chart,
their index type is nonempty at every positive intrinsic atom. -/
theorem nonempty_positive_cells {C : Refs k} (a : MaxBlock C) (hc : Critical C)
    {ξ : Area (k+2)} (intrinsic : IsIntrinsicArea C a.val (blockSpace C a.val) ξ)
    (v : Dir (k+2)) (hv : v.val ∈ blockSpace C a.val) (mass : 0 < (ξ : Measure _).real {v})
    {I : Type*} (P : I → StraightPiece (k+2))
    (cover : ∀ u ∈ supp (PartI.area C (ball _)), ∀ t > (0:ℝ), ∀ x ∈ (blockSpace C a.val)ᗮ,
      u.val = t • (v.val+x) → ∃ i, x ∈ (P i).carrier) : Nonempty I := by
  obtain ⟨u,hu,t,ht,x,hx,he⟩ := positive_atom_fiber a hc intrinsic v hv mass
  obtain ⟨i,_⟩ := cover u hu t ht x hx he
  exact ⟨i⟩

end AFStability.Graph
