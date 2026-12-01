import AFStability.GraphComponentRigidity
import AFStability.RegularRefinement
import AFStability.BlockMeasureSpan

/-! Equatorial coercivity in Lemma 1.7 once the equatorial energy has been
identified by the graph formula. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry AFStability.OneBlock MeasureTheory Set
variable {k : ℕ}

theorem equatorial_control {C : Refs k} (hc : Critical C) (hp : ∀ i, isPoly (C i)) (a : MaxBlock C)
    (θ : Area (k+2))
    (sub : (θ : Measure (Dir (k+2))) ≤ (PartI.area C (ball _) : Measure (Dir (k+2))))
    (orth : ∀ u ∈ supp θ, u.val ∈ (blockSpace C a.val)ᗮ)
    {L : ℝ} (hL : 0 ≤ L)
    (compare : ∀ w ∈ unchangedVirtuals C a, ∃ t ∈ blockSpace C a.val,
      absIntegral (PartI.area C (ball _)) (virtualTrace _ w - Gluing.lin _ t) ≤
        L * absIntegral (PartI.area C (subspaceBall (blockSpace C a.val))) (virtualTrace _ w)) :
    ∃ H ≥ (0 : ℝ), ∀ z z₀ : Virtual (k+2),
      (∀ u ∈ supp θ, eval z₀ u = eval z u) →
      (∀ u ∈ supp (PartI.area C (subspaceBall (blockSpace C a.val))), eval z₀ u = 0) →
      absIntegral θ (virtualTrace _ z) ≤ H * Real.sqrt (-form C z₀ z₀) := by
  obtain ⟨K,hK,hs⟩ := polytopal_stability C hc hp
  refine ⟨(1+L)*K,mul_nonneg (by linarith) hK,fun z z₀ hθ hν => ?_⟩
  let E := blockSpace C a.val
  let B := atom (ball (k+2))
  let b := criticalBall C a
  let μ := PartI.area C (ball _)
  let ν := PartI.area C (subspaceBall E)
  have νorth (u : Dir (k+2)) (hu : u ∈ supp ν) : u.val ∈ Eᗮ := by
    rw [←block_measure_span hc a]
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  have bzero (u : Dir (k+2)) (hu : u.val ∈ Eᗮ) : eval b u = 0 := by
    obtain ⟨x,hx,he⟩ := exists_supportPoint (subspaceBall E) u
    simp only [b,criticalBall,eval_atom]
    exact he.symm.trans ((E.mem_orthogonal u.val).mp hu x hx.2)
  have zν := virtual_area_representation C (subspaceBall E) ν (PartI.area_spec _ _) z₀
  rw [integral_eq_zero_of_ae (by filter_upwards [ae_mem_supp ν] with u hu using hν u hu)] at zν
  have zb : form C z₀ b = 0 := (mul_eq_zero.mp zν.symm).resolve_left (by positivity)
  have block := blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)
  have bB : 0 < form C b B := block.2.2 a
  have bb : form C b b = 0 := block.1 a
  let t := form C z₀ B / form C b B
  let p := z₀-t•b
  have ht : t * form C b B = form C z₀ B := div_mul_cancel₀ _ bB.ne'
  have primitive : form C p B = 0 := by simp [p,ht]
  have bz := (form_symm C b z₀).trans zb
  have energy : form C p p = form C z₀ z₀ := by simp [p,zb,bz,bb]
  obtain ⟨s,χ,hχ,err⟩ := hs p primitive
  obtain ⟨w,hw,hrep⟩ := discard_one a s χ hχ
  choose M N hm hn hi e using hχ
  let r := atom (pointBody s) + ∑ j, (atom (M j)-atom (N j))
  have hr (u : Dir (k+2)) : eval r u = linearFn s u + ∑ j, χ j u := by simp [r,Finset.sum_apply,e]
  let F := virtualTrace (k+2)
  let q := K * Real.sqrt (-form C z₀ z₀)
  have error (X : TestBody (k+2)) : absIntegral (PartI.area C X.val) (F (p-r)) ≤ q := by
    have h := err X _ (PartI.area_spec _ _)
    rw [energy] at h
    apply le_of_eq_of_le _ h
    apply integral_congr_ae
    filter_upwards with u
    change |eval (p-r) u| = _
    rw [map_sub,Pi.sub_apply,hr,sub_add_eq_sub_sub]
  have boundν : absIntegral ν (F w) ≤ q := by
    have hh := error ⟨subspaceBall E,fun _ hx => hx.1⟩
    apply le_of_eq_of_le _ hh
    apply integral_congr_ae
    filter_upwards [ae_mem_supp ν] with u hu
    change |eval w u| = |eval (p-r) u|
    simp [p,bzero u (νorth u hu),hν u hu,hr,hrep u (νorth u hu)]
    exact (abs_neg _).symm.trans (congrArg abs (by ring))
  obtain ⟨v,hv,comp⟩ := compare w hw
  have mono (f : C(Dir (k+2),ℝ)) : absIntegral θ f ≤ absIntegral μ f :=
    integral_mono_measure sub (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
      (f.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hz : absIntegral θ (F z-F w) ≤ q := by
    apply le_of_eq_of_le _ ((mono (F (p-r))).trans (error ⟨ball _,Subset.rfl⟩))
    apply integral_congr_ae
    filter_upwards [ae_mem_supp θ] with u hu
    change |eval z u-eval w u| = |eval (p-r) u|
    simp [p,bzero u (orth u hu),hθ u hu,hr,hrep u (orth u hu)]
  have hwθ : absIntegral θ (F w) ≤ L*q := by
    apply le_of_eq_of_le _ ((mono (F w-Gluing.lin _ v)).trans (comp.trans (mul_le_mul_of_nonneg_left boundν hL)))
    apply integral_congr_ae
    filter_upwards [ae_mem_supp θ] with u hu
    change |eval w u| = |eval w u - inner ℝ v (u : Space (k+2))|
    rw [(E.mem_orthogonal u.val).mp (orth u hu) v hv,sub_zero]
  have total := Gluing.l1_add θ (F z-F w) (F w)
  rw [sub_add_cancel] at total
  exact total.trans ((add_le_add hz hwθ).trans_eq (by dsimp [q]; ring))

end AFStability.Graph
