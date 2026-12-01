import AFStability.GraphComponentIndicator
import AFStability.TracePolytopal
import AFStability.BlockMeasureSpan
import AFStability.Gluing

/-! Zero-trace rigidity on a fiber from the polytopal equality theorem,
primitive normalization, and comparison of the two trace measures. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry AFStability.OneBlock MeasureTheory Set
variable {k n : ℕ}

theorem block_profile {E : Submodule ℝ (Space n)} {r : Virtual n} (hr : r ∈ blockVirtual E)
    (v : Space n) {x : Space n} (hx : x ∈ Eᗮ) :
    homogeneousEval r (v+x) = homogeneousEval r v := by
  induction hr using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨K,hK,rfl⟩ := hz
    simpa [homogeneousEval_atom] using homogeneousSupport_add_orthogonal hK v x hx
  | zero => simp
  | add z w _ _ hz hw => simp [hz,hw]
  | smul a z _ hz => simp [hz]

private theorem split_block (C : Refs k) (a : MaxBlock C) {s : Space (k+2)}
    {χ : MaxBlock C → Dir (k+2) → ℝ} (hχ : ∀ b, Degenerate C b (χ b)) :
    ∃ (w : Virtual (k+2)) (_ : w ∈ unchangedVirtuals C a) (q : Virtual (k+2))
      (_ : q ∈ blockVirtual (blockSpace C a.val)),
      ∀ u, linearFn s u + ∑ b, χ b u = eval w u + eval q u := by
  classical
  choose M N hM hN hdeg hfun using hχ
  let r (b : MaxBlock C) := atom (M b) - atom (N b)
  have he (b) : eval (r b) = χ b := by simp [r,hfun b]
  let w := atom (pointBody s) + ∑ b ∈ Finset.univ.erase a, r b
  refine ⟨w,(unchangedVirtuals C a).add_mem (Submodule.subset_span (Or.inl ⟨s,rfl⟩))
    ((unchangedVirtuals C a).sum_mem fun b hb => Submodule.subset_span
      (Or.inr ⟨b,Finset.ne_of_mem_erase hb,⟨M b,N b,hM b,hN b,hdeg b,(he b).trans (hfun b)⟩⟩)),r a,
      (blockVirtual _).sub_mem (atom_mem_blockVirtual (hM a)) (atom_mem_blockVirtual (hN a)),?_⟩
  intro u
  simp only [w,map_add,map_sum,Pi.add_apply,Finset.sum_apply,eval_atom,supportFn_pointBody,he]
  rw [add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ a)]

/-- The input comparison is the independent estimate (1.6) for the unchanged
blocks. The zero-trace equality case of the true polytopal mixed volume then
agrees with a block-supported virtual body on the whole maximal support. -/
theorem zero_trace_kernel_block {C : Refs k} (a : MaxBlock C) (hc : Critical C)
    (hp : ∀ i, isPoly (C i))
    {L : ℝ} (compare : ∀ w ∈ unchangedVirtuals C a, ∃ t ∈ blockSpace C a.val,
      absIntegral (PartI.area C (ball _)) (virtualTrace _ w - Gluing.lin _ t) ≤
        L * absIntegral (PartI.area C (subspaceBall (blockSpace C a.val))) (virtualTrace _ w))
    (z : Virtual (k+2)) (sq : form C z z = 0)
    (zero : ∀ x ∈ (blockSpace C a.val)ᗮ, homogeneousEval z x = 0) :
    ∃ q ∈ blockVirtual (blockSpace C a.val),
      ∀ u ∈ supp (PartI.area C (ball _)), eval z u = eval q u := by
  classical
  let E := blockSpace C a.val
  let B := atom (ball (k+2))
  let b := criticalBall C a
  let μ := PartI.area C (ball _)
  let ν := PartI.area C (subspaceBall E)
  have inside (u : Dir (k+2)) (hu : u ∈ supp ν) : u.val ∈ Eᗮ := by
    rw [← block_measure_span hc a]
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  have bE : b ∈ blockVirtual E := atom_mem_blockVirtual (fun _ hx => hx.2)
  have flat {r : Virtual (k+2)} (hr : r ∈ blockVirtual E) {u : Dir (k+2)} (hu : u ∈ supp ν) :
      eval r u = 0 := by
    rw [← homogeneousEval_dir]
    simpa only [zero_add,homogeneousEval_zero_vector] using block_profile hr 0 (inside u hu)
  have zν (u) (hu : u ∈ supp ν) : eval z u = 0 := (homogeneousEval_dir z u).symm.trans (zero _ (inside u hu))
  have zb : form C z b = 0 := by
    have h := virtual_area_representation C (subspaceBall E) ν (PartI.area_spec _ _) z
    rw [integral_eq_zero_of_ae (by filter_upwards [ae_mem_supp ν] with u hu using zν u hu)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have htests := blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion k)
    (fun _ => le_rfl) (fun _ => rfl)
  have bB : 0 < form C b B := htests.2.2 a
  have bb : form C b b = 0 := htests.1 a
  let t := form C z B / form C b B
  let f := z-t•b
  have mulB : t * form C b B = form C z B := div_mul_cancel₀ _ bB.ne'
  have prim : form C f B = 0 := by simp [f,mulB]
  have bz : form C b z = 0 := (form_symm C b z).trans zb
  have f0 : form C f f = 0 := by simp [f,sq,zb,bz,bb]
  have pos := PartI.ball_positive C hc
  have rad := (AFPart2.inRadical_iff (form C) (form_symm C) (T:=B) (by simpa [B] using pos)
    (PartI.primitive C pos)).mpr ⟨prim,f0⟩
  obtain ⟨s,χ,hχ,hf⟩ := PartI.polytopal_equality C hc hp f rad
  obtain ⟨w,hw,q,hq,hs⟩ := split_block (s:=s) C a hχ
  have split (u) (hu : u ∈ supp μ) : eval z u - t * eval b u = eval w u + eval q u := by
    simpa only [f,map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,smul_eq_mul] using (hf u hu).trans (hs u)
  have wν (u) (hu : u ∈ supp ν) : eval w u = 0 := by
    have h := split u (PartI.maximal_support C _ hu)
    simpa [zν u hu,flat bE hu,flat hq hu] using h.symm
  have wzero : absIntegral ν (virtualTrace _ w) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_supp ν] with u hu
    change |eval w u| = 0
    simp [wν u hu]
  obtain ⟨p,hpE,hpμ⟩ := compare w hw
  rw [wzero,mul_zero] at hpμ
  have he := eq_zero_on_support_of_absIntegral_eq_zero μ _ (le_antisymm hpμ (absIntegral_nonneg _ _))
  let P := atom (pointBody p)
  have Pmem : P ∈ blockVirtual E := atom_mem_blockVirtual (by simpa [pointBody] using hpE)
  refine ⟨t • b+P+q,(blockVirtual E).add_mem ((blockVirtual E).add_mem ((blockVirtual E).smul_mem _ bE) Pmem) hq,?_⟩
  intro u hu
  have hpval := he u hu
  change eval w u - linearFn p u = 0 at hpval
  have hh := split u hu
  simp only [map_add,Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul,P,eval_atom,supportFn_pointBody]
  linarith

end AFStability.Graph
