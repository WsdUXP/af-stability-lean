import AFStability.GraphVirtual
import AFPart2.Simultaneous
import AFPart2.VirtualLattice

/-! Extending an equatorial restriction by zero to the charts of a fixed
polytopal replacement. Subtracting a multiple of the support function of
the intrinsic unit ball before taking positive parts gives an explicit
virtual body. This construction works for arbitrary angular profiles and
requires only a common bound for finite edges and the starts of rays. -/
noncomputable section
open AFPart2.Geometry Set
namespace AFStability.Graph
variable {n : ℕ}

@[simp] theorem homogeneousEval_zero_vector (f : Virtual n) :
    homogeneousEval f (0 : Space n) = 0 := by
  simpa using homogeneousEval_smul f 0 le_rfl (0 : Space n)

@[simp] theorem homogeneousEval_atom (K : Body n) : homogeneousEval (atom K) = homogeneousSupport K := by
  classical
  simp [atom,homogeneousEval]

theorem homogeneous_positive_part (f : Virtual n) : ∃ h : Virtual n,
    ∀ x : Space n, homogeneousEval h x = max (homogeneousEval f x) 0 := by
  obtain ⟨h,_,hh,_⟩ := virtual_parts f
  refine ⟨h,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  let u : Dir n := ⟨‖x‖⁻¹ • x,by
    simp [norm_smul,hn.ne']⟩
  have he : ‖x‖ • u.val = x := by simp [u,smul_smul,hn.ne']
  rw [← he,homogeneousEval_smul _ _ hn.le,homogeneousEval_smul _ _ hn.le,
    homogeneousEval_dir,homogeneousEval_dir,hh, mul_max_of_nonneg _ _ hn.le,mul_zero]

private theorem hBall_zero (E : Submodule ℝ (Space n)) {q : Space n} (hq : q ∈ Eᗮ) :
    homogeneousEval (atom (subspaceBall E)) q = 0 := by
  have h := homogeneousSupport_add_orthogonal (E := E) (K := subspaceBall E) (fun _ hx => hx.2) 0 q hq
  simpa only [zero_add,← homogeneousEval_atom,homogeneousEval_zero_vector] using h

private theorem hBall_one (E : Submodule ℝ (Space n)) (v : Dir n) (hv : (v : Space n) ∈ E) :
    homogeneousEval (atom (subspaceBall E)) v.val = 1 := by
  rw [homogeneousEval_dir,eval_atom]
  have hn : ‖(v : Space n)‖ = 1 := by simp
  obtain ⟨y,hy,hy'⟩ := exists_supportPoint (subspaceBall E) v
  apply le_antisymm
  · rw [← hy']
    have hb : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy.1
    exact (real_inner_le_norm y v.val).trans (by simpa [hn] using hb)
  · have hb : v.val ∈ (subspaceBall E).carrier := ⟨by simp [Metric.mem_closedBall],hv⟩
    simpa [real_inner_self_eq_norm_sq,hn] using inner_le_supportFn (subspaceBall E) v hb

/-- A single actual virtual body agrees with `z` on the entire equatorial
subspace. It vanishes on all affine chart points with transverse coordinate
of norm at most `R`, and, simultaneously, on all rays based there whose
outgoing directions have zero trace. -/
theorem equatorial_extension (E : Submodule ℝ (Space n)) (z : Virtual n) (R : ℝ) :
    ∃ z₀ : Virtual n,
      (∀ q ∈ Eᗮ, homogeneousEval z₀ q = homogeneousEval z q) ∧
      (∀ (v : Dir n), v.val ∈ E → ∀ (x a : Space n), x ∈ Eᗮ → a ∈ Eᗮ → ‖x‖ ≤ R →
        homogeneousEval z a = 0 → ∀ t : ℝ, 0 ≤ t → homogeneousEval z₀ (v.val+(x+t • a)) = 0) := by
  obtain ⟨L,hL⟩ := homogeneousEval_lipschitz z
  let M := (L : ℝ)*(1+R)
  let H := atom (subspaceBall E)
  obtain ⟨p,hp⟩ := homogeneous_positive_part (z-M • H)
  obtain ⟨q,hq⟩ := homogeneous_positive_part (-z-M • H)
  refine ⟨p-q,?_,?_⟩
  · intro x hx
    simp only [map_sub,map_smul,map_neg,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,hp,hq,
      show homogeneousEval H x = 0 from hBall_zero E hx,mul_zero,sub_zero]
    rcases le_total 0 (homogeneousEval z x) with h | h <;> simp [h]
  · intro v hv x a hx ha hXR ha0 t ht
    have hb : |homogeneousEval z (v.val+(x+t • a))| ≤ M := by
      have Hbound := bounded_on_ray hL a (v.val+x) ha0 (fun s hs => homogeneousEval_smul z s hs a) t ht
      rw [add_assoc] at Hbound
      apply Hbound.trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      exact (norm_add_le v.val x).trans (by simpa using hXR)
    have hbH : homogeneousEval H (v.val+(x+t • a)) = 1 := by
      dsimp only [H]
      rw [homogeneousEval_atom]
      rw [homogeneousSupport_add_orthogonal (E := E) (K := subspaceBall E) (fun _ hy => hy.2) _ _ (Eᗮ.add_mem hx (Eᗮ.smul_mem t ha))]
      simpa only [homogeneousEval_atom] using hBall_one E v hv
    have Hpos := (abs_le.mp hb).2
    have Hneg := (abs_le.mp hb).1
    simp only [map_sub,map_neg,map_smul,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,hp,hq,hbH,mul_one]
    rw [max_eq_right (by linarith only [Hpos]),max_eq_right (by linarith only [Hneg]),sub_self]

end AFStability.Graph
