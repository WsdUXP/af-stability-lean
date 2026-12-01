import AFStability.RegularRefinement
import AFStability.TraceLift

/-! The samplewise trace bound used in the one-block barycenter construction,
obtained from stability of the sample and the positive atomic weights of U. -/
noncomputable section
open Set MeasureTheory Topology
open scoped BigOperators
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFPart2.Stability
variable {n k : ℕ}

private theorem finite_atom_pos (μ : Area n) {U : Type*} [Fintype U] (u : U → Dir n)
    (hs : (μ : Measure (Dir n)).support = range u) (j : U) : 0 < (μ : Measure (Dir n)).real {u j} := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  let s := (range u) \ {u j}
  have closed : IsClosed s := ((finite_range u).subset (diff_subset : s ⊆ range u)).isClosed
  have full : s ∈ ae (μ : Measure (Dir n)) := by
    filter_upwards [(μ : Measure (Dir n)).support_mem_ae,compl_mem_ae_iff.mpr h] with x hx hx'
    exact ⟨hs ▸ hx,hx'⟩
  have := Measure.support_subset_of_isClosed closed full (hs.symm ▸ mem_range_self j)
  exact this.2 (mem_singleton _)

/-- Finite positive atoms bound the supremum on their support by the total
absolute integral. No uniformity of the atom sizes across samples is required. -/
theorem finiteTrace_le_absIntegral {U : Type*} [Fintype U] (u : U → Dir n) (μ : Area n)
    (hs : (μ : Measure (Dir n)).support = range u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Virtual n,
      ‖restriction u z‖ ≤ B * absIntegral μ (virtualTrace n z) := by
  classical
  let wt i := (μ : Measure (Dir n)).real {u i}
  have hp := finite_atom_pos μ u hs
  let B := ∑ i, (wt i)⁻¹
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (hp i).le)
  refine ⟨B,hB,fun z => ?_⟩
  let f := virtualTrace n z
  have h0 := absIntegral_nonneg μ f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB h0)).mpr
  intro i
  have hi := integral_mono_measure (μ := (μ : Measure (Dir n)).restrict {u i})
    (ν := (μ : Measure (Dir n))) Measure.restrict_le_self (ae_of_all _ (fun x => abs_nonneg (f x)))
    (f.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [integral_singleton] at hi
  have hv : |f (u i)| ≤ (wt i)⁻¹ * absIntegral μ f := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (hp i)).mpr (by simpa [wt,absIntegral,mul_comm] using hi)
  have hbound : (wt i)⁻¹ ≤ B := Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hp j).le) (Finset.mem_univ i)
  exact hv.trans (mul_le_mul_of_nonneg_right hbound h0)

/-- All translations and the virtual bodies degenerate in an unchanged block. -/
def unchangedVirtuals (C : Refs k) (a : MaxBlock C) : Submodule ℝ (Virtual (k+2)) :=
  Submodule.span ℝ ({v | ∃ s : Space (k+2), v = atom (pointBody s)} ∪
    {v | ∃ b : MaxBlock C, b ≠ a ∧ Degenerate C b (eval v)})

theorem discard_one {C : Refs k} (a : MaxBlock C) (s : Space (k+2))
    (χ : MaxBlock C → Dir (k+2) → ℝ) (hc : ∀ b, Degenerate C b (χ b)) :
    ∃ w ∈ unchangedVirtuals C a, ∀ u : Dir (k+2),
      u.val ∈ (blockSpace C a.val)ᗮ →
        eval w u = linearFn s u + ∑ b, χ b u := by
  classical
  choose K L hK hL hd he using hc
  let v (b : MaxBlock C) := atom (K b) - atom (L b)
  have hv (b) : eval (v b) = χ b := by simp [v,he b]
  let w := atom (pointBody s) + ∑ b ∈ Finset.univ.erase a, v b
  refine ⟨w,(unchangedVirtuals C a).add_mem (Submodule.subset_span (Or.inl ⟨s,rfl⟩))
    ((unchangedVirtuals C a).sum_mem (fun b hb => Submodule.subset_span
      (Or.inr ⟨b,Finset.ne_of_mem_erase hb,⟨K b,L b,hK b,hL b,hd b,(hv b).trans (he b)⟩⟩))),fun u hu => ?_⟩
  have van (P : Body (k+2)) (hP : P.carrier ⊆ blockSpace C a.val) : supportFn P u = 0 := by
    obtain ⟨p,hp,e⟩ := exists_supportPoint P u
    exact e.symm.trans (((blockSpace C a.val).mem_orthogonal _).mp hu p (hP hp))
  have ha : χ a u = 0 := by simpa [van _ (hK a),van _ (hL a)] using congrFun (he a) u
  simp [w,hv,eval_atom,supportFn_pointBody,Finset.sum_apply,ha]

/-- At each polytopal sample, the trace estimate in Lemma 1.6 follows from
the previously proved polytopal stability theorem, after dropping the unique
block component that vanishes on the equator. -/
theorem sampleTrace_of_polytopal {U : Type*} [Fintype U] (u : U → Dir (k+2))
    (C : Refs k) (hC : Critical C) (poly : ∀ i, isPoly (C i)) (a : MaxBlock C)
    (X : TestBody (k+2)) (μ : Area (k+2)) (hμ : IsArea C X.val μ)
    (hs : (μ : Measure (Dir (k+2))).support = range u)
    (orth : ∀ i, (u i).val ∈ (blockSpace C a.val)ᗮ)
    (W : Submodule ℝ (Virtual (k+2))) (contains : unchangedVirtuals C a ≤ W) :
    ∃ l : ℕ, ∀ z : Virtual (k+2), form C z (atom (ball _)) = 0 →
      (traceDistance (restriction u) W z)^2 ≤ l * -form C z z := by
  obtain ⟨B,hB,hB'⟩ := finiteTrace_le_absIntegral u μ hs
  obtain ⟨K,hK,stable⟩ := polytopal_stability C hC poly
  obtain ⟨l,hl⟩ := exists_nat_ge ((B*K)^2)
  refine ⟨l,fun z hz => ?_⟩
  have hδ : 0 ≤ -form C z z := neg_nonneg.mpr (PartI.primitive C (PartI.ball_positive C hC) z hz)
  obtain ⟨s,χ,hχ,hclose⟩ := stable z hz
  obtain ⟨w,hw,he⟩ := discard_one a s χ hχ
  have err : absIntegral μ (virtualTrace _ (z-w)) ≤ K*Real.sqrt (-form C z z) := by
    apply le_trans _ (hclose X μ hμ)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [(μ : Measure (Dir (k+2))).support_mem_ae] with x hx
    obtain ⟨j,rfl⟩ := hs ▸ hx
    change |eval (z-w) (u j)| = _
    simp only [map_sub,Pi.sub_apply,he _ (orth j),sub_add_eq_sub_sub]
  have hdist : traceDistance (restriction u) W z ≤ ‖restriction u (z-w)‖ := by
    simpa [traceDistance,dist_eq_norm] using Metric.infDist_le_dist_of_mem
      (x := restriction u z) (s := (W.map (restriction u) : Set (U → ℝ))) ⟨w,contains hw,rfl⟩
  have h := hdist.trans ((hB' (z-w)).trans (mul_le_mul_of_nonneg_left err hB))
  have hsquare := pow_le_pow_left₀ (Metric.infDist_nonneg : 0 ≤ traceDistance (restriction u) W z) h 2
  calc
    _ ≤ (B*(K*Real.sqrt (-form C z z)))^2 := hsquare
    _ = (B*K)^2 * -form C z z := by rw [← mul_assoc,mul_pow,Real.sq_sqrt hδ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hl hδ

end AFStability.OneBlock
