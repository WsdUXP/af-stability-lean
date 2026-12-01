import AFStability.Gluing

/-! Lemma 2.3 from the stability paper. Mass-preserving projection identifies
the two traces at opposite ends of each edge, leaving four distinct measures. -/

open AFPart2 AFPart2.Geometry MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

namespace AFStability.Gluing
variable {n : ℕ}

/-- The decomposition of the induction correction, with the two applications
of intrinsic duality on its changed blocks. The last two estimates are the
single-component duality estimates of §1. -/
structure CornerCorrection (g : Fn n) (W : Submodule ℝ (Fn n))
    (E F : Submodule ℝ (Space n)) (a b : Area n) (ε : ℝ) where
  w : W
  ηa : Fn n
  ηb : Fn n
  zeroA : ∀ u ∈ supp a, ηa u = 0
  zeroB : ∀ u ∈ supp b, ηb u = 0
  error : absIntegral (a+b) (g - (w.val+ηa+ηb)) ≤ ε
  dualA : ∃ t ∈ E, absIntegral b (ηa-lin n t) ≤ absIntegral b (g - (w.val+ηa+ηb))
  dualB : ∃ t ∈ F, absIntegral a (ηb-lin n t) ≤ absIntegral a (g - (w.val+ηa+ηb))

/-- Remove the two changed-block corrections at a single corner. -/
theorem reducedCorner {g : Fn n} {W : Submodule ℝ (Fn n)} {E F : Submodule ℝ (Space n)}
    {a b : Area n} {ε : ℝ} (h : CornerCorrection g W E F a b ε)
    (linear : ∀ s, lin n s ∈ W) (ha : orthogonalSupport E a) (hb : orthogonalSupport F b) :
    ∃ w ∈ W, absIntegral a (g-w) ≤ 2*ε ∧ absIntegral b (g-w) ≤ 2*ε := by
  obtain ⟨ta,hta,da⟩ := h.dualA
  obtain ⟨tb,htb,db⟩ := h.dualB
  let r := h.w.val + h.ηa + h.ηb
  let w := h.w.val + lin n ta + lin n tb
  have he := h.error
  change absIntegral (a+b) (g-r) ≤ ε at he
  rw [l1_add_measure] at he
  have h1 : absIntegral a (g-r) ≤ ε := by linarith [absIntegral_nonneg b (g-r)]
  have h2 : absIntegral b (g-r) ≤ ε := by linarith [absIntegral_nonneg a (g-r)]
  change absIntegral b (h.ηa-lin n ta) ≤ absIntegral b (g-r) at da
  change absIntegral a (h.ηb-lin n tb) ≤ absIntegral a (g-r) at db
  refine ⟨w,W.add_mem (W.add_mem h.w.property (linear ta)) (linear tb),?_,?_⟩
  · have hh : absIntegral a (g-w) = absIntegral a ((g-r)+(h.ηb-lin n tb)) := by
      apply l1_congr_support
      intro u hu
      simp only [r,w,ContinuousMap.sub_apply,ContinuousMap.add_apply,h.zeroA u hu,
        lin_vanishes ha hta u hu]
      ring
    rw [hh]
    linarith [l1_add a (g-r) (h.ηb-lin n tb)]
  · have hh : absIntegral b (g-w) = absIntegral b ((g-r)+(h.ηa-lin n ta)) := by
      apply l1_congr_support
      intro u hu
      simp only [r,w,ContinuousMap.sub_apply,ContinuousMap.add_apply,h.zeroB u hu,
        lin_vanishes hb htb u hu]
      ring
    rw [hh]
    linarith [l1_add b (g-r) (h.ηa-lin n ta)]

private theorem compareCorner {g u v : Fn n} {W : Submodule ℝ (Fn n)}
    {E : Submodule ℝ (Space n)} {μ ν : Area n} {ε K : ℝ} (hK : 0 ≤ K)
    (comparison : TraceComparison E μ ν W K) (hu : u ∈ W) (hv : v ∈ W)
    (first : absIntegral ν (g-u) ≤ 2*ε) (second : absIntegral ν (g-v) ≤ 2*ε) :
    ∃ s ∈ E, absIntegral μ (u-v-lin n s) ≤ K * (4*ε) := by
  obtain ⟨s,hs,hh⟩ := comparison (u-v) (W.sub_mem hu hv)
  refine ⟨s,hs,hh.trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  have ht := l1_triangle ν u g v
  rw [l1_sub_comm ν u g] at ht
  linarith

/-- Lemma 2.3. Here a₀,a₁ are the first-block traces indexed by the
second replacement, and b₀,b₁ the second-block traces indexed by the first
replacement, as in the two identities of the projection formula. -/
theorem threeCornerGluing (g : Fn n) (W : Submodule ℝ (Fn n))
    (E F : Submodule ℝ (Space n)) (a₀ a₁ b₀ b₁ : Area n) {ε K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (linear : ∀ s, lin n s ∈ W)
    (ha₀ : orthogonalSupport E a₀) (ha₁ : orthogonalSupport E a₁)
    (hb₀ : orthogonalSupport F b₀) (hb₁ : orthogonalSupport F b₁)
    (c₁ : TraceComparison F a₀ b₁ W K₁) (c₂ : TraceComparison E b₀ a₁ W K₂)
    (h₁₀ : CornerCorrection g W E F a₀ b₁ ε) (h₀₁ : CornerCorrection g W E F a₁ b₀ ε)
    (h₁₁ : CornerCorrection g W E F a₁ b₁ ε) :
    ∃ w ∈ W, absIntegral (a₀+b₀) (g-w) ≤ 4*(1+K₁+K₂)*ε := by
  obtain ⟨u,hu,ua,ub⟩ := reducedCorner h₁₀ linear ha₀ hb₁
  obtain ⟨v,hv,va,vb⟩ := reducedCorner h₀₁ linear ha₁ hb₀
  obtain ⟨t,ht,ta,tb⟩ := reducedCorner h₁₁ linear ha₁ hb₁
  obtain ⟨sF,hsF,hF⟩ := compareCorner hK₁ c₁ hu ht ub tb
  obtain ⟨sE,hsE,hE⟩ := compareCorner hK₂ c₂ hv ht va ta
  let w := t + lin n sE + lin n sF
  refine ⟨w,W.add_mem (W.add_mem ht (linear sE)) (linear sF),?_⟩
  have aEq : absIntegral a₀ (g-w) = absIntegral a₀ ((g-u)+(u-t-lin n sF)) := by
    apply l1_congr_support
    intro x hx
    simp only [w,ContinuousMap.sub_apply,ContinuousMap.add_apply,lin_vanishes ha₀ hsE x hx]
    ring
  have bEq : absIntegral b₀ (g-w) = absIntegral b₀ ((g-v)+(v-t-lin n sE)) := by
    apply l1_congr_support
    intro x hx
    simp only [w,ContinuousMap.sub_apply,ContinuousMap.add_apply,lin_vanishes hb₀ hsF x hx]
    ring
  rw [l1_add_measure,aEq,bEq]
  linarith [l1_add a₀ (g-u) (u-t-lin n sF),l1_add b₀ (g-v) (v-t-lin n sE)]

end AFStability.Gluing
