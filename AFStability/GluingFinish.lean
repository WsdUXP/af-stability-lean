import AFStability.GluingGeometry
import AFStability.Transfer
import AFStability.Statement
import AFPart2.AreaCentering

/-! Return the glued trace and the two normalization corrections to the
original collection, and change from the sum of the two testing balls to
all testing bodies simultaneously. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
open Quantitative
variable {k : ℕ}

theorem sum_except_pair {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G] (a b : ι) (h : a ≠ b)
    (f : ι → G) : f a + f b + ∑ j : {i : ι // i ≠ a ∧ i ≠ b}, f j.val = ∑ i, f i := by
  classical
  let s := (Finset.univ.erase a).erase b
  have hs : ∀ x, x ∈ s ↔ x ≠ a ∧ x ≠ b := by simp [s,and_comm]
  rw [← Finset.sum_subtype s hs f]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  have h₁ := Finset.add_sum_erase (Finset.univ.erase a) f hb
  have h₂ := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  change f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i = _
  rw [add_assoc,h₁,h₂]

private theorem point_radical (C : Refs k) (s : Space (k+2)) :
    inRadical (form C) (atom (pointBody s)) := by
  apply radical_of_tests
  intro X
  have hz := area_centered_point C X (PartI.area C X) (PartI.area_spec C X) s
  rw [← supportFn_pointBody,PartI.area_spec C X] at hz
  simpa using (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- Every trace in W has a virtual representative in the original radical. -/
theorem liftUnchanged (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (proj : ∀ i, OriginalBlockProjection C i.val (ξ i)) {w : Fn (k+2)}
    (hw : w ∈ unchangedSpace C a b ξ) :
    ∃ z : Virtual (k+2), virtualTrace _ z = w ∧ inRadical (form C) z := by
  obtain ⟨s,χ,he,hχ⟩ := hw
  have hv (i : Unchanged a b) := (show χ i ∈ component C i.val (ξ i) from hχ i)
  choose z hz ht using hv
  let r := atom (pointBody s) + ∑ i, z i
  have hr (i : Unchanged a b) : inRadical (form C) (z i) := by
    apply radical_of_tests
    intro X
    obtain ⟨t,tv⟩ := proj i X
    rw [tv _ (hz i).1,show blockIntegral (ξ i) (z i) = 0 from (hz i).2,mul_zero]
  refine ⟨r,?_,?_⟩
  · have hs : virtualTrace _ (atom (pointBody s)) = lin _ s := by
      ext u
      change eval (atom (pointBody s)) u = linearFn s u
      simp
    rw [he]
    simp [r,hs,ht]
  · intro y
    simp [r,LinearMap.sum_apply,point_radical C s y,fun i => hr i y]

/-- Insert the two changed-block terms into the representation of w. -/
theorem restoreComponents (C : Refs k) (a b : MaxBlock C) (hab : a ≠ b)
    (ξ : Unchanged a b → Area (k+2))
    (hi : ∀ i, IsIntrinsicArea C i.val.val (blockSpace C i.val.val) (ξ i))
    {w : Fn (k+2)} (hw : w ∈ unchangedSpace C a b ξ) (u v : Virtual (k+2))
    (hu : Degenerate C a (eval u)) (hv : Degenerate C b (eval v)) :
    ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ),
      (∀ i, Degenerate C i (χ i)) ∧ ∀ x, eval u x + eval v x + w x = linearFn s x + ∑ i, χ i x := by
  classical
  obtain ⟨s,ψ,h,hψ⟩ := (mem_unchanged_iff C a b ξ hi w).mp hw
  let χ (i : MaxBlock C) : Dir (k+2) → ℝ :=
    if e : i = a then eval u else if e' : i = b then eval v else ψ ⟨i,e,e'⟩
  have χa : χ a = eval u := by simp [χ]
  have χb : χ b = eval v := by simp [χ,hab.symm]
  have χo (i : Unchanged a b) : χ i.val = ψ i := by simp [χ,i.property.1,i.property.2]
  refine ⟨s,χ,?_,?_⟩
  · intro i
    by_cases ei : i = a
    · subst i; rwa [χa]
    by_cases ej : i = b
    · subst i; rwa [χb]
    exact (χo ⟨i,ei,ej⟩).symm ▸ hψ ⟨i,ei,ej⟩
  · intro x
    rw [← sum_except_pair a b hab (fun i => χ i x),h]
    simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply,χa,χb,χo]
    change _ + _ + (linearFn s x + _) = _
    ring

private theorem absMass_le_uniform (C : Refs k) (X : TestBody (k+2)) (μ : Area (k+2))
    (hμ : IsArea C X.val μ) (z : Virtual (k+2)) :
    absMass μ z ≤ ((k+2 : ℕ) * mv C (ball _) (ball _)) * ‖virtualTrace _ z‖ := by
  have mass := area_mass hμ
  have mono := PartI.monotone C X.property (ball _)
  rw [mv_symm C X.val (ball _)] at mono
  have hp := areaError_le_sup_bound (fun _ => μ) z X ‖virtualTrace _ z‖
    (fun u => (virtualTrace _ z).norm_coe_le_norm u)
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mass.le.trans (mul_le_mul_of_nonneg_left mono (by positivity))) (norm_nonneg _))

/-- The uniform transfer at the end of §2. The single representation chosen
here works for every X contained in the ball. -/
theorem finishNormalized (C : Refs k) (a b : MaxBlock C) (hab : a ≠ b)
    (ξ : Unchanged a b → Area (k+2))
    (hi : ∀ i, IsIntrinsicArea C i.val.val (blockSpace C i.val.val) (ξ i))
    (proj : ∀ i, OriginalBlockProjection C i.val (ξ i))
    (T : Body (k+2)) (hT : 0 < mv C T T)
    {K L H : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (h : ∀ f : Virtual (k+2), form C f (atom (ball _)) = 0 →
      ∃ (f₀ u v : Virtual (k+2)) (w : Fn (k+2)),
        Degenerate C a (eval u) ∧ Degenerate C b (eval v) ∧ w ∈ unchangedSpace C a b ξ ∧
        ‖virtualTrace _ (f-f₀)‖ ≤ K*Real.sqrt (-form C f f) ∧
        let g := f₀-u-v
        0 ≤ -form C g g ∧ -form C g g ≤ L*(-form C f f) ∧
        absIntegral (PartI.area C T) (virtualTrace _ g - w) ≤ H*Real.sqrt (-form C g g)) :
    Stable C := by
  let d : ℝ := (k+2 : ℕ)
  let m := d * mv C (ball _) (ball _)
  let tr := 2 * mv C (ball _) T / min 1 (mv C T T)
  have hm : 0 ≤ m := mul_nonneg (by dsimp [d]; positivity) (PartI.nonnegative C _ _)
  have htr : 0 ≤ tr := div_nonneg (mul_nonneg (by norm_num) (PartI.nonnegative C _ _)) (le_min zero_le_one hT.le)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨m*K + tr*(H+d)*Real.sqrt L,by positivity,?_⟩
  intro f hf
  obtain ⟨f₀,u,v,w,du,dv,hw,hn,hh⟩ := h f hf
  let g := f₀-u-v
  change 0 ≤ -form C g g ∧ -form C g g ≤ L*(-form C f f) ∧
    absIntegral (PartI.area C T) (virtualTrace _ g - w) ≤ H*Real.sqrt (-form C g g) at hh
  obtain ⟨hg,he,ha⟩ := hh
  obtain ⟨z,hz,hzr⟩ := liftUnchanged C a b ξ proj hw
  obtain ⟨s,χ,hχ,hs⟩ := restoreComponents C a b hab ξ hi hw u v du dv
  refine ⟨s,χ,hχ,?_⟩
  intro X μ hμ
  have htc := uniform_transfer C T hT g z hzr (PartI.area C T) (PartI.area_spec C T) X μ hμ
  have hH' : absMass (PartI.area C T) (g-z) ≤ H*Real.sqrt (-form C g g) := by
    rwa [← hz, ← map_sub] at ha
  have hr := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hL] at hr
  have hb : absMass μ (g-z) ≤ tr*(H+d)*Real.sqrt (-form C g g) := by
    rw [abs_of_nonpos (by linarith : form C g g ≤ 0)] at htc
    calc
      _ ≤ _ := htc
      _ ≤ tr*(H*Real.sqrt (-form C g g)+d*Real.sqrt (-form C g g)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hH' (le_refl _)) htr
      _ = _ := by ring
  have htri := l1_add μ (virtualTrace _ (f-f₀)) (virtualTrace _ (g-z))
  have ident : (∫ x, |eval f x - linearFn s x - ∑ i, χ i x| ∂(μ : Measure (Dir (k+2)))) =
      absIntegral μ (virtualTrace _ (f-f₀) + virtualTrace _ (g-z)) := by
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    have wz : w x = eval z x := congrArg (fun q : Fn (k+2) => q x) hz.symm
    have hx := hs x
    change eval f x - linearFn s x - _ = eval (f-f₀) x + eval (g-z) x
    simp only [g,map_sub,Pi.sub_apply]
    linarith
  rw [ident]
  apply htri.trans
  have hfu := (absMass_le_uniform C X μ hμ (f-f₀)).trans (mul_le_mul_of_nonneg_left hn hm)
  have hgu := hb.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg htr (add_nonneg hH hd)))
  change absMass μ (f-f₀) + absMass μ (g-z) ≤ _
  linarith

end AFStability.Gluing
