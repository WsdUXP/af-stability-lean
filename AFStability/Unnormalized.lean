import AFStability.QuantitativeInduction

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry AFStability.Quantitative MeasureTheory
variable {k : ℕ}

theorem mass_scale (C : Refs k) (X : Body (k+2)) (M : ℝ) (hM : 0 < M)
    (g : Virtual (k+2)) :
    absMass (PartI.area C (M • X)) g = M * absMass (PartI.area C X) g := by
  obtain ⟨v,hv,_⟩ := virtual_abs_self C (PartI.locality C) (PartI.zero_eval C) g
  have mass (Y : Body (k+2)) : absMass (PartI.area C Y) g =
      ((k+2 : ℕ) : ℝ) * form C v (atom Y) := by
    simpa only [absMass,hv] using virtual_area_representation C Y _ (PartI.area_spec C Y) v
  have he : eval (atom (M • X)-M • atom X) = 0 := by simp [supportFn_pos_smul hM.le]
  have h := PartI.zero_eval C _ he v
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    form_symm C (atom (M • X)) v,form_symm C (atom X) v] at h
  rw [mass, mass,sub_eq_zero.mp h]
  ring

private theorem absMass_ball (C : Refs k) (X : TestBody (k+2)) (t : ℝ) :
    absMass (PartI.area C X.val) (t • atom (ball _)) ≤
      |t| * (((k+2 : ℕ) : ℝ) * mv C (ball _) (ball _)) := by
  rw [Quantitative.absMass_smul_body (PartI.area_spec C X.val)
    (show (0 : Space (k+2)) ∈ (ball _).carrier from Metric.mem_closedBall_self zero_le_one)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change ((k+2 : ℕ) : ℝ) * form C (atom (ball _)) (atom X.val) ≤ _
  rw [form_atom,mv_symm C (ball _) X.val]
  exact mul_le_mul_of_nonneg_left (PartI.monotone C X.property _) (by positivity)

/-- The stability paper's unnormalized estimate. H depends only on the tuple
and the reference T. It works for all constants K and all virtual inputs.
The same correction works in any test ball of radius M, with multiplier M. -/
theorem unnormalized (C : Refs k) (hc : Critical C) (T : Body (k+2))
    (ht : 0 < mv C T T) :
    ∃ H ≥ (0 : ℝ), ∀ K ≥ (0 : ℝ), HoldsWith C K → ∀ f : Virtual (k+2),
    ∃ r : Virtual (k+2), exactExpression C (eval r) ∧
      ∀ (M : ℝ), 0 < M → ∀ X : Body (k+2), X ≤ M • ball _ →
      absMass (PartI.area C X) (f-r) ≤ M * (H * (1+K) *
        (|form C f (atom T)| + Real.sqrt |form C f f|)) := by
  let B := ball (k+2)
  let b := mv C B B
  have hb : 0 < b := PartI.ball_positive C hc
  let A := 2 * mv C B T / min 1 (mv C T T)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by norm_num) (PartI.nonnegative C B T))
    (le_min zero_le_one ht.le)
  let J := A / Real.sqrt b + 1
  let V := ((k+2 : ℕ) : ℝ) * b
  let L := A/b*V
  have hJ : 0 ≤ J := add_nonneg (div_nonneg hA (Real.sqrt_nonneg _)) zero_le_one
  have hV : 0 ≤ V := mul_nonneg (by positivity) hb.le
  have hL : 0 ≤ L := mul_nonneg (div_nonneg hA hb.le) hV
  refine ⟨J+L,add_nonneg hJ hL,fun K hK stable f => ?_⟩
  let d := |form C f (atom T)| + Real.sqrt |form C f f|
  have hd : 0 ≤ d := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let a := form C f (atom B)
  have ha : |a| ≤ A*d := af_estimate_mixedVolume C T B f (form_symm C) ht
    (PartI.primitive C ht) (PartI.nonnegative C B T) (PartI.nonnegative C B B)
  let p := f - (a/b) • atom B
  obtain ⟨h0,hpE⟩ := Quantitative.normalize (form C) (form_symm C) f (atom B)
    (show 0 < form C (atom B) (atom B) by simpa using hb)
  simp only [form_atom] at h0 hpE
  change form C p (atom B) = 0 at h0
  change -form C p p = a^2/b - form C f f at hpE
  have henergy : Real.sqrt (-form C p p) ≤ J*d := by
    have h1 : -form C p p ≤ a^2/b + |form C f f| := by
      rw [hpE]; linarith [neg_le_abs (form C f f)]
    calc
      _ ≤ Real.sqrt (a^2/b + |form C f f|) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (a^2/b) + Real.sqrt |form C f f| := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
        nlinarith [Real.sq_sqrt (div_nonneg (sq_nonneg a) hb.le),
          Real.sq_sqrt (abs_nonneg (form C f f)),mul_nonneg (Real.sqrt_nonneg (a^2/b))
          (Real.sqrt_nonneg |form C f f|)]
      _ = |a|/Real.sqrt b + Real.sqrt |form C f f| := by
        rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs]
      _ ≤ (A*d)/Real.sqrt b + d := add_le_add
        (div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
      _ = J*d := by dsimp [J]; ring
  obtain ⟨s,χ,hχ,herr⟩ := stable p h0
  have hw := hχ
  choose M' N hm hn hi eq using hw
  let r := atom (pointBody s) + ∑ i, (atom (M' i)-atom (N i))
  have hr (u : Dir (k+2)) : eval r u = linearFn s u + ∑ i, χ i u := by
    simp [r,Finset.sum_apply,eq]
  refine ⟨r,⟨s,χ,hχ,hr⟩,fun M hM X hx => ?_⟩
  obtain ⟨Y,rfl⟩ := scaledTest X hM hx
  rw [mass_scale C _ M hM]
  apply mul_le_mul_of_nonneg_left _ hM.le
  have herr' : absMass (PartI.area C Y.val) (p-r) ≤ K * Real.sqrt (-form C p p) := by
    have hh := herr Y _ (PartI.area_spec C _)
    have hsub (u : Dir (k+2)) : eval (p-r) u = eval p u - linearFn s u - ∑ i, χ i u := by
      simp only [map_sub,Pi.sub_apply,hr]; ring
    simpa only [absMass,hsub] using hh
  have hshift : |a/b| * V ≤ L*d := by
    rw [abs_div,abs_of_pos hb]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hb.le) hV).trans_eq
    dsimp [L]; ring
  have hadd : f-r = (p-r) + (a/b) • atom B := by dsimp [p]; abel
  calc
    _ ≤ absMass (PartI.area C Y.val) (p-r) + absMass (PartI.area C Y.val) ((a/b) • atom B) :=
      hadd ▸ Quantitative.absMass_triangle _ _ _
    _ ≤ K*(J*d)+ L*d := add_le_add (herr'.trans (mul_le_mul_of_nonneg_left henergy hK))
      ((absMass_ball C Y _).trans hshift)
    _ ≤ (J+L)*(1+K)*d := by nlinarith [mul_nonneg hJ hd, mul_nonneg (mul_nonneg hK hL) hd]

end AFStability
