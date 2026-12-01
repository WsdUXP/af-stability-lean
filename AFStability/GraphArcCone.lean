import AFStability.GraphMinorArc

/-! Characterization of the shorter arc by its positive normal cone and
orientation by its angular parameter. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

theorem MinorArc.tangent_ortho {u v : Dir n} (q : MinorArc u v) :
    inner ℝ u.val q.tangent.val.val = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.tangent.val.property

theorem circle_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e a : E) (r s : ℝ) :
    circle (circle e a r) ((-Real.sin r) • e + Real.cos r • a) s = circle e a (s+r) := by
  simp only [circle,Real.cos_add,Real.sin_add,smul_add,smul_smul,add_smul,sub_smul]
  module

theorem MinorArc.lin_sine {u v : Dir n} (q : MinorArc u v) (s : ℝ) :
    Real.sin q.length • circle u.val q.tangent.val.val s =
      Real.sin (q.length-s) • u.val + Real.sin s • v.val := by
  rw [q.endpoint,Real.sin_sub]
  simp only [circle,smul_add,smul_smul,sub_smul]
  module

theorem MinorArc.positive_combination {u v : Dir n} (q : MinorArc u v) (s : ℝ)
    (hs : s ∈ Icc 0 q.length) :
    ∃ c ≥ (0:ℝ), ∃ d ≥ (0:ℝ), circle u.val q.tangent.val.val s = c • u.val+d • v.val := by
  have pos := Real.sin_pos_of_pos_of_lt_pi q.positive q.short
  have left := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.2) ((sub_le_self _ hs.1).trans q.short.le)
  have right := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans q.short.le)
  refine ⟨(Real.sin q.length)⁻¹*Real.sin (q.length-s),mul_nonneg (inv_nonneg.mpr pos.le) left,
    (Real.sin q.length)⁻¹*Real.sin s,mul_nonneg (inv_nonneg.mpr pos.le) right,?_⟩
  have h := congrArg (fun z : Space n => (Real.sin q.length)⁻¹ • z) (q.lin_sine s)
  simpa only [smul_smul,inv_mul_cancel₀ pos.ne',one_smul,smul_add] using h

/-- Every unit ray in the closed positive span of the endpoints has one
and only one parameter in the indicated arclength interval. -/
theorem MinorArc.parameter_of_combination {u v : Dir n} (q : MinorArc u v)
    (w : Dir n) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (expr : w.val = c • u.val + d • v.val) :
    ∃! s : ℝ, s ∈ Icc 0 q.length ∧ w.val = circle u.val q.tangent.val.val s := by
  let a := q.tangent.val.val
  let L := q.length
  let x := c + d * Real.cos L
  let y := d*Real.sin L
  have un : ‖u.val‖ = 1 := by simp
  have an : ‖a‖ = 1 := by change ‖q.tangent.val‖ = 1; simp
  have ao : inner ℝ u.val a = 0 := q.tangent_ortho
  have hw : w.val = x • u.val + y • a := by
    rw [expr,q.endpoint]; simp only [circle,x,y,a,L,smul_add,smul_smul,add_smul]; abel
  have unit : x^2+y^2 = 1 := by
    have e := norm_add_sq_real (x • u.val) (y • a)
    rw [←hw] at e
    simpa [norm_smul,real_inner_smul_left,real_inner_smul_right,ao,un,an,sq_abs] using e.symm
  have yr : 0 ≤ y := mul_nonneg hd (Real.sin_pos_of_pos_of_lt_pi q.positive q.short).le
  have lo : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hi : x ≤ 1 := by nlinarith [sq_nonneg y]
  let s := Real.arccos x
  have s0 : 0 ≤ s := Real.arccos_nonneg _
  have sπ : s ≤ Real.pi := Real.arccos_le_pi _
  have cosS : Real.cos s = x := Real.cos_arccos lo hi
  have sinS : Real.sin s = y := by
    have eq := Real.sin_sq_add_cos_sq s
    rw [cosS] at eq
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi s0 sπ]
  have sL : s ≤ L := by
    by_contra! hlt
    have sinD := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [q.positive] : s-L < Real.pi)
    rw [Real.sin_sub,cosS,sinS] at sinD
    dsimp only [x,y] at sinD
    nlinarith [mul_nonneg hc (Real.sin_pos_of_pos_of_lt_pi q.positive q.short).le]
  refine ⟨s,⟨⟨s0,sL⟩,by simpa only [circle,cosS,sinS,a] using hw⟩,?_⟩
  rintro t ⟨ht,wt⟩
  have innerW : inner ℝ u.val w.val = x := by rw [hw]; simp [inner_add_right,real_inner_smul_right,ao,un]
  rw [wt,circle] at innerW
  have eq : Real.cos t = x := by simpa [inner_add_right,real_inner_smul_right,q.tangent_ortho,real_inner_self_eq_norm_sq,un] using innerW
  change t = Real.arccos x
  rw [←eq,Real.arccos_cos ht.1 (ht.2.trans q.short.le)]

end AFStability.Graph
