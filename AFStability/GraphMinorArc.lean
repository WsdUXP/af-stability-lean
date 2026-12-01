import AFStability.GraphPolyhedralMeasure

/-! The shorter spherical edge determined by two independent normal rays,
with its actual unit tangents and common supporting point. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

structure MinorArc (u v : Dir n) where
  length : ℝ
  positive : 0 < length
  short : length < Real.pi
  tangent : TangentDir u
  incoming : TangentDir v
  endpoint : v.val = circle u.val tangent.val.val length
  backward : incoming.val.val = Real.sin length • u.val - Real.cos length • tangent.val.val

private theorem tangent_mem {u : Dir n} {a : Space n} (h : inner ℝ u.val a = 0) : a ∈ faceSpace u := by
  change a ∈ (ℝ ∙ u.val)ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact h

theorem minorArc_exists (u v : Dir n) (low : -1 < inner ℝ u.val v.val)
    (high : inner ℝ u.val v.val < 1) : Nonempty (MinorArc u v) := by
  let L := Real.arccos (inner ℝ u.val v.val)
  have hlo : 0 < L := Real.arccos_pos.mpr high
  have hhi : L < Real.pi := Real.arccos_lt_pi.mpr low
  have hs : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hlo hhi
  have hc : inner ℝ u.val v.val = Real.cos L := (Real.cos_arccos low.le high.le).symm
  have un : ‖u.val‖ = 1 := by simp
  have vn : ‖v.val‖ = 1 := by simp
  let w := v.val - Real.cos L • u.val
  have perp : inner ℝ u.val w = 0 := by
    simp [w,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,un,hc]
  have wn : ‖w‖ = Real.sin L := by
    have e := norm_sub_sq_real v.val (Real.cos L • u.val)
    change ‖w‖^2 = _ at e
    rw [real_inner_smul_right,real_inner_comm u.val v.val,hc,vn,norm_smul,un,mul_one,Real.norm_eq_abs,sq_abs] at e
    nlinarith [Real.sin_sq_add_cos_sq L,norm_nonneg w]
  let a := (Real.sin L)⁻¹ • w
  have an : ‖a‖ = 1 := by simp [a,norm_smul,Real.norm_eq_abs,abs_of_pos hs,wn,hs.ne']
  have ao : inner ℝ u.val a = 0 := by simp [a,real_inner_smul_right,perp]
  let a' : TangentDir u := ⟨⟨a,tangent_mem ao⟩,by simpa [Metric.mem_sphere] using an⟩
  have endp : v.val = circle u.val a L := by
    rw [circle,show Real.sin L • a = w by simp [a,smul_smul,hs.ne']]
    dsimp [w]; abel
  let b := Real.sin L • u.val - Real.cos L • a
  have bo : inner ℝ v.val b = 0 := by
    rw [endp]
    simp [circle,b,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,un,an,ao,(real_inner_comm u.val a).trans ao]
    ring
  have bn : ‖b‖ = 1 := by
    have e := norm_sub_sq_real (Real.sin L • u.val) (Real.cos L • a)
    change ‖b‖^2 = _ at e
    simp [norm_smul,Real.norm_eq_abs,sq_abs,un,an,real_inner_smul_left,real_inner_smul_right,ao] at e
    rcases e with e | e
    · exact e
    · linarith [norm_nonneg b]
  exact ⟨⟨L,hlo,hhi,a',⟨⟨b,tangent_mem bo⟩,by simpa [Metric.mem_sphere] using bn⟩,endp,rfl⟩⟩

/-- A common support point of the two endpoint normals supports every
direction of their shorter great-circle arc. -/
theorem MinorArc.common_support {u v : Dir n} (q : MinorArc u v) (K : Body n)
    (p : Space n) (mem : p ∈ K.carrier) (hu : inner ℝ p u.val = supportFn K u)
    (hv : inner ℝ p v.val = supportFn K v) (s : ℝ) (hs : s ∈ Icc 0 q.length) :
    homogeneousSupport K (circle u.val q.tangent.val.val s) =
      inner ℝ p (circle u.val q.tangent.val.val s) := by
  let a := q.tangent.val.val
  have sinL := Real.sin_pos_of_pos_of_lt_pi q.positive q.short
  have sinS := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans q.short.le)
  have sinD := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.2) ((sub_le_self _ hs.1).trans q.short.le)
  have arc (x : Space n) :
      Real.sin q.length * inner ℝ x (circle u.val a s) =
      Real.sin (q.length-s)*inner ℝ x u.val + Real.sin s*inner ℝ x v.val := by
    rw [q.endpoint,Real.sin_sub]
    simp only [circle,inner_add_right,real_inner_smul_right,a]
    ring
  apply IsGreatest.csSup_eq
  refine ⟨⟨p,mem,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply (mul_le_mul_iff_right₀ sinL).mp
  change Real.sin q.length * inner ℝ x (circle u.val a s) ≤ Real.sin q.length * inner ℝ p (circle u.val a s)
  rw [arc,arc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((inner_le_supportFn K u hx).trans_eq hu.symm) sinD)
    (mul_le_mul_of_nonneg_left ((inner_le_supportFn K v hx).trans_eq hv.symm) sinS)

end AFStability.Graph
