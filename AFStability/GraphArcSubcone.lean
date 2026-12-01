import AFStability.GraphArcCone
import AFStability.GraphRefinedCones

/-! The two-cone subdivision, in arclength coordinates on the shorter arc. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ} {u v : Dir n}
namespace MinorArc
variable (q : MinorArc u v)

theorem tangent_norm : ‖q.tangent.val.val‖ = 1 := by change ‖q.tangent.val‖ = 1; simp

def point (r : ℝ) : Dir n := ⟨circle u.val q.tangent.val.val r,by
  simp only [Metric.mem_sphere,dist_zero_right]; exact circle_norm _ _ (by simp) q.tangent_norm q.tangent_ortho r⟩

def velocity (r : ℝ) : Space n := (-Real.sin r) • u.val + Real.cos r • q.tangent.val.val

theorem velocity_norm (r : ℝ) : ‖q.velocity r‖ = 1 := by
  rw [←circle_speed u.val q.tangent.val.val (by simp) q.tangent_norm q.tangent_ortho r,(hasDerivAt_circle _ _ _).deriv]
  rfl

theorem velocity_perp (r : ℝ) : inner ℝ (q.point r).val (q.velocity r) = 0 := by
  simp [point,circle,velocity,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    q.tangent_ortho,(real_inner_comm u.val q.tangent.val.val).trans q.tangent_ortho,q.tangent_norm]
  ring

def tangentAt (r : ℝ) : TangentDir (q.point r) :=
  ⟨⟨q.velocity r,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (q.velocity_perp r)⟩,
   by simpa only [Metric.mem_sphere,dist_zero_right] using q.velocity_norm r⟩

def backwardAt (r : ℝ) : TangentDir (q.point r) :=
  ⟨-((q.tangentAt r).val),by simpa only [Metric.mem_sphere,dist_zero_right,norm_neg] using
    (show ‖(q.tangentAt r).val‖ = 1 by simp)⟩

def subArc {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ q.length) (lt : l < r) : MinorArc (q.point l) (q.point r) where
  length := r-l
  positive := sub_pos.mpr lt
  short := (sub_le_self r hl).trans_lt (hr.trans_lt q.short)
  tangent := q.tangentAt l
  incoming := q.backwardAt r
  endpoint := by
    change circle _ _ r = circle (circle u.val q.tangent.val.val l) _ (r-l)
    rw [show (q.tangentAt l).val.val = (-Real.sin l) • u.val + Real.cos l • q.tangent.val.val from rfl,circle_shift,sub_add_cancel]
  backward := by
    change -((-Real.sin r) • u.val + Real.cos r • q.tangent.val.val) =
      Real.sin (r-l) • circle u.val q.tangent.val.val l - Real.cos (r-l) • q.velocity l
    have sinR : Real.sin r = Real.sin (r-l) * Real.cos l + Real.cos (r-l) * Real.sin l :=
      (congrArg Real.sin (sub_add_cancel r l)).symm.trans (Real.sin_add _ _)
    have cosR : Real.cos r = Real.cos (r-l) * Real.cos l - Real.sin (r-l) * Real.sin l :=
      (congrArg Real.cos (sub_add_cancel r l)).symm.trans (Real.cos_add _ _)
    rw [sinR,cosR]
    simp only [circle,velocity,smul_add,smul_smul,neg_add_rev]
    module

theorem point_injective {s t : ℝ} (hs : s ∈ Icc 0 q.length) (ht : t ∈ Icc 0 q.length)
    (eq : q.point s = q.point t) : s = t := by
  obtain ⟨c,hc,d,hd,ex⟩ := q.positive_combination t ht
  obtain ⟨r,hr,uniq⟩ := q.parameter_of_combination (q.point t) hc hd ex
  exact (uniq s ⟨hs,(congrArg Subtype.val eq).symm⟩).trans (uniq t ⟨ht,rfl⟩).symm

theorem point_mem_subcone {l r s : ℝ} (hl : 0 ≤ l) (hr : r ≤ q.length) (lt : l < r)
    (hs : s ∈ Icc 0 q.length) :
    q.point s ∈ twoCone (q.point l) (q.point r) ↔ s ∈ Icc l r := by
  let p := q.subArc hl hr lt
  have shift (t : ℝ) : p.point t = q.point (t+l) := by
    apply Subtype.ext
    exact circle_shift _ _ _ _
  constructor
  · rintro ⟨c,hc,d,hd,h⟩
    obtain ⟨t,⟨ht,eq⟩,_⟩ := p.parameter_of_combination (q.point s) hc hd h
    change t ∈ Icc 0 (r-l) at ht
    have hpt : q.point s = p.point t := Subtype.ext eq
    have inner : t+l ∈ Icc 0 q.length := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have e := q.point_injective hs inner (hpt.trans (shift t))
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro h
    have ht : s-l ∈ Icc 0 p.length := ⟨sub_nonneg.mpr h.1,sub_le_sub_right h.2 _⟩
    obtain ⟨c,hc,d,hd,eq⟩ := p.positive_combination (s-l) ht
    have e : p.point (s-l) = q.point s := (shift _).trans (by rw [sub_add_cancel])
    exact ⟨c,hc,d,hd,(congrArg Subtype.val e).symm.trans eq⟩

include q in
theorem openCone_iff {w : Dir n} :
    w ∈ openTwoCone u v ↔ w ∈ twoCone u v ∧ w ≠ u ∧ w ≠ v := by
  have pos := Real.sin_pos_of_pos_of_lt_pi q.positive q.short
  let a := q.tangent.val.val
  let b := q.incoming.val.val
  have au : inner ℝ a u.val = 0 := (real_inner_comm u.val a).trans q.tangent_ortho
  have av : inner ℝ a v.val = Real.sin q.length := by
    rw [q.endpoint]
    simp [circle,inner_add_right,real_inner_smul_right,au,a,real_inner_self_eq_norm_sq,q.tangent_norm]
  have bv : inner ℝ b v.val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp q.incoming.val.property
  have bu : inner ℝ b u.val = Real.sin q.length := by
    change inner ℝ q.incoming.val.val u.val = _
    rw [q.backward]
    simp [inner_sub_left,real_inner_smul_left,au,a,real_inner_self_eq_norm_sq,(real_inner_comm u.val a).trans q.tangent_ortho]
  constructor
  · rintro ⟨c,hc,d,hd,eq⟩
    refine ⟨⟨c,hc.le,d,hd.le,eq⟩,?_,?_⟩
    · rintro rfl
      have hh := congrArg (fun z : Space n => inner ℝ a z) eq
      simp only [inner_add_right,real_inner_smul_right,au,av,mul_zero,zero_add] at hh
      exact (mul_pos hd pos).ne' hh.symm
    · rintro rfl
      have hh := congrArg (fun z : Space n => inner ℝ b z) eq
      simp only [inner_add_right,real_inner_smul_right,bu,bv,mul_zero,add_zero] at hh
      exact (mul_pos hc pos).ne' hh.symm
  · rintro ⟨⟨c,hc,d,hd,eq⟩,wu,wv⟩
    have strictly {x y : Dir n} {t : ℝ} (ht : 0 ≤ t) (h : x.val = t • y.val) : x = y := by
      have en := congrArg norm h
      have ey : t = 1 := by simpa [norm_smul,Real.norm_of_nonneg ht,eq_comm] using en
      exact Subtype.ext (by simpa [ey] using h)
    refine ⟨c,lt_of_le_of_ne hc ?_,d,lt_of_le_of_ne hd ?_,eq⟩
    · rintro rfl
      exact wv (strictly hd (by simpa using eq))
    · rintro rfl
      exact wu (strictly hc (by simpa using eq))

theorem point_mem_open_subcone {l r s : ℝ} (hl : 0 ≤ l) (hr : r ≤ q.length) (lt : l < r)
    (hs : s ∈ Icc 0 q.length) :
    q.point s ∈ openTwoCone (q.point l) (q.point r) ↔ s ∈ Ioo l r := by
  rw [(q.subArc hl hr lt).openCone_iff,q.point_mem_subcone hl hr lt hs]
  have hl' : l ∈ Icc 0 q.length := ⟨hl,lt.le.trans hr⟩
  have hr' : r ∈ Icc 0 q.length := ⟨hl.trans lt.le,hr⟩
  constructor
  · rintro ⟨h,sl,sr⟩
    exact ⟨lt_of_le_of_ne h.1 (fun e => sl (congrArg _ e.symm)),lt_of_le_of_ne h.2 (fun e => sr (congrArg _ e))⟩
  · intro h
    exact ⟨⟨h.1.le,h.2.le⟩,fun e => h.1.ne (q.point_injective hs hl' e).symm,fun e => h.2.ne (q.point_injective hs hr' e)⟩

end MinorArc
end AFStability.Graph
