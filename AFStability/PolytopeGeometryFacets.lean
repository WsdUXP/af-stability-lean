import AFStability.PolytopeGeometryPolar

/-! Faces of codimension one correspond to extreme points of the polar. -/
noncomputable section
namespace AFStability.Polar
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ}

/-- An extreme point of the polar is uniquely recovered from the subset of
vertices where its inequality is tight. Thus there are finitely many. -/
theorem finite_extreme (R : Body n) (hp : isPoly R) (o : Space n) :
    ((polar R o).extremePoints ℝ).Finite := by
  obtain ⟨V,hV⟩ := hp
  exact finite_extreme_of_halfspaces (fun i : ↥V => i.val-o) (fun _ => 1) (mem_polar_vertices hV o)

def faceSpan (R : Body n) (o : Space n) (u : Dir n) : Submodule ℝ (Space n) :=
  Submodule.span ℝ ((fun x => x-o) '' faceAt R u)

/-- The gap between an interior point and any supporting hyperplane is
uniformly positive in every unit direction. -/
theorem gap_pos {R : Body n} {o : Space n} {r : ℝ} (hr : 0 < r)
    (hc : Metric.closedBall o r ⊆ R.carrier) (u : Dir n) :
    0 < supportFn R u - linearFn o u := by
  have hu : ‖(u : Space n)‖ = 1 := by simp
  have h := inner_le_supportFn R u (hc (show o+r•(u : Space n) ∈ Metric.closedBall o r by
    simp [Metric.mem_closedBall,dist_eq_norm,norm_smul,hu,abs_of_pos hr]))
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at h
  change 0 < supportFn R u - inner ℝ o (u : Space n)
  linarith

/-- Translating the points of a supporting face relative to an interior
origin increases the dimension of their direction space by exactly one. -/
theorem finrank_faceSpan {R : Body n} {o : Space n} (u : Dir n)
    (hg : 0 < supportFn R u - linearFn o u) :
    Module.finrank ℝ (faceSpan R o u) = Module.finrank ℝ (Submodule.span ℝ (faceAt R u - faceAt R u)) + 1 := by
  let D := Submodule.span ℝ (faceAt R u - faceAt R u)
  obtain ⟨x,hx,hxu⟩ := exists_supportPoint R u
  have hxF : x ∈ faceAt R u := ⟨hx,hxu⟩
  let b := x-o
  have hD : D ≤ (innerSL ℝ (u : Space n)).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,z,hz,rfl⟩
    change inner ℝ (u : Space n) (y-z) = 0
    rw [inner_sub_right,real_inner_comm y (u : Space n),real_inner_comm z (u : Space n)]
    exact sub_eq_zero.mpr (hy.2.trans hz.2.symm)
  have hnot : b ∉ D := by
    intro hh
    have hb := hD hh
    change inner ℝ (u : Space n) (x-o) = 0 at hb
    rw [real_inner_comm,inner_sub_left,hxu] at hb
    exact hg.ne' hb
  have hn : b ≠ 0 := fun h => hnot (h ▸ D.zero_mem)
  have hbx : b ∈ faceSpan R o u := Submodule.subset_span ⟨x,hxF,rfl⟩
  have eq : faceSpan R o u = D ⊔ ℝ ∙ b := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      have hyx : y-x ∈ D := Submodule.subset_span ⟨y,hy,x,hxF,rfl⟩
      change y-o ∈ D ⊔ ℝ ∙ b
      rw [show y-o = (y-x)+b by dsimp [b]; abel]
      exact add_mem (Submodule.mem_sup_left hyx) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
    · apply sup_le _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hbx)
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,z,hz,rfl⟩
      have hy' : y-o ∈ faceSpan R o u := Submodule.subset_span ⟨y,hy,rfl⟩
      have hz' : z-o ∈ faceSpan R o u := Submodule.subset_span ⟨z,hz,rfl⟩
      simpa only [sub_sub_sub_cancel_right] using sub_mem hy' hz'
  have hd := D.finrank_sup_add_finrank_inf_eq (ℝ ∙ b)
  rw [← eq, (Submodule.disjoint_span_singleton_of_notMem hnot).eq_bot,finrank_span_singleton hn] at hd
  simpa [D] using hd

def normalPolar (R : Body n) (o : Space n) (u : Dir n) : Space n :=
  (supportFn R u - linearFn o u)⁻¹ • (u : Space n)

theorem normalPolar_mem {R : Body n} {o : Space n} {u : Dir n}
    (hg : 0 < supportFn R u - linearFn o u) : normalPolar R o u ∈ polar R o := by
  intro x hx
  rw [normalPolar,real_inner_smul_right,inner_sub_left,← div_eq_inv_mul,div_le_one hg]
  exact sub_le_sub_right (inner_le_supportFn R u hx) _

theorem normalPolar_tight {R : Body n} {o : Space n} {u : Dir n}
    (hg : 0 < supportFn R u - linearFn o u) {x : Space n} (hx : x ∈ faceAt R u) :
    inner ℝ (x-o) (normalPolar R o u) = 1 := by
  rw [normalPolar,real_inner_smul_right,inner_sub_left,show inner ℝ x (u : Space n) = supportFn R u from hx.2,← div_eq_inv_mul]
  exact div_self hg.ne'

/-- A facet's supporting functional, normalized to polar height one, is an
extreme point of the polar. -/
theorem normalPolar_extreme {R : Body n} {o : Space n} {u : Dir n}
    (hg : 0 < supportFn R u - linearFn o u) (hf : u ∈ facetNormals R) :
    normalPolar R o u ∈ (polar R o).extremePoints ℝ := by
  have hd := finrank_faceSpan u hg
  have hs : faceSpan R o u = ⊤ := Submodule.eq_top_of_finrank_eq
    (hd.trans (hf.trans finrank_euclideanSpace_fin.symm))
  apply mem_extremePoints_iff_left.mpr
  refine ⟨normalPolar_mem hg, ?_⟩
  rintro p hp q hq ⟨a,b,ha,hb,hab,he⟩
  apply eq_of_spanning_tests hs
  rintro _ ⟨x,hx,rfl⟩
  have ht := normalPolar_tight hg hx
  rw [← he,inner_add_right,real_inner_smul_right,real_inner_smul_right] at ht
  rw [normalPolar_tight hg hx]
  apply le_antisymm (hp x hx.1)
  by_contra! hlt
  nlinarith only [ht, hab, mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr (hq x hx.1))]

end AFStability.Polar
