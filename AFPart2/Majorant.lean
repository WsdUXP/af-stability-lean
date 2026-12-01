import Mathlib.Analysis.Convex.Cone.Extension
import AFPart2.Geometry
import Mathlib.Tactic.Linarith

/-! The supporting hyperplane in the proof of prop:sim. Positive atomic
weights form a cone. A linear functional which is nonpositive on centered
positive weights has a linear majorant depending only on the first moment.
The statement permits singular original and replacement measures. -/
noncomputable section
namespace AFPart2.Replacement
open AFPart2.Geometry
open Set

theorem supportingMajorant {W E : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup E] [Module ℝ E]
    (positive : ConvexCone ℝ W) (moment : W →ₗ[ℝ] E) (value : W →ₗ[ℝ] ℝ)
    (onto : ∀ x : E, ∃ w ∈ positive, moment w = x)
    (centered : ∀ w ∈ positive, moment w = 0 → value w ≤ 0) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ w ∈ positive, value w ≤ L (moment w) := by
  let cone : ConvexCone ℝ (E × ℝ) :=
    { carrier := {p | ∃ w ∈ positive, moment w = p.1 ∧ -(value w) ≤ p.2}
      smul_mem' := by
        intro c hc p hp
        obtain ⟨w, hw, hm, hv⟩ := hp
        refine ⟨c • w, positive.smul_mem hc hw, by simp [hm], ?_⟩
        simpa [mul_neg] using mul_le_mul_of_nonneg_left hv hc.le
      add_mem' := by
        rintro p ⟨w, hw, hm, hv⟩ q ⟨z, hz, hn, ht⟩
        exact ⟨w + z, positive.add_mem hw hz, by simp [hm,hn],
          by change -value (w + z) ≤ p.2 + q.2; rw [map_add]; linarith⟩ }
  let axis := (LinearMap.fst ℝ E ℝ).ker
  let proj := (LinearMap.snd ℝ E ℝ).toPMap axis
  have hp : ∀ x : proj.domain, x.val ∈ cone → 0 ≤ proj x := by
    rintro x ⟨w,hw,hm,hv⟩
    have h0 : x.val.1 = 0 := x.property
    have hneg := centered w hw (hm.trans h0)
    change 0 ≤ x.val.2
    linarith
  have hd : ∀ p : E × ℝ, ∃ x : proj.domain, x.val + p ∈ cone := by
    intro p
    obtain ⟨w,hw,hm⟩ := onto p.1
    refine ⟨⟨(0,-value w - p.2), rfl⟩,w,hw,by simpa using hm,?_⟩
    change -(value w) ≤ -value w - p.2 + p.2
    linarith
  obtain ⟨g, hg, hpos⟩ := riesz_extension cone proj hp hd
  let L := g.comp (LinearMap.inl ℝ E ℝ)
  refine ⟨L, ?_⟩
  intro w hw
  have hcone : (moment w,-value w) ∈ cone := ⟨w,hw,rfl,le_rfl⟩
  have hv := hpos _ hcone
  have ha := hg (⟨(0,-value w),rfl⟩ : proj.domain)
  change g (0,-value w) = -value w at ha
  have he : (moment w,-value w) = (moment w,0) + (0,-value w) := by simp
  rw [he,map_add,ha] at hv
  change value w ≤ g (moment w,0)
  linarith

def nonnegativeWeights (ι : Type*) : ConvexCone ℝ (ι →₀ ℝ) where
  carrier := {w | ∀ i, 0 ≤ w i}
  smul_mem' := by
    intro c hc w hw i
    exact mul_nonneg hc.le (hw i)
  add_mem' := by
    intro w hw v hv i
    exact add_nonneg (hw i) (hv i)

/-- The positive hull of the unit sphere is the whole Euclidean space. -/
theorem positiveMoment_onto {n : ℕ} (x : Space n) :
    ∃ w ∈ nonnegativeWeights (Dir n),
      Finsupp.linearCombination ℝ (fun u : Dir n => (u : Space n)) w = x := by
  classical
  by_cases hz : x = 0
  · exact ⟨0, fun _ => le_rfl, by simp [hz]⟩
  have hnorm := norm_pos_iff.mpr hz
  let u : Dir n := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']⟩
  refine ⟨Finsupp.single u ‖x‖, fun i => ?_, ?_⟩
  · by_cases h : u = i <;> simp [h,hnorm.le]
  · simp [u,smul_smul,hnorm.ne']

/-- Sphere version of the concave-envelope step. The hypothesis is just the
inequality on finite positive weighted combinations with zero barycenter. -/
theorem sphereMajorant {n : ℕ} (g : Dir n → ℝ)
    (h : ∀ w ∈ nonnegativeWeights (Dir n),
      Finsupp.linearCombination ℝ (fun u : Dir n => (u : Space n)) w = 0 →
      Finsupp.linearCombination ℝ g w ≤ 0) :
    ∃ L : Space n →ₗ[ℝ] ℝ, ∀ u : Dir n, g u ≤ L u := by
  classical
  obtain ⟨L,hL⟩ := supportingMajorant _ _ _ positiveMoment_onto h
  refine ⟨L, fun u => ?_⟩
  have hw : Finsupp.single u (1 : ℝ) ∈ nonnegativeWeights (Dir n) := by
    intro i
    by_cases hi : u = i <;> simp [hi]
  simpa using hL _ hw

end AFPart2.Replacement
