import AFPart2.Compact
import AFPart2.Geometry
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace AFPart2.Replacement
open Geometry

/-- Euclidean linear functions on the unit sphere, as continuous functions. -/
def sphereLinear (n : ℕ) : Space n →ₗ[ℝ] C(Dir n, ℝ) where
  toFun v := ⟨linearFn v, continuous_const.inner continuous_subtype_val⟩
  map_add' x y := by ext u; simp [linearFn, inner_add_left]
  map_smul' t x := by ext u; simp [linearFn, real_inner_smul_left]

/-- Lemma 6.3 in measure-theoretic form, with actual weak convergence and
a spanning limiting support. -/
theorem limitLinearity {n : ℕ} (μ : Area n) (μj : ℕ → Area n)
    (hm : Tendsto μj atTop (𝓝 μ)) (f : C(Dir n, ℝ))
    (hspan : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤)
    (hlin : ∀ j, ∃ s : Space n, ∀ u ∈ supp (μj j), f u = linearFn s u) :
    ∃ s : Space n, ∀ u ∈ supp μ, f u = linearFn s u := by
  classical
  let L := sphereLinear n
  let W := L.range
  choose s hs using hlin
  let r (j : ℕ) : W := L.rangeRestrict (s j)
  have faith (w : W) (hw : ∀ u ∈ (μ : Measure (Dir n)).support, (w : C(Dir n, ℝ)) u = 0) :
      w = 0 := by
    obtain ⟨v, hv⟩ := w.property
    have hz : Submodule.span ℝ (Subtype.val '' supp μ) ≤
        (innerSL ℝ v).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro x ⟨u, hu, rfl⟩
      change linearFn v u = 0
      change (L v) u = 0
      rw [hv]
      exact hw u hu
    rw [hspan] at hz
    have hvv := hz (show v ∈ (⊤ : Submodule ℝ (Space n)) from trivial)
    change inner ℝ v v = 0 at hvv
    apply Subtype.ext
    rw [← hv, inner_self_eq_zero.mp hvv, map_zero]
    rfl
  have hsmall (j : ℕ) : absIntegral (μj j) (f - (r j : C(Dir n, ℝ))) = 0 := by
    unfold absIntegral
    apply integral_eq_zero_of_ae
    filter_upwards [(μj j : Measure (Dir n)).support_mem_ae] with u hu
    change |f u - linearFn (s j) u| = 0
    simp [hs j u hu]
  obtain ⟨w, hw⟩ := compact_representations W μ μj hm f r faith
    (by simp_rw [hsmall]; exact tendsto_const_nhds)
  obtain ⟨v, hv⟩ := w.property
  exact ⟨v, fun u hu => (hw u hu).trans (congrArg (fun g : C(Dir n, ℝ) => g u) hv.symm)⟩

end AFPart2.Replacement
