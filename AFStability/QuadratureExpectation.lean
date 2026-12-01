import AFStability.Quadrature
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Projection

/-! The finite-dimensional expectation belongs to the convex hull of the actual
values, even for merely measurable integrable random vectors with nonclosed range. -/
noncomputable section
open Set MeasureTheory Topology
open scoped BigOperators
namespace AFStability.Quadrature
open AFPart2.Replacement

private theorem zero_mem_essential_hull {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → F} (hg : Integrable g μ)
    (hzero : ∫ x, g x ∂μ = 0) {s : Set F} (hs : ∀ᵐ x ∂μ, g x ∈ s)
    (full : ∀ D : Submodule ℝ F, (∀ᵐ x ∂μ, g x ∈ D) → D = ⊤) :
    (0 : F) ∈ convexHull ℝ s := by
  let A := affineSpan ℝ s
  have ha : ∀ᵐ x ∂μ, g x ∈ A := hs.mono (fun _ hx => subset_affineSpan ℝ s hx)
  have hz : (0 : F) ∈ A := hzero ▸ A.convex.integral_mem A.closed_of_finiteDimensional ha hg
  have hd : A.direction = ⊤ := full _ (ha.mono (fun x hx => by
    simpa using A.vsub_mem_direction hx hz))
  have htop : A = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,hz⟩).mp hd
  by_contra hn
  obtain ⟨L,hL,hb⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ s) (fun h => hn (interior_subset h))
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop)
  have hnonneg : (0 : X → ℝ) ≤ᵐ[μ] fun x => -L (g x) :=
    hs.mono (fun x hx => by simpa using hb _ (subset_convexHull ℝ s hx))
  have hi := L.integrable_comp hg
  have he : ∫ x, -L (g x) ∂μ = 0 := by rw [integral_neg,L.integral_comp_comm hg,hzero]; simp
  have hk : ∀ᵐ x ∂μ, g x ∈ LinearMap.ker L.toLinearMap := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg hi.neg).mp he] with x hx
    simpa using hx
  have hL0 := LinearMap.ker_eq_top.mp (full _ hk)
  apply hL
  ext x
  exact DFunLike.congr_fun hL0 x

/-- Richter's finite quadrature theorem for an integrable vector. For a bounded
measurable vector this applies immediately by integrability under the probability law.
The nodes are values in the original sample space. -/
theorem finiteExpectation {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (hf : Integrable f μ) :
    ∃ q : AtomicRule X, q.eval f = ∫ x, f x ∂μ := by
  classical
  let b := ∫ x, f x ∂μ
  let v (x : X) := f x - b
  have hv : Integrable v μ := hf.sub (integrable_const b)
  have hv0 : ∫ x, v x ∂μ = 0 := by simp [v, integral_sub hf (integrable_const b), b]
  let admissible (D : Submodule ℝ E) := ∀ᵐ x ∂μ, v x ∈ D
  have existsRank : ∃ n : ℕ, ∃ D : Submodule ℝ E, admissible D ∧ Module.finrank ℝ D = n :=
    ⟨_,⊤,ae_of_all _ (fun _ => Submodule.mem_top),rfl⟩
  obtain ⟨W,hW,hd⟩ := Nat.find_spec existsRank
  have hmin (D : Submodule ℝ E) (hD : admissible D) :
      Module.finrank ℝ W ≤ Module.finrank ℝ D := hd ▸ Nat.find_min' existsRank ⟨D,hD,rfl⟩
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let π := (W.linearProjOfIsCompl V hV).toContinuousLinearMap
  let g (x : X) := π (v x)
  have hfix (x : X) (hx : v x ∈ W) : (g x : E) = v x := by
    have := Submodule.linearProjOfIsCompl_apply_left hV (⟨v x,hx⟩ : W)
    exact congrArg Subtype.val this
  have hfull (D : Submodule ℝ W) (hD : ∀ᵐ x ∂μ, g x ∈ D) : D = ⊤ := by
    let D' := D.map W.subtype
    have hsub : D' ≤ W := by
      rintro x ⟨y,_,rfl⟩
      exact y.property
    have hae : admissible D' := by
      filter_upwards [hW,hD] with x hx hy
      exact ⟨g x,hy,hfix x hx⟩
    have he := Submodule.eq_of_le_of_finrank_le hsub (hmin D' hae)
    apply top_unique
    intro y _
    have hy : (y : E) ∈ D' := he.symm ▸ y.property
    obtain ⟨z,hz,hez⟩ := hy
    exact (Subtype.ext hez : z = y) ▸ hz
  let S := g '' {x | v x ∈ W}
  have hg0 : ∫ x, g x ∂μ = 0 := by rw [π.integral_comp_comm hv,hv0]; simp
  have hs : ∀ᵐ x ∂μ, g x ∈ S := hW.mono (fun x hx => ⟨x,hx,rfl⟩)
  have hm := zero_mem_essential_hull μ (π.integrable_comp hv) hg0 hs hfull
  obtain ⟨ι, _, p, w, hp, _, hw, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  choose z hz hez using fun i : ι => hp (mem_range_self i)
  have hsumv : ∑ i, w i • v (z i) = 0 := by
    have hh := congrArg W.subtype he
    simpa only [map_sum,map_smul,map_zero,← hez,Submodule.subtype_apply,hfix _ (hz _)] using hh
  let e := (Fintype.equivFin ι).symm
  let q : AtomicRule X := ⟨Fintype.card ι, fun i => z (e i),fun i => w (e i),fun i => hw _,(e.sum_comp w).trans hsum⟩
  refine ⟨q, (e.sum_comp (fun i => w i • f (z i))).trans ?_⟩
  have hh : ∑ i, w i • (f (z i) - b) = 0 := hsumv
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul,sub_eq_zero] at hh
  exact hh
end AFStability.Quadrature
