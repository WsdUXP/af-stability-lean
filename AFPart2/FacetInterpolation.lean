import AFPart2.InnerPolytope
import AFPart2.SupportOperations

/-! Finite-facet interpolation for §5.2. Removing a single unit normal
from a finite convex hull changes its support value at precisely that normal
among the prescribed directions. This supplies interpolation by virtual
polytopes directly in the relevant subspace. -/
noncomputable section
open Set
namespace AFPart2.Geometry
variable {n : ℕ}

private def vertices (p : Finset (Dir n)) : Finset (Space n) := by
  classical exact insert 0 (p.image Subtype.val)

private def normalHull (p : Finset (Dir n)) : Body n :=
  hullBody (vertices p) (by classical exact Finset.insert_nonempty _ _)

private theorem mem_vertices {p : Finset (Dir n)} {v : Space n} :
    v ∈ vertices p ↔ v = 0 ∨ ∃ u ∈ p, (u : Space n) = v := by
  classical
  simp [vertices]

private theorem normal_unit (u : Dir n) : ‖(u : Space n)‖ = 1 := by
  simp

private theorem normalHull_in (E : Submodule ℝ (Space n)) (p : Finset (Dir n))
    (h : ∀ u ∈ p, (u : Space n) ∈ E) : (normalHull p).carrier ⊆ E := by
  apply convexHull_min _ E.convex
  intro v hv
  rcases mem_vertices.mp hv with rfl | ⟨u, hu, rfl⟩
  · exact E.zero_mem
  · exact h _ hu

private theorem hull_support_eq_one (p : Finset (Dir n)) {u : Dir n} (hu : u ∈ p) :
    supportFn (normalHull p) u = 1 := by
  let φ := (innerSL ℝ (u : Space n)).toLinearMap
  have hbound : (normalHull p).carrier ⊆ {v | φ v ≤ 1} := by
    apply convexHull_min _ (convex_halfSpace_le φ.isLinear 1)
    intro v hv
    rcases mem_vertices.mp hv with rfl | ⟨x, _, rfl⟩
    · simp
    · exact real_inner_le_one_of_norm_eq_one (normal_unit u) (normal_unit x)
  obtain ⟨v, hv, e⟩ := exists_supportPoint (normalHull p) u
  have hmem : (u : Space n) ∈ (normalHull p).carrier :=
    subset_convexHull _ _ (mem_vertices.mpr (Or.inr ⟨u, hu, rfl⟩))
  apply le_antisymm
  · rw [← e, real_inner_comm]
    exact hbound hv
  · simpa [real_inner_self_eq_norm_sq, normal_unit] using inner_le_supportFn (normalHull p) u hmem

private theorem hull_support_lt_one (p : Finset (Dir n)) {u : Dir n} (hu : u ∉ p) :
    supportFn (normalHull p) u < 1 := by
  let φ := (innerSL ℝ (u : Space n)).toLinearMap
  have hbound : (normalHull p).carrier ⊆ {v | φ v < 1} := by
    apply convexHull_min _ (convex_halfSpace_lt φ.isLinear 1)
    intro v hv
    rcases mem_vertices.mp hv with rfl | ⟨x, hx, rfl⟩
    · simp
    · apply (inner_lt_one_iff_real_of_norm_eq_one (normal_unit u) (normal_unit x)).2
      exact fun he => hu (Subtype.ext he ▸ hx)
  obtain ⟨v, hv, e⟩ := exists_supportPoint (normalHull p) u
  rw [← e, real_inner_comm]
  exact hbound hv

/-- A cardinal interpolation function on any finite set of sphere directions,
represented by a positive multiple of the difference of the support functions
of two explicit polytopes contained in the specified subspace. -/
theorem facetHat {E : Submodule ℝ (Space n)} (p : Finset (Dir n))
    (hE : ∀ u ∈ p, (u : Space n) ∈ E) {u : Dir n} (hu : u ∈ p) :
    ∃ (K L : Body n) (t : ℝ), isPoly K ∧ isPoly L ∧ K.carrier ⊆ E ∧ L.carrier ⊆ E ∧
      0 < t ∧ ∀ x ∈ p, t * (supportFn K x - supportFn L x) = if x = u then 1 else 0 := by
  classical
  let q := p.erase u
  let t := (1 - supportFn (normalHull q) u)⁻¹
  have hgap : 0 < 1 - supportFn (normalHull q) u :=
    sub_pos.mpr (hull_support_lt_one q (Finset.notMem_erase _ _))
  refine ⟨normalHull p, normalHull q, t, ⟨vertices p, rfl⟩, ⟨vertices q, rfl⟩,
    normalHull_in E p hE, normalHull_in E q (fun x hx => hE _ (Finset.mem_of_mem_erase hx)),
    inv_pos.mpr hgap, ?_⟩
  intro x hx
  by_cases h : x = u
  · subst x
    rw [if_pos rfl, hull_support_eq_one _ hu]
    exact inv_mul_cancel₀ hgap.ne'
  · rw [if_neg h, hull_support_eq_one _ hx, hull_support_eq_one q (Finset.mem_erase.mpr ⟨h, hx⟩)]
    simp

/-- Interpolation of arbitrary real data at all prescribed normals by one
virtual body. The individual atoms may be chosen as polytopes in the block. -/
theorem finiteFacetInterpolation {E : Submodule ℝ (Space n)} (p : Finset (Dir n))
    (hE : ∀ u ∈ p, (u : Space n) ∈ E) (g : Dir n → ℝ) :
    ∃ f : Virtual n, (∀ K ∈ f.support, isPoly K ∧ K.carrier ⊆ E) ∧
      ∀ x ∈ p, eval f x = g x := by
  classical
  choose K L t hk hl hKE hLE ht he using fun u : ↥p => facetHat p hE u.property
  let f : Virtual n := ∑ u : ↥p, (g u * t u) • (atom (K u) - atom (L u))
  refine ⟨f, ?_, ?_⟩
  · intro A hA
    by_contra hn
    have hK (u : ↥p) : K u ≠ A := fun h => hn (h ▸ ⟨hk u, hKE u⟩)
    have hL (u : ↥p) : L u ≠ A := fun h => hn (h ▸ ⟨hl u, hLE u⟩)
    exact Finsupp.mem_support_iff.mp hA (by
      simp [f, atom, hK, hL])
  · intro x hx
    simp only [f, map_sum, map_smul, map_sub, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      eval_atom, smul_eq_mul]
    simp_rw [mul_assoc, he _ _ hx]
    rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥p)]
    · simp
    · intro y _ hy
      have hn : x ≠ y.val := fun e => hy (Subtype.ext e.symm)
      simp [hn]
    · simp

/-- A single linear choice of interpolant for every datum. The range is a
fixed finite-dimensional space, and every atom of its values is a polytope
contained in the prescribed subspace. -/
theorem finiteFacetSection {E : Submodule ℝ (Space n)} (p : Finset (Dir n))
    (hE : ∀ u ∈ p, (u : Space n) ∈ E) :
    ∃ T : (↥p → ℝ) →ₗ[ℝ] Virtual n, ∀ c : ↥p → ℝ,
      (∀ K ∈ (T c).support, isPoly K ∧ K.carrier ⊆ E) ∧
      ∀ u : ↥p, eval (T c) u.val = c u := by
  classical
  choose h hs hv using fun u : ↥p => finiteFacetInterpolation p hE
    (fun x : Dir n => if x = u.val then 1 else 0)
  let T : (↥p → ℝ) →ₗ[ℝ] Virtual n := ∑ i : ↥p, (LinearMap.proj i).smulRight (h i)
  have formula (c : ↥p → ℝ) : T c = ∑ i, c i • h i := by simp [T, LinearMap.sum_apply]
  refine ⟨T, ?_⟩
  intro c
  constructor
  · intro K hK
    by_contra hn
    have hz (i : ↥p) : h i K = 0 := by
      by_contra hne
      exact hn (hs i K (Finsupp.mem_support_iff.mpr hne))
    exact Finsupp.mem_support_iff.mp hK (by simp [formula, hz])
  · intro u
    rw [formula]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hv _ u.val u.property]
    rw [Finset.sum_eq_single u]
    · simp
    · intro j _ hj
      have hne : u.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [hne]
    · simp

end AFPart2.Geometry
