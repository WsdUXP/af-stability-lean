import AFPart2.Compact
import AFPart2.Manuscript
import AFPart2.SectionFour
import AFPart2.Replacement
import AFPart2.LimitLinearity

/-! Section 5 connects the weak-convergence argument to the manuscript's
actual mixed-area measures. The three inputs attached to the finite space
below record the finite-facet interpolation and the positive-weight test
that identifies its kernel. -/
noncomputable section
open Filter MeasureTheory Set Topology
namespace AFPart2.Geometry
variable {k : ℕ}

/-- The normalized finite-dimensional space in §5.2. Each member is a genuine
translation plus degenerate block functions. Interpolation only has to agree
with a given unnormalized representation on the relevant support. -/
structure FixedBlockSpace (C : Refs k) (μ : Area (k+2)) where
  space : Submodule ℝ C(Dir (k+2), ℝ)
  finite : FiniteDimensional ℝ space
  expression : ∀ w : space, exactExpression C (w.val : Dir (k+2) → ℝ)
  interpolate : ∀ (D : Refs k) (ν : Area (k+2)), sameBlocks C D →
    IsArea D (ball _) ν → ∀ r, exactExpression C r →
    ∃ w : space, EqOn r (w.val : Dir (k+2) → ℝ) (supp ν)
  faithful : ∀ w : space, (∀ u ∈ supp μ, w.val u = 0) → w = 0

/-- The proposition with its geometric quantifiers. Its two inputs are the
weak continuity of mixed area measures and the construction and faithfulness
of the fixed interpolation space for polytopal critical blocks. -/
theorem compactRepresentations_of_fixedBlockSpace {C : Refs k} {μ : Area (k+2)}
    (weak : ∀ (Cs : ℕ → Refs k) (ν : ℕ → Area (k+2)), refsTendsto Cs C →
      (∀ j, IsArea (Cs j) (ball _) (ν j)) → Tendsto ν atTop (𝓝 μ))
    (space : allBlocksPoly C → Nonempty (FixedBlockSpace C μ)) :
    CompactRepresentations C μ := by
  intro hp f Cs ν r hC hB hA he herr
  obtain ⟨S⟩ := space hp
  letI := S.finite
  choose w hw using fun j => S.interpolate (Cs j) (ν j) (hB j) (hA j) (r j) (he j)
  let F : C(Dir (k+2), ℝ) := ⟨eval f, continuous_eval f⟩
  have heq (j : ℕ) : l1 (ν j) (eval f - r j) = absIntegral (ν j) (F - (w j).val) := by
    apply integral_congr_ae
    filter_upwards [(ν j : Measure (Dir (k+2))).support_mem_ae] with u hu
    change |eval f u - r j u| = |eval f u - (w j).val u|
    rw [hw j hu]
  obtain ⟨v, hv⟩ := compact_representations S.space μ ν (weak Cs ν hC hA) F w
    S.faithful (herr.congr (fun j => heq j))
  obtain ⟨s, χ, hχ, hform⟩ := S.expression v
  exact ⟨s, χ, hχ, fun u hu => (hv u hu).trans (hform u)⟩

/-- The finite-facet calculation in the faithfulness proof. The columns of
`balance` are the facet normals. All positive centered weight perturbations
annihilate the values `c`; on a spanning subset the gauge has set those
values to zero. Then every facet value is zero. -/
theorem normalizedFacetValues_zero {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (balance : (ι → ℝ) →ₗ[ℝ] E)
    (c b : ι → ℝ) (I : Set ι) (hpositive : ∀ i, 0 < b i) (hbalanced : balance b = 0)
    (tests : ∀ z : ι → ℝ, (∀ i, 0 < z i) → balance z = 0 → ∑ i, c i * z i = 0)
    (hgauge : ∀ i ∈ I, c i = 0)
    (hspan : Submodule.span ℝ ((fun i => balance (Pi.single i 1)) '' I) = ⊤) : c = 0 := by
  classical
  let datum : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • LinearMap.proj i
  have hd (z : ι → ℝ) : datum z = ∑ i, c i * z i := by simp [datum]
  obtain ⟨L, hL⟩ := Replacement.facetLinearity balance datum b hpositive hbalanced
    (fun z hp hb => (hd z).trans (tests z hp hb))
  have columns (i : ι) : L (balance (Pi.single i 1)) = c i := by
    have he := LinearMap.congr_fun hL (Pi.single i 1)
    rw [LinearMap.comp_apply, hd] at he
    simpa [Pi.single_apply] using he
  have hk : Submodule.span ℝ ((fun i => balance (Pi.single i 1)) '' I) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro e ⟨i, hi, rfl⟩
    exact (columns i).trans (hgauge i hi)
  rw [hspan] at hk
  funext i
  exact (columns i).symm.trans (hk (show balance (Pi.single i 1) ∈ ⊤ from trivial))

/-- When there are no critical blocks, the finite space is explicitly the
image of all linear functions under restriction to the sphere. -/
theorem fixedBlockSpace_of_no_blocks {C : Refs k} (μ : Area (k+2)) [IsEmpty (MaxBlock C)]
    (hspan : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤) : Nonempty (FixedBlockSpace C μ) := by
  classical
  let L := Replacement.sphereLinear (k+2)
  refine ⟨{ space := L.range, finite := inferInstance, expression := ?_,
            interpolate := ?_, faithful := ?_ }⟩
  · intro w
    obtain ⟨s, hs⟩ := w.property
    refine ⟨s, fun a => isEmptyElim a, fun a => isEmptyElim a, ?_⟩
    intro u
    simpa [L, Replacement.sphereLinear] using
      (congrArg (fun g : C(Dir (k+2), ℝ) => g u) hs).symm
  · rintro D ν _ _ r ⟨s, χ, _, he⟩
    refine ⟨L.rangeRestrict s, ?_⟩
    intro u _
    simpa [L, Replacement.sphereLinear, LinearMap.rangeRestrict] using he u
  · intro w hw
    obtain ⟨s, hs⟩ := w.property
    have hk : Submodule.span ℝ (Subtype.val '' supp μ) ≤ (innerSL ℝ s).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro e ⟨u, hu, rfl⟩
      change (L s) u = 0
      rw [hs]
      exact hw u hu
    rw [hspan] at hk
    have hss := hk (show s ∈ (⊤ : Submodule ℝ (Space (k+2))) from trivial)
    change inner ℝ s s = 0 at hss
    apply Subtype.ext
    rw [← hs, inner_self_eq_zero.mp hss, map_zero]
    rfl

/-- Data intrinsic to one finite critical-block support. The normalized
functions vanish at the gauge indices. Their values on the remaining facet
normals determine them. The map `balance` sums weighted normals in the
critical subspace. -/
structure NormalizedBlock (C : Refs k) (a : MaxBlock C) where
  space : Submodule ℝ C(Dir (k+2), ℝ)
  finite : FiniteDimensional ℝ space
  degenerate : ∀ w : space, Degenerate C a (w.val : Dir (k+2) → ℝ)
  reduce : ∀ (D : Refs k) (ν : Area (k+2)), sameBlocks C D →
    IsArea D (ball _) ν → ∀ g, Degenerate C a g →
    ∃ (t : Space (k+2)) (w : space), ∀ u ∈ supp ν, g u = linearFn t u + w.val u
  faces : Finset (Dir (k+2))
  gauge : Set ↥faces
  gauge_zero : ∀ (w : space) i, i ∈ gauge → w.val i.val = 0
  determined : ∀ w : space, (∀ i : ↥faces, w.val i.val = 0) → w = 0
  balance : (↥faces → ℝ) →ₗ[ℝ] (blockSpace C a.val)
  b : ↥faces → ℝ
  positive : ∀ i, 0 < b i
  balanced : balance b = 0
  spanning : Submodule.span ℝ ((fun i => balance (Pi.single i 1)) '' gauge) = ⊤

/-- Builds the global finite-dimensional representation space from the
individual normalized blocks. The weight tests come from changing one block
using Minkowski existence and the mixed-volume projection formula. -/
theorem fixedBlockSpace_of_normalizedBlocks {C : Refs k} (μ : Area (k+2))
    (D : ∀ a : MaxBlock C, NormalizedBlock C a)
    (spanning : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤)
    (test : ∀ (s : Space (k+2)) (q : ∀ a, (D a).space),
      (∀ u ∈ supp μ, linearFn s u + ∑ a, (q a).val u = 0) →
      ∀ (a : MaxBlock C) (z : ↥(D a).faces → ℝ), (∀ i, 0 < z i) →
        (D a).balance z = 0 → ∑ i, (q a).val i.val * z i = 0) :
    Nonempty (FixedBlockSpace C μ) := by
  classical
  letI (a : MaxBlock C) : FiniteDimensional ℝ (D a).space := (D a).finite
  let E := Space (k+2)
  let Q := ∀ a, (D a).space
  let V := C(Dir (k+2), ℝ)
  let L := Replacement.sphereLinear (k+2)
  let T : E × Q →ₗ[ℝ] V := (L.comp (LinearMap.fst ℝ E Q)) +
    ∑ a, ((D a).space.subtype.comp (LinearMap.proj a)).comp (LinearMap.snd ℝ E Q)
  have formula (p : E × Q) (u : Dir (k+2)) :
      (T p) u = linearFn p.1 u + ∑ a, (p.2 a).val u := by
    simp [T, L, Replacement.sphereLinear, LinearMap.sum_apply]
    change linearFn p.1 u + (∑ a, (p.2 a).val : C(Dir (k+2), ℝ)) u = _
    rw [ContinuousMap.sum_apply]
  refine ⟨{ space := T.range, finite := inferInstance, expression := ?_,
            interpolate := ?_, faithful := ?_ }⟩
  · intro w
    obtain ⟨p, hp⟩ := w.property
    refine ⟨p.1, fun a => ((p.2 a).val : Dir (k+2) → ℝ), fun a => (D a).degenerate _, ?_⟩
    intro u
    rw [← hp]
    exact formula _ _
  · rintro C' ν hsame harea r ⟨s, χ, hχ, he⟩
    choose t q hq using fun a => (D a).reduce C' ν hsame harea (χ a) (hχ a)
    refine ⟨T.rangeRestrict (s + ∑ a, t a, q), ?_⟩
    intro u hu
    change r u = (T _) u
    rw [he, formula]
    simp [linearFn, inner_add_left, sum_inner, hq _ u hu, Finset.sum_add_distrib, add_assoc]
  · intro w hw
    obtain ⟨⟨s,q⟩, hp⟩ := w.property
    have hzero (u : Dir (k+2)) (hu : u ∈ supp μ) : linearFn s u + ∑ a, (q a).val u = 0 := by
      rw [← formula (s,q), hp]
      exact hw u hu
    have hqzero (a : MaxBlock C) : q a = 0 := by
      let A := D a
      let c (i : ↥A.faces) : ℝ := (q a).val i.val
      have hc := normalizedFacetValues_zero A.balance c A.b A.gauge A.positive A.balanced
        (test s q hzero a) (A.gauge_zero (q a)) A.spanning
      exact A.determined _ (fun i => congrFun hc i)
    have hlin (u : Dir (k+2)) (hu : u ∈ supp μ) : linearFn s u = 0 := by
      simpa [hqzero] using hzero u hu
    have hk : Submodule.span ℝ (Subtype.val '' supp μ) ≤ (innerSL ℝ s).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro e ⟨u, hu, rfl⟩
      exact hlin u hu
    rw [spanning] at hk
    have hss := hk (show s ∈ (⊤ : Submodule ℝ (Space (k+2))) from trivial)
    change inner ℝ s s = 0 at hss
    have hs := inner_self_eq_zero.mp hss
    have hq : q = 0 := funext hqzero
    apply Subtype.ext
    rw [← hp, hs, hq]
    exact T.map_zero

end AFPart2.Geometry
