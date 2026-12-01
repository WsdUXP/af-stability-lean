import AFStability.FixedFacetSpace
import Mathlib.MeasureTheory.Measure.Dirac

/-! Extract the facet coordinates from the finite support of the intrinsic
mixed area measure. Centering and spanning are proved by testing projection. -/
noncomputable section
open Set MeasureTheory
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {k n : ℕ}

private theorem finite_support_integral (μ : Area n) (p : Finset (Dir n))
    (h : supp μ = (p : Set (Dir n))) (f : C(Dir n,ℝ)) :
    (∫ x, f x ∂(μ : Measure (Dir n))) = ∑ i : p, (μ : Measure (Dir n)).real {i.val} * f i.val := by
  classical
  have ha : ∀ᵐ x ∂(μ : Measure (Dir n)), id x ∈ p := by
    filter_upwards [ae_mem_supp μ] with x hx
    change x ∈ (p : Set (Dir n))
    rw [← h]; exact hx
  have he := (Measure.ae_mem_finset_iff_map_eq_sum_dirac (μ:=(μ : Measure _)) (f:=id)
    (s:=p) aemeasurable_id).mp ha
  simp only [Measure.map_id,preimage_id_eq,id_eq] at he
  let v (x : Dir n) := (μ : Measure (Dir n)).real {x} * f x
  change _ = ∑ i : p, v i.val
  rw [Finset.sum_coe_sort p v]
  calc
    _ = ∫ x, f x ∂(∑ y ∈ p, (μ : Measure (Dir n)) {y} • Measure.dirac y) :=
      congrArg (fun m => ∫ x, f x ∂m) he
    _ = ∑ x ∈ p, v x := by
      rw [integral_finset_sum_measure]
      · apply Finset.sum_congr rfl
        intro x _
        rw [integral_smul_measure,integral_dirac]
        rfl
      · intro x _
        apply Integrable.smul_measure _ (measure_ne_top _ _)
        exact integrable_dirac (by simp)

private theorem finite_support_atom_pos (μ : Area n) (p : Finset (Dir n))
    (h : supp μ = (p : Set (Dir n))) (i : p) : 0 < (μ : Measure (Dir n)).real {i.val} := by
  classical
  let U : Set (Dir n) := (↑(p.erase i.val) : Set (Dir n))ᶜ
  have hopen : IsOpen U := (Finset.finite_toSet _).isClosed.isOpen_compl
  have hin : i.val ∈ U := by simp [U]
  have hi : i.val ∈ (μ : Measure (Dir n)).support := by
    change i.val ∈ supp μ
    rw [h]; exact i.property
  have hpos := (Measure.mem_support_iff_forall _).mp hi U (hopen.mem_nhds hin)
  have he : (μ : Measure (Dir n)) U = (μ : Measure (Dir n)) {i.val} := by
    apply measure_congr
    filter_upwards [ae_mem_supp μ] with x hx
    rw [h] at hx
    apply propext
    change (x ∉ p.erase i.val) ↔ x = i.val
    simp [Finset.mem_erase,show x ∈ p from hx]
  rw [he] at hpos
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Finite support is the only discretization assumption. Atom positivity
comes from the support, the intrinsic moment identity gives the scalar
weights, and the original projection implies centering and spanning. -/
theorem exists_intrinsicFacetData_of_finite_support {C : Refs k} (hc : Critical C)
    (a : MaxBlock C) (ξ : Area (k+2))
    (hξ : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (hfinite : (supp ξ).Finite)
    (proj : UnchangedProjection C) : Nonempty (IntrinsicFacetData C a) := by
  classical
  let E := blockSpace C a.val
  let F := hfinite.toFinset
  have hF : supp ξ = (F : Set _) := hfinite.coe_toFinset.symm
  let w (i : F) := (ξ : Measure (Dir (k+2))).real {i.val}
  have inside (i : F) : (i.val : Space (k+2)) ∈ E := hξ.1 _ (hF ▸ i.property)
  let u (i : F) : E := ⟨i.val,inside i⟩
  let d : ℝ := Module.finrank ℝ E
  let n : ℝ := ((k+2 : ℕ) : ℝ)
  let μ := PartI.area C (ball _)
  have hμ := PartI.area_spec C (ball _)
  have hd : d ≠ 0 := by dsimp [d,E]; rw [a.property.1.2]; positivity
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have weights (K : Body (k+2)) (hK : K.carrier ⊆ E) :
      ∑ i : F, w i * supportFn K i.val = d * intrinsic C a K :=
    (finite_support_integral ξ F hF ⟨supportFn K,continuous_supportFn K⟩).symm.trans (hξ.2 K hK)
  obtain ⟨c,hc'⟩ := proj C a (fun _ _ => rfl)
  have hpos := (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion k)
    (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  have hp := hc' (subspaceBall E) (fun _ h => h.2)
  have hcn : c ≠ 0 := by
    intro h
    simp only [criticalBall,form_atom] at hpos
    rw [hp,h,zero_mul] at hpos
    exact hpos.false
  let r := n*c/d
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hn hcn) hd
  have pbody (K : Body (k+2)) (hK : K.carrier ⊆ E) :
      (∫ x, supportFn K x ∂(μ : Measure (Dir (k+2)))) = r * ∑ i, w i * supportFn K i.val := by
    rw [hμ K,hc' K hK,weights K hK]
    change n * (c * _) = n*c/d * (d*_)
    field_simp
  have momentZero (s : E) : ∑ i : F, w i * inner ℝ s (u i) = 0 := by
    have hs : (pointBody (s : Space (k+2))).carrier ⊆ E := by
      rintro x (rfl : _ = _); exact s.property
    have h := pbody (pointBody (s : Space (k+2))) hs
    rw [supportFn_pointBody,area_centered_point C _ μ hμ s] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr
  have center : ∑ i : F, w i • u i = 0 := by
    let s := ∑ i : F, w i • u i
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hm := momentZero s
    change inner ℝ s (∑ i : F, w i • u i) = 0
    simpa [inner_sum,real_inner_smul_right] using hm
  have span : Submodule.span ℝ (range u) = ⊤ := by
    rw [←Submodule.orthogonal_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro s hs
    have hi (i : F) : inner ℝ s (u i) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hs _ (Submodule.subset_span (mem_range_self i))
    have ht := blockTrace_of_facet_projection F w μ r pbody
      (local_linear_virtual E s) (fun i => by simpa using hi i)
    have hspan := supportSpan_of_critical hc (PartI.dimension_criterion k) hμ
    have hk : supportSpan μ ≤ ((innerSL ℝ) (s : Space (k+2))).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      change linearFn (s : Space (k+2)) x = 0
      simpa using ht x hx
    rw [hspan] at hk
    have hss := hk (show (s : Space (k+2)) ∈ (⊤ : Submodule ℝ (Space (k+2))) from trivial)
    apply (show s = 0 → s ∈ (⊥ : Submodule ℝ E) from fun he => he ▸ Submodule.zero_mem _)
    apply Subtype.ext
    exact inner_self_eq_zero.mp hss
  exact ⟨⟨F,inside,w,finite_support_atom_pos ξ F hF,center,span,weights⟩⟩

def intrinsicCoordinates (C : Refs k) (a : MaxBlock C) :
    Space (blockDim C a) ≃ₗᵢ[ℝ] blockSpace C a.val :=
  (stdOrthonormalBasis ℝ (blockSpace C a.val)).repr.symm

/-- Only finiteness of the support of the genuine intrinsic mixed area
measures is used here from polytopality. -/
theorem fixedBlockSpace_of_finite_support {C : Refs k} (hc : Critical C)
    (hfinite : ∀ a : MaxBlock C, ∃ ξ : Area (k+2),
      IsIntrinsicArea C a.val (blockSpace C a.val) ξ ∧ (supp ξ).Finite)
    (proj : UnchangedProjection C)
    (H : ∀ a, DualityFamily C a (ball _) (intrinsicCoordinates C a))
    (minkowski : ∀ a, SurfaceAreaExistence (blockDim C a)) :
    Nonempty (FixedBlockSpace C (PartI.area C (ball _))) := by
  choose ξ hξ hf using hfinite
  let F a := (exists_intrinsicFacetData_of_finite_support hc a (ξ a) (hξ a) (hf a) proj).some
  exact fixedBlockSpace_of_intrinsic_facets hc F proj (intrinsicCoordinates C) H minkowski

end AFStability
