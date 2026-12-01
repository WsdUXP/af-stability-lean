import AFStability.Duality
import AFStability.ApproximationLimit
import AFPart2.FacetVariation
import AFPart2.Spanning
import AFPart2.AreaCentering

/-! A fixed finite-dimensional space for the polytopal maximal blocks.
Intrinsic duality detects each local summand of a vanishing expression. -/
noncomputable section
open Set MeasureTheory
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

/-- The ordinary projection formula with a fixed maximal critical block. -/
def UnchangedProjection (C : Refs k) : Prop :=
  ∀ (T : Refs k) (a : MaxBlock C), (∀ i ∈ a.val, T i = C i) →
    ∃ c : ℝ, ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
      mv T K (ball _) = c * intrinsic C a K

/-- Zero ambient L¹ norm of a local virtual body implies vanishing at every
intrinsic facet. Positivity of the block-ball mixed volume ensures the
projection coefficient is nonzero. -/
theorem zero_on_intrinsic_facets {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (F : IntrinsicFacetData C a) (proj : UnchangedProjection C)
    (μ : Area (k+2)) (hμ : IsArea C (ball _) μ) (z : Virtual (k+2))
    (hz : z ∈ blockVirtual (blockSpace C a.val))
    (hzero : (∫ u, |eval z u| ∂(μ : Measure (Dir (k+2)))) = 0) :
    ∀ i : F.faces, eval z i.val = 0 := by
  let E := blockSpace C a.val
  let d := (Module.finrank ℝ E : ℝ)
  let n := (k+2 : ℝ)
  obtain ⟨c,hc'⟩ := proj C a (fun _ _ => rfl)
  have hp := (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion k)
    (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  have hcb : mv C (subspaceBall E) (ball _) =
      c * intrinsic C a (subspaceBall E) := hc' (subspaceBall E) (fun _ hi => hi.2)
  have hcn : c ≠ 0 := by
    intro h
    simp only [criticalBall,form_atom] at hp
    change 0 < mv C (subspaceBall E) (ball _) at hp
    rw [hcb,h,zero_mul] at hp
    exact hp.false
  have hd : d ≠ 0 := by dsimp [d,E]; rw [a.property.1.2]; positivity
  have hn : n ≠ 0 := by dsimp [n]; positivity
  obtain ⟨q,hq,heq⟩ := local_abs_virtual E z hz
  have h := finiteFacetProjection F.faces F.weights μ (n*c/d) (E:=E) (fun K hK => by
    rw [hμ K,hc' K hK,F.formula K hK]
    change _ = _ / d * (d * _)
    push_cast
    dsimp [n]
    field_simp) hq
  simp only [heq,hzero] at h
  have hsum := (mul_eq_zero.mp h.symm).resolve_left (div_ne_zero (mul_ne_zero hn hcn) hd)
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (F.pos i).le (abs_nonneg (eval z i.val)))).mp hsum
  intro i
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hterms i (Finset.mem_univ _))).resolve_left (F.pos i).ne')

private theorem intrinsicReplacement_other {d : ℕ} {C : Refs k} (hc : Critical C)
    (a b : MaxBlock C) (hba : b ≠ a) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (A : Body d) : ∀ i ∈ b.val, intrinsicReplacement C a e A i = C i := by
  intro i hi
  have hout : i ∉ a.val := fun ha => hba (maxBlock_eq_of_common_index hc b a hi ha)
  simp [intrinsicReplacement,hout]

/-- The canonical sum of representatives of degenerate terms on blocks other
than a has vanishing pairing with the ambient ball after changing a. -/
private theorem other_terms_pair {d : ℕ} {C : Refs k} (hc : Critical C)
    (proj : UnchangedProjection C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (s : Space (k+2))
    (v : MaxBlock C → Virtual (k+2)) (hv : ∀ b, Degenerate C b (eval (v b)))
    (A : Body d) :
    form (intrinsicReplacement C a e A)
      ((atom (pointBody s) + ∑ b, v b) - v a) (atom (ball _)) = 0 := by
  classical
  let T := intrinsicReplacement C a e A
  let μ := PartI.area T (ball _)
  have hμ := PartI.area_spec T (ball _)
  have n0 : ((k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlin : form T (atom (pointBody s)) (atom (ball _)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left n0
    rw [← virtual_area_representation T (ball _) μ hμ,eval_atom,supportFn_pointBody]
    exact area_centered_point T _ μ hμ s
  have ho (b : MaxBlock C) (hba : b ≠ a) : form T (v b) (atom (ball _)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left n0
    rw [← virtual_area_representation T (ball _) μ hμ]
    exact unchanged_block_integral (hv b) μ hμ (proj T b (intrinsicReplacement_other hc a b hba e A))
  change form T _ _ = _
  simp only [map_sub,map_add,map_sum,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,hlin,zero_add]
  rw [Finset.sum_eq_single a (fun b _ hba => ho b hba) (by simp),sub_self]

/-- The finite-dimensional space required for the uniform limiting estimate.
No compatibility or equivalence of seminorms across different ambient
reference tuples is required as an input. -/
theorem fixedBlockSpace_of_intrinsic_facets {C : Refs k} (hc : Critical C)
    (F : ∀ a : MaxBlock C, IntrinsicFacetData C a) (proj : UnchangedProjection C)
    (e : ∀ a : MaxBlock C, Space (blockDim C a) ≃ₗᵢ[ℝ] blockSpace C a.val)
    (H : ∀ a, DualityFamily C a (ball _) (e a))
    (minkowski : ∀ a, SurfaceAreaExistence (blockDim C a)) :
    Nonempty (FixedBlockSpace C (PartI.area C (ball _))) := by
  classical
  let μ := PartI.area C (ball _)
  have hμ := PartI.area_spec C (ball _)
  let G (a : MaxBlock C) := (F a).toFixed (fun T => proj T a)
  choose A _ htest using fun a => normalizedBlock_of_facets a (G a)
  apply fixedBlockSpace_of_normalizedBlocks μ A (supportSpan_of_critical hc (PartI.dimension_criterion k) hμ)
  intro s q hzero a
  apply htest a ((q a).val : Sph k)
  intro w _ hw
  choose v hv he using fun b => degenerate_lift ((A b).degenerate (q b))
  have hd (b : MaxBlock C) : Degenerate C b (eval (v b)) := he b ▸ (A b).degenerate (q b)
  let z := atom (pointBody s) + ∑ b, v b
  have hz (u : Dir (k+2)) : eval z u = linearFn s u + ∑ b, (q b).val u := by
    simp [z,he]
  obtain ⟨p,hp,hL⟩ := intrinsic_duality a (ball _) (H a) (minkowski a) z (v a) (hv a)
    (fun Y _ => other_terms_pair hc proj a (e a) s v hd Y)
  have heμ : (H a).S = μ := isArea_unique (H a).original hμ
  rw [heμ] at hL
  have hz0 : (∫ u, |eval z u| ∂(μ : Measure (Dir (k+2)))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_supp μ] with u hu
    simp [hz u,hzero u hu]
  rw [hz0] at hL
  let q' := v a - atom (pointBody p)
  have hq' : q' ∈ blockVirtual (blockSpace C a.val) :=
    Submodule.sub_mem _ (hv a) (local_linear_virtual _ ⟨p,hp⟩)
  have hq0 : (∫ u, |eval q' u| ∂(μ : Measure (Dir (k+2)))) = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => abs_nonneg _))
    simpa [q'] using hL
  have hi := zero_on_intrinsic_facets hc a (F a) proj μ hμ q' hq' hq0
  have hfaces (i : (F a).faces) : (q a).val i.val = linearFn p i.val := by
    have := hi i
    simpa [q',he,sub_eq_zero] using this
  change (∑ i : (F a).faces, w i * (q a).val i.val) = 0
  simp_rw [hfaces]
  let L := (innerSL ℝ p).comp (blockSpace C a.val).subtypeL
  have hh := congrArg L hw
  simpa [L,linearFn,innerSL_apply_apply,real_inner_smul_right] using hh

/-- The uniform estimate passes to an arbitrary limit with the same fixed
polytopal blocks once their ordinary finite intrinsic area data are supplied. -/
theorem holdsWith_of_uniform_approximants_and_facets {C : Refs k} (hc : Critical C)
    (F : ∀ a : MaxBlock C, IntrinsicFacetData C a) (proj : UnchangedProjection C)
    (e : ∀ a : MaxBlock C, Space (blockDim C a) ≃ₗᵢ[ℝ] blockSpace C a.val)
    (H : ∀ a, DualityFamily C a (ball _) (e a))
    (minkowski : ∀ a, SurfaceAreaExistence (blockDim C a))
    (D : ℕ → Refs k) (hD : ∀ j, Critical (D j)) (hs : ∀ j, sameBlocks C (D j))
    (hlim : refsTendsto D C) {K : ℝ} (hstab : ∀ j, HoldsWith (D j) K) :
    HoldsWith C K :=
  holdsWith_of_uniform_approximants hc
    (fixedBlockSpace_of_intrinsic_facets hc F proj e H minkowski).some D hD hs hlim hstab

end AFStability
