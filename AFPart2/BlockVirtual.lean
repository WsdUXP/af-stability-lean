import AFPart2.PolyReplacement
import AFPart2.VirtualLattice
import AFPart2.FacetInterpolation

/-! Virtual-body interpolation and intrinsic degeneracy in a fixed subspace,
as used in §5.2 and in Proposition sim. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFPart2.Geometry
variable {k n : ℕ}

theorem mem_blockVirtual_of_support {E : Submodule ℝ (Space n)} (z : Virtual n)
    (inside : ∀ K ∈ z.support, K.carrier ⊆ E) : z ∈ blockVirtual E := by
  classical
  have eqn : z = ∑ K ∈ z.support, z K • atom K := by
    ext L
    by_cases hL : L ∈ z.support
    · simp [atom, Finsupp.single_apply, hL]
    · simp [atom, Finsupp.single_apply, hL, Finsupp.notMem_support_iff.mp hL]
  rw [eqn]
  exact Submodule.sum_mem _ fun K hK => Submodule.smul_mem _ _ (atom_mem_blockVirtual (inside K hK))

/-- Every element of the block-generated virtual space has a difference
representation with *both* bodies in the block. -/
theorem eval_is_block_difference (E : Submodule ℝ (Space n)) {z : Virtual n}
    (hz : z ∈ blockVirtual E) : ∃ K L : Body n, K.carrier ⊆ E ∧ L.carrier ⊆ E ∧
      eval z = supportFn K - supportFn L := by
  have h0 : (0 : Body n).carrier ⊆ E := by
    change ({0} : Set (Space n)) ⊆ E
    exact singleton_subset_iff.mpr E.zero_mem
  have hadd {K L : Body n} (hK : K.carrier ⊆ E) (hL : L.carrier ⊆ E) :
      (K+L).carrier ⊆ E := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact E.add_mem (hK hx) (hL hy)
  have hsmul (t : ℝ) {K : Body n} (hK : K.carrier ⊆ E) : (t • K).carrier ⊆ E := by
    rintro _ ⟨x,hx,rfl⟩
    exact E.smul_mem _ (hK hx)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨K,hK,rfl⟩ := hz
    exact ⟨K, 0, hK, h0, by simp⟩
  | zero => exact ⟨0,0,h0,h0,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨K,L,hK,hL,hf⟩ := hf
    obtain ⟨M,N,hM,hN,hg⟩ := hg
    exact ⟨K+M,L+N,hadd hK hM,hadd hL hN,
      by simp only [map_add,hf,hg,supportFn_add]; abel⟩
  | smul t f _ hf =>
    obtain ⟨K,L,hK,hL,hf⟩ := hf
    rcases le_total 0 t with ht | ht
    · exact ⟨t • K, t • L, hsmul _ hK, hsmul _ hL,
        by simp [supportFn_pos_smul ht, hf, smul_sub]⟩
    · refine ⟨(-t) • L, (-t) • K, hsmul _ hL, hsmul _ hK, ?_⟩
      rw [map_smul, hf, supportFn_pos_smul (neg_nonneg.mpr ht),
        supportFn_pos_smul (neg_nonneg.mpr ht), smul_sub, neg_smul, neg_smul]
      abel

/-- The intrinsic-zero step of Proposition sim follows from the scalar
projection formula and the defining identity of the mixed area measure. -/
theorem intrinsicZero_of_projection {C : Refs k} (μ : Area (k+2)) (hμ : IsArea C (ball _) μ)
    (a : MaxBlock C)
    (projection : ∃ t : ℝ, t ≠ 0 ∧ ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
      mv C K (ball _) = t * intrinsic C a K)
    {z : Virtual (k+2)} (hz : z ∈ blockVirtual (blockSpace C a.val))
    (hzero : form C z (atom (ball _)) = 0) : Degenerate C a (eval z) := by
  obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference _ hz
  obtain ⟨t, ht, hproj⟩ := projection
  have hv : eval (atom K - atom L) = eval z := by simp [he]
  have h := virtual_area_representation C (ball _) μ hμ (atom K - atom L)
  rw [show (fun u => eval (atom K - atom L) u) = fun u => eval z u by rw [hv],
    virtual_area_representation C (ball _) μ hμ z, hzero] at h
  simp only [map_sub, LinearMap.sub_apply, form_atom, hproj _ hK, hproj _ hL,
    ← mul_sub, mul_zero] at h
  have hn : (0 : ℝ) < (k+2 : ℕ) := by positivity
  have hint : intrinsic C a K - intrinsic C a L = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hn.ne')).resolve_left ht
  exact ⟨K,L,hK,hL,sub_eq_zero.mp hint,he⟩

/-- The finite-facet right inverse takes values in the block virtual space. -/
theorem finiteFacetBlockSection (E : Submodule ℝ (Space n)) (p : Finset (Dir n))
    (hp : ∀ u ∈ p, (u : Space n) ∈ E) :
    ∃ T : (↥p → ℝ) →ₗ[ℝ] blockVirtual E, ∀ c u, eval (T c).val u.val = c u := by
  obtain ⟨T, h⟩ := finiteFacetSection p hp
  let S := T.codRestrict (blockVirtual E) (fun c => mem_blockVirtual_of_support _
    (fun K hK => ((h c).1 K hK).2))
  exact ⟨S, fun c u => (h c).2 u⟩

end AFPart2.Geometry
