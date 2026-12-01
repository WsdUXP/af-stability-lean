import AFPart2.Stages
import AFPart2.PolyhedralNormals

/-! # A normalized linear lifting on the varying simple fans

The target of the lift is the free space of virtual bodies. Two formal
vectors with the same support function need not be equal. A rank-one
correction makes the reference lift literally `atom R` in the free space.
All its evaluations on the whole sphere remain unchanged. -/

noncomputable section
namespace AFPart2.Geometry.Stages
open Geometry Set
variable {k n : ℕ}

/-- Agreement on the facets forces agreement of PL functions throughout the
fan. This follows by evaluating a nonnegative ray expansion in each cone. -/
theorem pl_equal_on_all_directions {R : Body n} (G : FacetRayGeneration R)
    {f g : Dir n → ℝ} (hf : PL R f) (hg : PL R g) (h : EqOn f g (facetNormals R)) : f = g := by
  funext u
  obtain ⟨x,hx,hxu⟩ := exists_supportPoint R u
  obtain ⟨v,hv⟩ := hf x hx
  obtain ⟨w,hw⟩ := hg x hx
  obtain ⟨c,_,hactive,hu⟩ := G.generate x hx u hxu
  rw [hv hxu,hw hxu]
  simp only [linearFn,hu,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : c i = 0
  · simp [hc]
  apply congrArg (fun t : ℝ => c i*t)
  exact (hv (hactive i hc)).symm.trans ((h (G.facets ▸ i.property)).trans (hw (hactive i hc)))

private def generatorsOfPolytope (R : Body n) (hr : isPoly R) (G : FacetRayGeneration R) :
    NormalConeGenerators R := by
  classical
  let hs := normal_cover_of_poly hr
  let V := hs.choose
  have hv := hs.choose_spec
  exact ⟨V,hv.1,hv.2.1,hv.2.2,G.rays,fun x hx => G.generate x (hv.2.1 x hx)⟩

private def plVirtual (R : Body n) : Submodule ℝ (Virtual n) where
  carrier := {w | PL R (eval w)}
  zero_mem' := by intro x hx; exact ⟨0,fun u _ => by simp [linearFn]⟩
  add_mem' := fun hx hy => by simpa using pl_add hx hy
  smul_mem' := fun c _ h => by simpa using pl_smul c h

private theorem positive_support_of_inner_ball {R : Body n} {ρ : ℝ} (hρ : 0 < ρ)
    (h : Metric.closedBall (0 : Space n) ρ ⊆ R.carrier) (u : Dir n) : 0 < supportFn R u := by
  have hu : ‖(u : Space n)‖ = 1 := by simp
  have hh : ρ • (u : Space n) ∈ Metric.closedBall 0 ρ := by
    simp [Metric.mem_closedBall, norm_smul, abs_of_pos hρ]
  exact hρ.trans_le (by simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    using inner_le_supportFn R u (h hh))

private theorem normalized_facet_lift (R : Body (k+2)) (hs : simple R) (H : FacetHalfspaces R)
    {ρ : ℝ} (hρ : 0 < ρ) (core : Metric.closedBall (0 : Space (k+2)) ρ ⊆ R.carrier) :
    ∃ (N : ℕ) (e : Fin N ≃ facetNormals R) (L : (Fin N → ℝ) →ₗ[ℝ] V k),
      (∀ a i, eval (L a) (e i).val = a i) ∧
      L (fun i => supportFn R (e i).val) = atom R ∧
      ∀ a, PL R (eval (L a)) := by
  classical
  let ind := simple_incident_independent H hs
  let G := generation_of_independent_active_normals H ind
  let NCG := generatorsOfPolytope R hs.1 G
  let S : SimplicialRays R := ⟨ind,common_rays_span_normal_overlap G⟩
  have hfinite : (facetNormals R).Finite := H.facets ▸ H.rays.finite_toSet
  letI : Fintype (facetNormals R) := hfinite.fintype
  let e := (Fintype.equivFin (facetNormals R)).symm
  let I := Fin (Fintype.card (facetNormals R))
  have ht (i : I) : ∃ p : V k, p ∈ plVirtual R ∧ ∀ j : I, eval p (e j).val = if j = i then 1 else 0 := by
    obtain ⟨f,hf,hv⟩ := simplicial_interpolation R S (fun a => if a = e i then (1:ℝ) else 0)
    obtain ⟨p,hp⟩ := virtual_of_PL_on_generated_fan NCG f hf
    exact ⟨p,show PL R (eval p) from hp ▸ hf,fun j => by rw [hp,hv]; simp⟩
  choose b hb hval using ht
  let T : (I → ℝ) →ₗ[ℝ] V k := ∑ i, (LinearMap.proj i).smulRight (b i)
  have hT (a : I → ℝ) : T a = ∑ i, a i • b i := by simp [T,LinearMap.sum_apply]
  have plT a : T a ∈ plVirtual R := by
    rw [hT]
    exact (plVirtual R).sum_mem fun i _ => (plVirtual R).smul_mem _ (hb i)
  have nodal (a : I → ℝ) (i : I) : eval (T a) (e i).val = a i := by
    simp only [hT,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hval]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  let h (i : I) := supportFn R (e i).val
  have hn : Nonempty (facetNormals R) := by
    by_contra hemp
    have hfull : R.carrier = univ := eq_univ_of_forall fun z =>
      (H.intersects z).mpr (fun i => False.elim (hemp ⟨⟨i.val,H.facets ▸ i.property⟩⟩))
    exact (NormedSpace.unbounded_univ ℝ (Space (k+2))) (hfull ▸ R.isBounded)
  let i₀ : I := e.symm hn.some
  have h0 : h i₀ ≠ 0 := (positive_support_of_inner_ball hρ core _).ne'
  let δ := atom R - T h
  have plR : PL R (supportFn R) := supportFn_PL_of_refines (refines_refl R)
  have refEq : eval (T h) = supportFn R := by
    apply pl_equal_on_all_directions G (plT h) plR
    intro u hu
    let i := e.symm ⟨u,hu⟩
    simpa [i,h] using nodal h i
  have hδ : eval δ = 0 := by simp [δ,refEq]
  let coeff : (I → ℝ) →ₗ[ℝ] ℝ := (h i₀)⁻¹ • LinearMap.proj i₀
  let L := T + coeff.smulRight δ
  have hL (a : I → ℝ) : L a = T a + ((h i₀)⁻¹*a i₀) • δ := rfl
  refine ⟨_,e,L,?_,?_,?_⟩
  · intro a i
    simp [hL,hδ,nodal]
  · change L h = atom R
    rw [hL,inv_mul_cancel₀ h0,one_smul]
    dsimp [δ]; abel
  · intro a
    have hv : eval (L a) = eval (T a) := by simp [hL,hδ]
    rw [hv]; exact plT a

/-- A stage fan equipped with its actual facet enumeration and PL lift. -/
structure RealizedFan (R : ℕ → Body (k+2)) where
  F : Fan k
  reference : ∀ j, F.R j = R j
  normals : ∀ j, Set.range (F.u j) = facetNormals (R j)
  injective : ∀ j, Function.Injective (F.u j)
  pl : ∀ j v, PL (F.R j) (eval (F.L j v))
  generators : ∀ j, NormalConeGenerators (F.R j)

/-- Construct the varying normalized `Stages.Fan` from its actual polytopes. -/
def realizedFanOfHalfspaces (R : ℕ → Body (k+2)) (simpleR : ∀ j, simple (R j))
    (halfspaces : ∀ j, FacetHalfspaces (R j)) (ρ : ℝ) (hρ : 0 < ρ)
    (core : ∀ j, Metric.closedBall 0 ρ ⊆ (R j).carrier) : RealizedFan R := by
  classical
  choose N e L nodal anchor pl using fun j => normalized_facet_lift (R j) (simpleR j) (halfspaces j) hρ (core j)
  let F : Fan k := {
    N := N, u := fun j i => (e j i).val, R := R, L := L, interpolates := nodal,
    reference := anchor, positive := fun j i => positive_support_of_inner_ball hρ (core j) (e j i).val }
  refine ⟨F,fun _ => rfl,?_,?_,pl,fun j => generatorsOfPolytope _ (simpleR j).1
    (generation_of_independent_active_normals (halfspaces j) (simple_incident_independent (halfspaces j) (simpleR j)))⟩
  · intro j
    ext u
    constructor
    · rintro ⟨i,rfl⟩; exact (e j i).property
    · intro hu; exact ⟨(e j).symm ⟨u,hu⟩,congrArg Subtype.val ((e j).apply_symm_apply ⟨u,hu⟩)⟩
  · exact fun j => Subtype.val_injective.comp (e j).injective

end AFPart2.Geometry.Stages
