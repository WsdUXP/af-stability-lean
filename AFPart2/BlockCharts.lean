import AFPart2.FixedBlocks
import AFPart2.BlockVirtual

/-! Construction of the finite-dimensional interpolation and its gauge from
the usual finite intrinsic mixed area measure of a polytopal critical block. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace AFPart2.Geometry
variable {k : ℕ}

/-- The classical finite intrinsic measure and support transfer facts.
The positive masses and the tested identity specify the actual intrinsic
mixed area measure. The trace statement is Lemma critical-measures of Part I. -/
structure FixedBlockFacets (C : Refs k) (a : MaxBlock C) where
  faces : Finset (Dir (k+2))
  inside : ∀ i : faces, (i.val : Space (k+2)) ∈ blockSpace C a.val
  weights : ↥faces → ℝ
  pos : ∀ i, 0 < weights i
  centered : ∑ i : faces, weights i • (⟨(i.val : Space (k+2)), inside i⟩ : blockSpace C a.val) = 0
  span : Submodule.span ℝ (range (fun i : faces =>
    (⟨(i.val : Space (k+2)), inside i⟩ : blockSpace C a.val))) = ⊤
  intrinsic : ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
    ∑ i : faces, weights i * supportFn K i.val =
      (Module.finrank ℝ (blockSpace C a.val) : ℝ) * AFPart2.Geometry.intrinsic C a K
  trace : ∀ (D : Refs k) (ν : Area (k+2)), sameBlocks C D → IsArea D (ball _) ν →
    ∀ z ∈ blockVirtual (blockSpace C a.val), (∀ i : faces, eval z i.val = 0) →
    ∀ u ∈ supp ν, eval z u = 0

private theorem degenerate_iff_facet_sum {C : Refs k} (a : MaxBlock C) (F : FixedBlockFacets C a)
    {z : Virtual (k+2)} (hz : z ∈ blockVirtual (blockSpace C a.val)) :
    Degenerate C a (eval z) ↔ ∑ i : F.faces, F.weights i * eval z i.val = 0 := by
  have hid {K L : Body (k+2)} (hK : K.carrier ⊆ blockSpace C a.val)
      (hL : L.carrier ⊆ blockSpace C a.val) (he : eval z = supportFn K - supportFn L) :
      ∑ i : F.faces, F.weights i * eval z i.val =
        (Module.finrank ℝ (blockSpace C a.val) : ℝ) * (intrinsic C a K - intrinsic C a L) := by
    simp only [he, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, F.intrinsic K hK, F.intrinsic L hL]
  constructor
  · rintro ⟨K,L,hK,hL,hm,he⟩
    rw [hid hK hL he,hm,sub_self,mul_zero]
  · intro he
    obtain ⟨K,L,hK,hL,hz⟩ := eval_is_block_difference _ hz
    have hn : (Module.finrank ℝ (blockSpace C a.val) : ℝ) ≠ 0 := by
      rw [a.property.1.2]
      positivity
    exact ⟨K,L,hK,hL,sub_eq_zero.mp ((mul_eq_zero.mp
      ((hid hK hL hz).symm.trans he)).resolve_left hn),hz⟩

private def evalToContinuous (n : ℕ) : Virtual n →ₗ[ℝ] C(Dir n, ℝ) where
  toFun z := ⟨eval z, continuous_eval z⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Constructs the manuscript's gauge using a basis selected from the normals,
and the linear section of facet values furnished by the explicit virtual
polytopes. No interpolation, faithfulness, or finite function space is an input. -/
theorem normalizedBlock_of_facets {C : Refs k} (a : MaxBlock C) (F : FixedBlockFacets C a) :
    ∃ A : NormalizedBlock C a, A.faces = F.faces ∧
      ∀ g : Sph k,
        (∀ z : F.faces → ℝ, (∀ i, 0 < z i) →
          ∑ i, z i • (⟨(i.val : Space (k+2)), F.inside i⟩ : blockSpace C a.val) = 0 →
          ∑ i, z i * g i.val = 0) →
        ∀ z : A.faces → ℝ, (∀ i, 0 < z i) → A.balance z = 0 →
          ∑ i, g i.val * z i = 0 := by
  classical
  let E := blockSpace C a.val
  let U : F.faces → E := fun i => ⟨(i.val : Space (k+2)), F.inside i⟩
  obtain ⟨I, _, _, hspan', hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty (R := ℝ) (v := U)) (empty_subset univ)
  have hspan : Submodule.span ℝ (U '' I) = ⊤ := by
    apply top_unique
    rw [← F.span]
    apply Submodule.span_le.mpr
    simpa [U] using hspan'
  have hbspan : ⊤ ≤ Submodule.span ℝ (range (fun i : I => U i.val)) := by
    rw [show range (fun i : I => U i.val) = U '' I from
      Set.ext (fun x => ⟨fun ⟨i, h⟩ => ⟨i.val,i.property,h⟩,
        fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩),hspan]
  let basis : Module.Basis I ℝ E := Module.Basis.mk hli hbspan
  let moment : (↥F.faces → ℝ) →ₗ[ℝ] ℝ := facetCombination F.weights
  let N : Submodule ℝ (↥F.faces → ℝ) := moment.ker ⊓ ⨅ i : ↥I, (LinearMap.proj i.val).ker
  have normalized (c : ↥F.faces → ℝ) :
      c ∈ N ↔ moment c = 0 ∧ ∀ i ∈ I, c i = 0 := by
    simp [N, Submodule.mem_iInf]
  obtain ⟨T,hT⟩ := finiteFacetBlockSection E F.faces (fun u hu => F.inside ⟨u,hu⟩)
  let P := ((evalToContinuous (k+2)).comp ((blockVirtual E).subtype.comp T)).comp N.subtype
  have hP (c : N) (i : F.faces) : P c i.val = c.val i := hT c.val i
  have hcoord (i : F.faces) : facetCombination U (Pi.single i 1) = U i := by
    simp [Pi.single_apply, ite_smul, Finset.sum_ite_eq']
  let A : NormalizedBlock C a := {
    space := P.range
    finite := inferInstance
    faces := F.faces
    gauge := I
    b := F.weights
    balance := facetCombination U
    positive := F.pos
    balanced := by simpa [U] using F.centered
    spanning := by simpa [hcoord] using hspan
    gauge_zero := by
      rintro w i hi
      obtain ⟨c,hc⟩ := w.property
      rw [← hc,hP]
      exact ((normalized _).mp c.property).2 _ hi
    determined := by
      intro w hw
      obtain ⟨c,hc⟩ := w.property
      have hc0 : c = 0 := by
        apply Subtype.ext; funext i
        rw [← hP c i,hc]
        exact hw i
      apply Subtype.ext
      rw [← hc,hc0,map_zero]; rfl
    degenerate := by
      intro w
      obtain ⟨c,hc⟩ := w.property
      rw [← hc]
      apply (degenerate_iff_facet_sum a F (T c.val).property).mpr
      simp_rw [hT]
      have hm := ((normalized _).mp c.property).1
      simpa [moment, smul_eq_mul, mul_comm] using hm
    reduce := by
      intro D ν hs ha g hg
      obtain ⟨z,hz,hgz⟩ := degenerate_lift hg
      let ell := basis.constr ℝ (fun i : I => g i.val.val)
      let t : E := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap ell)
      have hRiesz (y : E) : inner ℝ t y = ell y := InnerProductSpace.toDual_symm_apply
      have ht (i : F.faces) : linearFn (t : Space (k+2)) i.val = ell (U i) := hRiesz (U i)
      let d (i : F.faces) := g i.val - linearFn (t : Space (k+2)) i.val
      have hdm : moment d = 0 := by
        have hgm := (degenerate_iff_facet_sum a F hz).mp (hgz ▸ hg)
        have hcenter := congrArg ell F.centered
        simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hcenter
        simp only [moment, facetCombination_apply, smul_eq_mul,d,ht]
        simp_rw [sub_mul,Finset.sum_sub_distrib,mul_comm _ (F.weights _)]
        rw [← hgz,hgm,show (∑ i, F.weights i * ell (U i)) = 0 from hcenter, sub_zero]
      have hd : d ∈ N := (normalized d).mpr ⟨hdm, by
        intro i hi
        let j : I := ⟨i,hi⟩
        have hb : basis j = U i := Module.Basis.mk_apply _ _ _
        dsimp [d]; rw [ht,← hb,basis.constr_basis]
        simp [j]⟩
      let q : N := ⟨d,hd⟩
      refine ⟨(t : Space (k+2)), P.rangeRestrict q, ?_⟩
      let v := atom (pointBody (t : Space (k+2)))
      have hv : v ∈ blockVirtual E := by
        apply atom_mem_blockVirtual
        intro x hx; exact (Set.mem_singleton_iff.mp hx) ▸ t.property
      have he := F.trace D ν hs ha (z - v - (T d).val)
        ((blockVirtual E).sub_mem ((blockVirtual E).sub_mem hz hv) (T d).property)
        (fun i => by simp [v,hT,d,hgz])
      intro u hu
      have hh := he u hu
      change g u = linearFn (t : Space (k+2)) u + eval (T d).val u
      simp [v,hgz] at hh
      linarith }
  refine ⟨A,rfl,?_⟩
  intro g h z hz hb
  simpa only [mul_comm] using h z hz (by simpa [A,U] using hb)

/-- Minkowski existence for positive balanced facet weights, together with
the block projection formula. Only the selected block changes. All other
critical blocks keep their original bodies. -/
def FixedFacetVariation {C : Refs k} (μ : Area (k+2)) {a : MaxBlock C}
    (F : FixedBlockFacets C a) : Prop :=
  ∀ z : F.faces → ℝ, (∀ i, 0 < z i) →
    ∑ i, z i • (⟨(i.val : Space (k+2)), F.inside i⟩ : blockSpace C a.val) = 0 →
    ∃ (D : Refs k) (ν : Area (k+2)) (t : ℝ), IsArea D (ball _) ν ∧
      supp ν ⊆ supp μ ∧ (∀ (b : MaxBlock C), b ≠ a → ∀ i ∈ b.val, D i = C i) ∧ 0 < t ∧
      ∀ v ∈ blockVirtual (blockSpace C a.val),
        (∫ u, eval v u ∂(ν : Measure (Dir (k+2)))) = t * ∑ i, z i * eval v i.val

/-- Proposition compact-representations under the five geometric inputs
displayed here. The finite-dimensional space, interpolating polytopes,
gauge, kernel calculation, uniform norm estimates and limiting
representation have all been constructed in Lean. -/
theorem compactRepresentations_of_facet_geometry {C : Refs k} {μ : Area (k+2)}
    (weak : ∀ (Cs : ℕ → Refs k) (ν : ℕ → Area (k+2)), refsTendsto Cs C →
      (∀ j, IsArea (Cs j) (ball _) (ν j)) → Tendsto ν atTop (𝓝 μ))
    (spanning : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤)
    (facets : allBlocksPoly C → ∀ a : MaxBlock C, ∃ F : FixedBlockFacets C a,
      FixedFacetVariation μ F)
    (centering : ∀ (D : Refs k) (ν : Area (k+2)), IsArea D (ball _) ν →
      ∀ s, (∫ u, linearFn s u ∂(ν : Measure (Dir (k+2)))) = 0)
    (projection : ∀ (D : Refs k) (b : MaxBlock C), (∀ i ∈ b.val, D i = C i) →
      ∃ c : ℝ, ∀ K : Body (k+2), K.carrier ⊆ (blockSpace C b.val : Set _) →
        mv D K (ball _) = c * intrinsic C b K) :
    CompactRepresentations C μ := by
  classical
  apply compactRepresentations_of_fixedBlockSpace weak
  intro hp
  choose F hreal using facets hp
  choose A _ htest using fun a => normalizedBlock_of_facets a (F a)
  apply fixedBlockSpace_of_normalizedBlocks μ A spanning
  intro s q hsum a
  apply htest a ((q a).val : Sph k)
  intro w hw hb
  obtain ⟨D,ν,t,hν,hsupp,other,ht,hform⟩ := hreal a w hw hb
  let ρ := (ν : Measure (Dir (k+2)))
  have htot : ∫ u, (linearFn s u + ∑ b, (q b).val u) ∂ρ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_supp ν] with u hu
    exact hsum u (hsupp hu)
  have hi (b) : Integrable ((q b).val : Sph k) ρ :=
    (q b).val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (linearFn s) ρ := by
    simpa using integrable_eval (atom (pointBody s)) ν
  rw [integral_add hs (integrable_finset_sum _ (fun b _ => hi b)),
    integral_finset_sum _ (fun b _ => hi b),centering D ν hν s,zero_add] at htot
  rw [Finset.sum_eq_single a (fun b _ hba =>
    unchanged_block_integral ((A b).degenerate (q b)) ν hν
      (projection D b (other b hba))) (by simp)] at htot
  obtain ⟨v,hv,he⟩ := degenerate_lift ((A a).degenerate (q a))
  rw [← he] at htot ⊢
  rw [hform v hv] at htot
  exact (mul_eq_zero.mp htot).resolve_left ht.ne'

end AFPart2.Geometry
