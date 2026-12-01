import AFStability.FixedFacetData
import AFStability.BlockProjection
import AFStability.IsometryVolume

/-! Classical inputs from the equality paper for intrinsic mixed area measures.
The geometric formulas are stated for genuine input bodies. Virtual and
ambient mixed-area versions are derived below by linearity. -/
noncomputable section
open Set MeasureTheory
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {k d : ℕ}

namespace PartI

/-- Equation (2.2) on the sphere of the critical subspace, written in
orthonormal coordinates. The original slot translates are handled by
`intrinsic` through `referenceIn`. -/
def IsCoordinateArea (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) : Prop :=
  ∀ K : Body (k+2), K.carrier ⊆ blockSpace C a.val →
    moment ξ (restrictedTrace e (atom K)) = (d : ℝ) * intrinsic C a K

-- Equality §2.1, equation (2.2), in the Euclidean subspace of a critical set.
axiom intrinsic_area_exists (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) : ∃ ξ, IsCoordinateArea C a e ξ

-- Equality §2.1 and §5.1: polarizing the facet-area formula gives finite
-- support for the mixed area measure of the fixed polytopal slots.
axiom intrinsic_area_finite_of_polytopes {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) {ξ : Area d} (hξ : IsCoordinateArea C a e ξ)
    (hp : ∀ i ∈ a.val, isPoly (C i)) : (supp ξ).Finite

-- Equality §4, Minkowski's existence theorem. Dimensions zero and one are excluded.
axiom minkowski_intrinsic (d : ℕ) (hd : 2 ≤ d) : SurfaceAreaExistence d

/-- Two concrete forms of the intrinsic-measure input in the cited formulas:
the original slots or d−1 copies of one full-dimensional intrinsic body. -/
inductive HasBlockMeasure (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (T : Refs k) (ξ : Area d) : Prop
  | unchanged (same : ∀ i ∈ a.val, T i = C i) (area : IsCoordinateArea C a e ξ)
  | repeated (A : Body d) (full : direction A = ⊤)
      (same : ∀ i ∈ a.val, T i = embeddedBody e A) (area : IsSurfaceArea A ξ)

/-- The coefficient of the intrinsic integral in (2.6), including the
intrinsic dimension and binomial normalization. -/
def projectionCoefficient (T : Refs k) (I : Finset (Fin k))
    (E : Submodule ℝ (Space (k+2))) (X : Body (k+2)) : ℝ :=
  complementVolume T I E X / ((Module.finrank ℝ E : ℝ) * (Nat.choose (k+2) (Module.finrank ℝ E) : ℝ))

theorem projectionCoefficient_congr {T U : Refs k} {I : Finset (Fin k)}
    (E : Submodule ℝ (Space (k+2))) (X : Body (k+2)) (h : ∀ i ∉ I, T i = U i) :
    projectionCoefficient T I E X = projectionCoefficient U I E X := by
  rw [projectionCoefficient,projectionCoefficient,complementVolume_congr E h X]

-- Equality (2.6), for a genuine body in the critical subspace and an
-- arbitrary genuine ambient body. It is valid with arbitrary unchanged
-- or changed slots outside the block, reflected explicitly in the coefficient.
theorem volume_projection_2_6 {C : Refs k} (_hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (T : Refs k) {ξ : Area d}
    (hξ : HasBlockMeasure C a e T ξ) (X K : Body (k+2))
    (hK : K.carrier ⊆ blockSpace C a.val) :
    mv T K X = projectionCoefficient T a.val (blockSpace C a.val) X *
      moment ξ (restrictedTrace e (atom K)) := by
  let E := blockSpace C a.val
  have hedim : d = Module.finrank ℝ E := by
    simpa [Space] using e.toLinearEquiv.finrank_eq
  have hcard : d = a.val.card + 1 := hedim.trans a.property.1.2
  have inside : ∀ i ∈ a.val, direction (T i) ≤ E := by
    intro i hi
    cases hξ with
    | unchanged hs _ => rw [hs i hi]; exact le_iSup₂_of_le i hi le_rfl
    | repeated A _ hs _ =>
      rw [hs i hi]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact E.sub_mem (embeddedBody_inside e A hx) (embeddedBody_inside e A hy)
  have moments : moment ξ (restrictedTrace e (atom K)) = (d : ℝ) * intrinsicFor T a.val E K := by
    cases hξ with
    | unchanged hs hi =>
      rw [hi K hK,intrinsicFor_congr hs E K]
      rfl
    | repeated A _ hs hi =>
      obtain ⟨J,rfl⟩ := preimage_local_body e K hK
      rw [repeated_intrinsic_volume a e A J hs]
      have h := hi J
      have hl : d-1 = a.val.card := by omega
      simpa [restrictedTrace,virtualTrace,moment,supportFn_embeddedBody,hl] using h
  have hb : (d : ℝ) ≠ 0 := by rw [hcard]; positivity
  have hle : d ≤ k+2 := by
    have := a.val.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hb' : (Nat.choose (k+2) d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  rw [saturated_projection T a.val E a.property.1.2 inside K X hK,moments,projectionCoefficient]
  rw [←hedim,←hcard]
  field_simp
  ring

-- Equality Lemma 4.1, first assertion, with a genuine pair of remaining
-- arguments. A single intrinsic virtual density works for all replacements.
axiom critical_volume_density_4_1 {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (K X : Body (k+2)) :
    ∃ r : Virtual d, ∀ T : Refs k, (∀ i ∉ a.val, T i = C i) → ∀ ξ : Area d,
      HasBlockMeasure C a e T ξ → mv T K X = moment ξ (virtualTrace d r)

theorem blockDim_ge_two {C : Refs k} (a : MaxBlock C) : 2 ≤ blockDim C a := by
  change 2 ≤ Module.finrank ℝ (blockSpace C a.val)
  rw [a.property.1.2]
  have h := Finset.card_pos.mpr a.property.1.1
  omega

private theorem fixed_outside {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A : Body d) :
    ∀ i ∉ a.val, intrinsicReplacement C a e A i = C i := fun i hi => by
  simp [intrinsicReplacement,hi]

private theorem repeated_measure {C : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A : Body d) (hA : direction A = ⊤)
    (ξ : Area d) (hξ : IsSurfaceArea A ξ) : HasBlockMeasure C a e (intrinsicReplacement C a e A) ξ :=
  .repeated A hA (fun i hi => by simp [intrinsicReplacement,hi]) hξ

theorem unchanged_projection {C : Refs k} (hc : Critical C) : UnchangedProjection C := by
  intro T a hs
  let e := intrinsicCoordinates C a
  obtain ⟨ξ,hi⟩ := intrinsic_area_exists C hc a e
  let c := projectionCoefficient T a.val (blockSpace C a.val) (ball _)
  refine ⟨c * (blockDim C a : ℝ),?_⟩
  intro K hK
  rw [volume_projection_2_6 hc a e T (.unchanged hs hi) (ball _) K hK,hi K hK]
  dsimp [c]; ring

/-- Extend (2.6) to arbitrary virtual bodies generated by bodies in the block. -/
theorem volume_projection_virtual {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (T : Refs k) {ξ : Area d}
    (hξ : HasBlockMeasure C a e T ξ) (X : Body (k+2)) (z : Virtual (k+2))
    (hz : z ∈ blockVirtual (blockSpace C a.val)) :
    form T z (atom X) = projectionCoefficient T a.val (blockSpace C a.val) X *
      moment ξ (restrictedTrace e z) := by
  let R : Virtual (k+2) →ₗ[ℝ] C(Dir d,ℝ) :=
    { toFun := restrictedTrace e
      map_add' := fun f g => by ext u; change eval (f+g) _ = _; simp [restrictedTrace,virtualTrace]
      map_smul' := fun t f => by ext u; change eval (t • f) _ = _; simp [restrictedTrace,virtualTrace] }
  let m := (momentLinear ξ).comp R
  change form T z (atom X) = _ * m z
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K,hK,rfl⟩ := hy
    simpa using volume_projection_2_6 hc a e T hξ X K hK
  | zero => simp
  | add y v _ _ hy hv => simp [hy,hv,mul_add]
  | smul t y _ hy => simp [hy]; ring

/-- For the ball test, the factor in (2.6) is nonzero by the dimension
criterion. Testing on the relative unit ball suffices. -/
theorem projectionCoefficient_ne_zero {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) {ξ : Area d} (hξ : IsCoordinateArea C a e ξ) :
    projectionCoefficient C a.val (blockSpace C a.val) (ball _) ≠ 0 := by
  let E := blockSpace C a.val
  have hp := (blockBall_tests_of_spaces (T:=C) hc (dimension_criterion k)
    (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  simp only [criticalBall,form_atom] at hp
  have h := volume_projection_2_6 hc a e C (.unchanged (fun _ _ => rfl) hξ)
    (ball _) (subspaceBall E) (fun _ h => h.2)
  intro hzero
  rw [h,hzero,zero_mul] at hp
  exact hp.false

/-- Equality §2.1: testing a singleton gives centering. This also follows
for the intrinsic measure by the projection formula. -/
theorem intrinsic_area_centered {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) {ξ : Area d}
    (hξ : IsCoordinateArea C a e ξ) : normalMean ξ = 0 := by
  have hn : ((k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcoef := projectionCoefficient_ne_zero hc a e hξ
  apply normalMean_zero_of_tests
  intro s
  let b := pointBody (e s : Space (k+2))
  have hi : b.carrier ⊆ blockSpace C a.val := by
    rintro x (rfl : _ = _); exact (e s).property
  have h := (area_spec C (ball _) b)
  have he := area_centered_point C (ball _) _ (area_spec C (ball _)) (e s)
  change (∫ u, supportFn (pointBody (e s : Space (k+2))) u ∂(area C (ball _) : Measure _)) = _ at h
  rw [supportFn_pointBody,he] at h
  change (0 : ℝ) = _ * mv C b (ball _) at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left hn
  rw [volume_projection_2_6 hc a e C (.unchanged (fun _ _ => rfl) hξ) (ball _) b hi,
    show restrictedTrace e (atom b) = innerTests d s from restricted_point e s] at hz
  exact (mul_eq_zero.mp hz).resolve_left hcoef

/-- Equality §3.1: an annihilating direction of the intrinsic support would
annihilate the spanning maximal mixed area measure by (2.6). -/
theorem intrinsic_area_spanning {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) {ξ : Area d}
    (hξ : IsCoordinateArea C a e ξ) : supportSpan ξ = ⊤ := by
  let E := blockSpace C a.val
  let μ := area C (ball _)
  have hμ := area_spec C (ball _)
  rw [←Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro s hs
  have horth (u : Dir d) (hu : u ∈ supp ξ) : inner ℝ s (u : Space d) = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hs _ (Submodule.subset_span ⟨u,hu,rfl⟩)
  let v := atom (pointBody (e s : Space (k+2)))
  obtain ⟨q,hq,habs⟩ := local_abs_virtual E v (local_linear_virtual E (e s))
  have horig : HasBlockMeasure C a e C ξ := .unchanged (fun _ _ => rfl) hξ
  have hzero : moment ξ (restrictedTrace e q) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_supp ξ] with u hu
    change eval q (embeddedDirection e u) = 0
    rw [habs]
    have hi := congrArg (fun f : C(Dir d,ℝ) => f u) (restricted_point e s)
    change eval v (embeddedDirection e u) = inner ℝ s (u : Space d) at hi
    rw [hi,horth u hu,abs_zero]
  have h := virtual_area_representation C (ball _) μ hμ q
  rw [volume_projection_virtual hc a e C horig (ball _) q hq,hzero,mul_zero,mul_zero] at h
  have hmass : absIntegral μ (virtualTrace _ v) = 0 := by
    change (∫ u, |eval v u| ∂(μ : Measure _)) = 0
    simpa only [habs] using h
  have ht := eq_zero_on_support_of_absIntegral_eq_zero μ (virtualTrace _ v) hmass
  have hk : supportSpan μ ≤ ((innerSL ℝ) (e s : Space (k+2))).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change linearFn (e s : Space (k+2)) u = 0
    simpa [v,virtualTrace] using ht u hu
  rw [supportSpan_of_critical hc (dimension_criterion k) hμ] at hk
  have hss := hk (show (e s : Space (k+2)) ∈ (⊤ : Submodule ℝ (Space (k+2))) from trivial)
  have hs0 : e s = 0 := Subtype.ext (inner_self_eq_zero.mp hss)
  have hfin : s = 0 := e.injective (hs0.trans e.map_zero.symm)
  simpa [hfin]

/-- Extend Lemma 4.1 over the finite linear sum defining a virtual body. -/
theorem critical_virtual_density {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (z : Virtual (k+2)) (X : Body (k+2)) :
    ∃ r : Virtual d, ∀ T : Refs k, (∀ i ∉ a.val, T i = C i) → ∀ ξ : Area d,
      HasBlockMeasure C a e T ξ → form T z (atom X) = moment ξ (virtualTrace d r) := by
  let m (ξ : Area d) := (momentLinear ξ).comp (virtualTrace d)
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,fun _ _ ξ _ => by change _ = m ξ 0; simp⟩
  | add z y hz hy =>
    obtain ⟨r,hr⟩ := hz
    obtain ⟨s,hs⟩ := hy
    refine ⟨r+s,fun T hT ξ hξ => ?_⟩
    change _ = m ξ (r+s)
    simp only [map_add,LinearMap.add_apply,hr T hT ξ hξ,hs T hT ξ hξ]; rfl
  | single K t =>
    obtain ⟨r,hr⟩ := critical_volume_density_4_1 hc a e K X
    refine ⟨t • r,fun T hT ξ hξ => ?_⟩
    rw [show Finsupp.single K t = t • atom K by simp [atom]]
    change _ = m ξ (t • r)
    simp only [map_smul,LinearMap.smul_apply,form_atom,hr T hT ξ hξ,smul_eq_mul]; rfl

theorem mixed_area_duality_family {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (X : Body (k+2)) : Nonempty (DualityFamily C a X e) := by
  obtain ⟨ξ,hξ⟩ := intrinsic_area_exists C hc a e
  let n : ℝ := ((k+2 : ℕ) : ℝ)
  let c := projectionCoefficient C a.val (blockSpace C a.val) X
  have original : HasBlockMeasure C a e C ξ := .unchanged (fun _ _ => rfl) hξ
  have harea (T : Refs k) (z : Virtual (k+2)) :
      moment (area T X) (virtualTrace _ z) = n * form T z (atom X) :=
    virtual_area_representation T X _ (area_spec T X) z
  refine ⟨⟨ξ,intrinsic_area_spanning hc a e hξ,intrinsic_area_centered hc a e hξ,
    area C X,area_spec C X,fun A => area (intrinsicReplacement C a e A) X,
    fun A _ => area_spec _ _,?_,?_⟩⟩
  · intro z
    obtain ⟨g,hg⟩ := critical_virtual_density hc a e z X
    refine ⟨n • virtualTrace d g,?_,?_⟩
    · rw [harea,hg C (fun _ _ => rfl) ξ original]
      exact ((momentLinear ξ).map_smul n _).symm
    · intro A ν hA hν
      rw [harea,hg _ (fixed_outside a e A) ν (repeated_measure a e A hA ν hν)]
      exact ((momentLinear ν).map_smul n _).symm
  · refine ⟨n*c,?_⟩
    intro z hz
    constructor
    · rw [harea,volume_projection_virtual hc a e C original X z hz]; dsimp [c]; ring
    · intro A ν hA hν
      rw [harea,volume_projection_virtual hc a e _ (repeated_measure a e A hA ν hν) X z hz,
        projectionCoefficient_congr _ _ (fixed_outside a e A)]
      dsimp [c]; ring

/-- Push the intrinsic sphere measure forward through its orthonormal chart. -/
theorem coordinate_area_ambient {C : Refs k} (a : MaxBlock C)
    (e : Space (blockDim C a) ≃ₗᵢ[ℝ] blockSpace C a.val) {ξ : Area (blockDim C a)}
    (hξ : IsCoordinateArea C a e ξ) (finite : (supp ξ).Finite) :
    ∃ μ : Area (k+2), IsIntrinsicArea C a.val (blockSpace C a.val) μ ∧ (supp μ).Finite := by
  let j := embeddedDirection e
  let μ := ξ.map j
  let S := j '' supp ξ
  have hS : S.Finite := finite.image _
  have hs : supp μ ⊆ S := by
    change ((ξ.map j : Area _) : Measure _).support ⊆ S
    apply Measure.support_subset_of_isClosed hS.isClosed
    change ∀ᵐ u ∂((ξ.map j : Area _) : Measure _), u ∈ S
    rw [FiniteMeasure.toMeasure_map]
    apply (ae_map_iff j.continuous.aemeasurable hS.measurableSet).mpr
    filter_upwards [ae_mem_supp ξ] with u hu
    exact mem_image_of_mem j hu
  refine ⟨μ,⟨?_,?_⟩,hS.subset hs⟩
  · intro u hu
    obtain ⟨v,_,rfl⟩ := hs hu
    exact (e (v : Space _)).property
  · intro K hK
    change (∫ u, supportFn K u ∂((ξ.map j : Area _) : Measure _)) = _
    rw [FiniteMeasure.toMeasure_map,integral_map j.continuous.aemeasurable (continuous_supportFn K).aestronglyMeasurable]
    simpa [restrictedTrace,virtualTrace,j,moment] using hξ K hK

end PartI

/-- The normalized fixed block space for a critical collection with polytopal
maximal blocks. Every input beyond the hypotheses is a cited Part I fact. -/
noncomputable def polytopal_block_space (C : Refs k) (hc : Critical C) (hp : allBlocksPoly C) :
    FixedBlockSpace C (PartI.area C (ball _)) := by
  apply Nonempty.some
  apply fixedBlockSpace_of_finite_support hc _ (PartI.unchanged_projection hc)
    (fun a => (PartI.mixed_area_duality_family hc a (intrinsicCoordinates C a) (ball _)).some)
    (fun a => PartI.minkowski_intrinsic _ (PartI.blockDim_ge_two a))
  intro a
  let e := intrinsicCoordinates C a
  obtain ⟨ξ,hi⟩ := PartI.intrinsic_area_exists C hc a e
  exact PartI.coordinate_area_ambient a e hi (PartI.intrinsic_area_finite_of_polytopes a e hi (hp a))

end AFStability
