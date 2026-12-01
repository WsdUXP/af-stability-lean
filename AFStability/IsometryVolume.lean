import AFStability.DualityGeometry
import AFPart2.ReferenceSlots
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Isometric transport of intrinsic mixed volumes and support functions. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFStability
open AFPart2.Geometry
variable {n d k : ℕ}

theorem polarization_isometry {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (e : V ≃ₗᵢ[ℝ] W)
    (L : List (Set V)) :
    polarization volume (L.map fun K => e '' K) = polarization volume L := by
  classical
  let h : Set V →+ Set W := { toFun := fun S => e '' S
                              map_zero' := by rw [Set.image_zero,map_zero]; rfl
                              map_add' := fun _ _ => Set.image_add e }
  have measure_image (S : Set V) : volume (h S) = volume S := by
    have hh := e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding (e '' S)
    simpa [h,e.injective.preimage_image] using hh.symm
  let f := L.get
  have he : L.map (fun K => e '' K) = List.ofFn (fun i : Fin L.length => h (f i)) := by
    change List.map h L = List.ofFn (h ∘ L.get)
    rw [←List.map_ofFn,List.ofFn_get]
  calc
    _ = indexPolar volume L.length (fun i : Fin L.length => h (f i)) := by rw [he,ofFn_indexPolar]
    _ = indexPolar volume L.length f := by
      unfold indexPolar
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [← map_sum h,measure_image]
    _ = _ := by rw [←ofFn_indexPolar]; simp [f]

private theorem preimage_embeddedBody (E : Submodule ℝ (Space n)) (e : Space d ≃ₗᵢ[ℝ] E)
    (K : Body d) : Subtype.val ⁻¹' (embeddedBody e K).carrier = e '' K.carrier := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,Subtype.ext h⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩

theorem embeddedBody_inside {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (K : Body d) : (embeddedBody e K).carrier ⊆ E := by
  rintro _ ⟨z,_,rfl⟩
  exact (e z).property

theorem preimage_local_body {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (K : Body n) (hK : K.carrier ⊆ E) : ∃ J : Body d, embeddedBody e J = K := by
  let j := E.subtype.comp e.toLinearEquiv.toLinearMap
  have hj : Topology.IsClosedEmbedding j :=
    E.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding
  let J : Body d := { carrier := j ⁻¹' K.carrier
                      convex' := K.convex.linear_preimage j
                      nonempty' := by
                        obtain ⟨z,hz⟩ := K.nonempty
                        refine ⟨e.symm ⟨z,hK hz⟩,?_⟩
                        simpa [j] using hz
                      isCompact' := hj.isCompact_preimage K.isCompact }
  refine ⟨J,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    refine ⟨e.symm ⟨x,hK hx⟩,?_,?_⟩
    · change j _ ∈ K.carrier
      simpa [j] using hx
    · simp

theorem supportFn_embeddedBody {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (K : Body d) (u : Dir d) :
    supportFn (embeddedBody e K) (embeddedDirection e u) = supportFn K u := by
  obtain ⟨x,hx,hx'⟩ := exists_supportPoint (embeddedBody e K) (embeddedDirection e u)
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨z,hz,hz'⟩ := exists_supportPoint K u
  apply le_antisymm
  · rw [←hx']
    change inner ℝ (e y) (e (u : Space d)) ≤ _
    exact (e.inner_map_map y (u : Space d)).le.trans (inner_le_supportFn K u hy)
  · rw [←hz',←e.inner_map_map z (u : Space d)]
    exact inner_le_supportFn (embeddedBody e K) (embeddedDirection e u) ⟨z,hz,rfl⟩

theorem repeated_intrinsic_volume {C T : Refs k} (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A J : Body d)
    (hs : ∀ i ∈ a.val, T i = embeddedBody e A) :
    intrinsicFor T a.val (blockSpace C a.val) (embeddedBody e J) =
      polarization volume (J.carrier :: List.replicate a.val.card A.carrier) := by
  let E := blockSpace C a.val
  let ids := a.val.sort (· ≤ ·)
  have he : (ids.map fun i => referenceIn E (T i)) =
      List.replicate a.val.card (e '' A.carrier) := by
    have hlen : ids.length = a.val.card := Finset.length_sort _
    rw [←hlen,List.map_eq_replicate_iff]
    intro i hi
    rw [hs i (by simpa [ids] using hi),referenceIn_of_subset E (embeddedBody_inside e A),
      preimage_embeddedBody E e A]
  unfold intrinsicFor
  rw [show (a.val.sort (· ≤ ·)).map (fun i => referenceIn (blockSpace C a.val) (T i)) = _ from he,
    preimage_embeddedBody _ e J]
  simpa using polarization_isometry e (J.carrier :: List.replicate a.val.card A.carrier)

end AFStability
