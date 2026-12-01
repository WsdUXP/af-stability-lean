import AFStability.IntrinsicAmbientDensity
import AFStability.GluingStep

noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry MeasureTheory Set
variable {k : ℕ}

namespace PartI

/-- Equality Lemma 4.1 on the ambient unit sphere. The density is an
actual virtual body in E; the two arguments kept fixed here are convex
bodies. The measure is specified by its intrinsic mixed-volume integrals. -/
theorem block_density_ambient (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (K X : Body (k+2)) :
    ∃ r ∈ blockVirtual (blockSpace C a.val), ∀ D : Refs k,
      (∀ i ∉ a.val, D i = C i) →
      (D = C ∨ ∃ A : Body (k+2), A.carrier ⊆ (blockSpace C a.val : Set _) ∧
        direction A = blockSpace C a.val ∧ ∀ i ∈ a.val, D i = A) →
      ∀ μ, IsIntrinsicArea D a.val (blockSpace C a.val) μ →
      mv D K X = blockIntegral μ r := block_density_ambient_of_coordinates C hc a K X

theorem intrinsic_area_ambient_exists {C : Refs k} (hc : Critical C) (a : MaxBlock C) :
    ∃ μ, IsIntrinsicArea C a.val (blockSpace C a.val) μ := by
  let e := intrinsicCoordinates C a
  obtain ⟨ξ,hi⟩ := intrinsic_area_exists C hc a e
  let j := embeddedDirection e
  let μ := ξ.map j
  refine ⟨μ,?_,fun K hk => ?_⟩
  · have hs : supp μ ⊆ {u : Dir (k+2) | (u : Space (k+2)) ∈ blockSpace C a.val} := by
      apply Measure.support_subset_of_isClosed ((blockSpace C a.val).closed_of_finiteDimensional.preimage continuous_subtype_val)
      change ∀ᵐ u : Dir (k+2) ∂((ξ.map j : Area _) : Measure (Dir (k+2))), (u : Space (k+2)) ∈ blockSpace C a.val
      rw [FiniteMeasure.toMeasure_map]
      apply (ae_map_iff j.continuous.aemeasurable
        ((blockSpace C a.val).closed_of_finiteDimensional.preimage continuous_subtype_val).measurableSet).mpr
      exact Filter.Eventually.of_forall (fun u => (e (u : Space _)).property)
    exact fun _ hu => hs hu
  · change (∫ u, supportFn K u ∂((ξ.map j : Area _) : Measure _)) = _
    rw [FiniteMeasure.toMeasure_map,integral_map j.continuous.aemeasurable (continuous_supportFn K).aestronglyMeasurable]
    simpa [restrictedTrace,virtualTrace,j,moment] using hi K hk

end PartI

/-- Equation (2.5), extended by linearity in the local support function.
The explicit scalar is valid with arbitrary changes outside s. -/
theorem ambient_local_pairing (T : Refs k) (s : Finset (Fin k))
    (E : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ E = s.card+1)
    (hT : ∀ i ∈ s, direction (T i) ≤ E) {μ : Area (k+2)} (hμ : IsIntrinsicArea T s E μ)
    (X : Body (k+2)) (z : Virtual (k+2)) (hz : z ∈ blockVirtual E) :
    form T z (atom X) = PartI.projectionCoefficient T s E X * blockIntegral μ z := by
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by rw [rank]; positivity
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨K,hK,rfl⟩ := hw
    rw [form_atom, PartI.saturated_projection T s E rank hT K X hK]
    simp only [blockIntegral, eval_atom, hμ.2 K hK,PartI.projectionCoefficient]
    rw [← rank]
    field_simp
  | zero => simp [blockIntegral]
  | add v w _ _ hv hw =>
    simp [blockIntegral,integral_add (integrable_eval v μ) (integrable_eval w μ),mul_add] at *
    linarith
  | smul t v _ hv => simp [blockIntegral,integral_const_mul] at *; rw [hv]; ring

theorem intrinsic_for_tuples {C D : Refs k} (hc : Critical C)
    (grow : ∀ i, direction (C i) ≤ direction (D i))
    (fixed : ∀ b : MaxBlock C, blockSpace D b.val = blockSpace C b.val) (a : MaxBlock C) :
    ∃ μ, IsIntrinsicArea D a.val (blockSpace C a.val) μ := by
  have dim (t) := Submodule.finrank_mono (iSup₂_mono (fun i (_ : i ∈ t) => grow i) :
    blockSpace C t ≤ blockSpace D t)
  obtain ⟨b,hb⟩ := maximalBlock_survives hc dim a (by rw [fixed])
  obtain ⟨μ,hm⟩ := PartI.intrinsic_area_ambient_exists (critical_of_blockDimensions_le hc dim) b
  rw [hb,fixed] at hm
  exact ⟨μ,hm⟩

end AFStability
