import AFStability.GluingStep
import AFStability.GluingLawFromPartI

/-! The two-block induction step, including the existence of the two random
replacement laws, the common primitive normalization and the trace comparisons. -/
noncomputable section
open AFPart2 AFPart2.Geometry AFStability.Quadrature MeasureTheory Set Topology
namespace AFStability.Gluing
variable {k d : ℕ}

private theorem nonemptyDir (hd : 2 ≤ d) : Nonempty (Dir d) := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m + 2 := ⟨d-2, by omega⟩
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space (m+2))) (r := 1)).mpr zero_le_one
  exact ⟨⟨x,hx⟩⟩

private theorem sampleSecond (ξ : Area d) [Nonempty (Dir d)] : SecondCountableTopology (SampleSpace ξ) := by
  let N := Module.finrank ℝ (SphereMoments d × ℝ) + 1
  letI : SecondCountableTopology (Rule (Dir d) N) := by infer_instance
  let e : SampleSpace ξ → Rule (Dir d) N := Subtype.val
  exact (show Topology.IsInducing e from ⟨rfl⟩).secondCountableTopology

private theorem sampleMetrizable (ξ : Area d) [Nonempty (Dir d)] : TopologicalSpace.MetrizableSpace (SampleSpace ξ) := by
  let N := Module.finrank ℝ (SphereMoments d × ℝ) + 1
  let e : SampleSpace ξ → Rule (Dir d) N := Subtype.val
  letI : TopologicalSpace.MetrizableSpace (Rule (Dir d) N) := by infer_instance
  exact (show Topology.IsEmbedding e from ⟨⟨rfl⟩,Subtype.val_injective⟩).metrizableSpace

theorem twoBlockInputs_of_normalization {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (N : NormalizationGeometry C a b) :
    Nonempty (TwoBlockInputs C a b) := by
  let ea := intrinsicCoordinates C a
  let eb := intrinsicCoordinates C b
  obtain ⟨α,hα⟩ := PartI.intrinsic_area_exists C hc a ea
  obtain ⟨β,hβ⟩ := PartI.intrinsic_area_exists C hc b eb
  letI : Nonempty (Dir (blockDim C a)) := nonemptyDir (PartI.blockDim_ge_two a)
  letI : Nonempty (Dir (blockDim C b)) := nonemptyDir (PartI.blockDim_ge_two b)
  let P := (exists_coordinateLaw a ea α hc (PartI.blockDim_ge_two a) hα).some
  let Q := (exists_coordinateLaw b eb β hc (PartI.blockDim_ge_two b) hβ).some
  letI := sampleSecond α
  letI := sampleMetrizable α
  obtain ⟨ξ,hi,hcent⟩ := exists_unchanged_areas hc a b
  exact ⟨⟨ξ,hi,(fun t => frozen_original_projection t.val (hi t)),N,
    SampleSpace α,SampleSpace β,inferInstance,inferInstance,(pairLaw_from_coordinateLaw P Q hc hab ξ hi hcent).some⟩⟩

end AFStability.Gluing
