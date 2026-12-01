import AFStability.GraphActualNetworks
import AFStability.OneBlockAtlas
import AFStability.OneBlockTraceSupport

/-! The remaining geometric realization in Lemma 1.7 expressed using
ordinary normal fans and the affine networks of the positive faces. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Graph Gluing Set MeasureTheory
variable {k d : ℕ}

structure UniformNetworkBounds where
  vertices : ℕ
  radius : ℝ
  weight : ℝ
  radius_nonneg : 0 ≤ radius
  weight_pos : 0 < weight

structure RealizedNetworks {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
    (H : EquatorialSubdivision C a e) (U : Finset (Dir (k+2))) (c : UniformNetworkBounds)
    (A : Body d) (ν : Area d) where
  atoms : Finset (Dir (k+2))
  covers : ∀ w ∈ supp (ambientMeasure e ν), w ∈ atoms
  network : AffineFiberNetworks (blockSpace C a.val) atoms
  count : ∀ i, Fintype.card (network.V i) ≤ c.vertices
  radius : ∀ i j, ‖(network.net i).pos j‖ ≤ c.radius
  lower : ∀ i j, c.weight ≤ (network.net i).weight j
  connected : ∀ i, (network.net i).vertices.Connected
  balanced : ∀ i, letI := Classical.typeDecidableEq (network.V i); (network.net i).Balanced
  marked : ∀ i (r : network.R i), ∃ u ∈ U, u.val = ((network.net i).line (.inr r)).axis
  fan : ((H.directions A).append (network.directions (ambientMeasure e ν))).PolyhedralRefinements
    (intrinsicReplacement C a e A)

/-- Uniformity is needed only for finite polytopal replacements matching
the source mass, first moment and second moment. -/
def PolytopalNetworkRealization {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) : Prop :=
  let U := (finite_transverse_support hc a poly).toFinset
  let H := equatorialSubdivision a e poly U
  ∃ c : UniformNetworkBounds, ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν →
    isPoly A → (0 : Space d) ∈ A.carrier → SampleData ξ ν → Nonempty (RealizedNetworks H U c A ν)

theorem intrinsic_mass_positive {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ) :
    0 < (ξ.mass : ℝ) := by
  let E := blockSpace C a.val
  let B := subspaceBall E
  let μ := ambientMeasure e ξ
  have bi : B.carrier ⊆ E := fun _ h => h.2
  have hi := ambient_original a source
  obtain ⟨c,hc'⟩ := frozen_original_projection a hi (ball _)
  have he := hc' (atom B) (atom_mem_blockVirtual bi)
  have hm : blockIntegral μ (atom B) = (ξ.mass : ℝ) := by
    change (∫ u, eval (atom B) u ∂(μ : Measure _)) = _
    calc
      _ = ((ambientMeasure e ξ).mass : ℝ) := by
        rw [eval_atom,hi.2 B bi]
        exact (intrinsic_ball_mass hi).symm
      _ = _ := congrArg NNReal.toReal (measure_map_mass _ e ξ)
  have pos : 0 < form C (atom B) (atom (ball _)) :=
    (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  change _ = c*blockIntegral μ (atom B) at he
  rw [he,hm] at pos
  by_contra h
  have hz : (ξ.mass : ℝ) = 0 := le_antisymm (le_of_not_gt h) (by positivity)
  simp [hz] at pos

end AFStability.OneBlock
