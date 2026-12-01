import AFStability.GraphPositiveNetworks
import AFStability.GraphIntrinsicAtoms
import AFStability.GraphRayTraceMeasure

/-! The canonical outside vertex lists, finite intrinsic atoms, actual
positive affine networks, and normal-fan comparison they must satisfy. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Gluing Graph Set MeasureTheory
open scoped Classical
variable {k d : ℕ}

def outerVertices {C : Refs k} (a : MaxBlock C) (poly : ∀ i ∉ a.val, isPoly (C i)) :
    PolytopeVertices (outerSlots C a.val).get := verticesOfPoly _ fun j => by
  have h := List.get_mem (outerSlots C a.val) j
  simp only [outerSlots,List.mem_map] at h
  obtain ⟨i,hi,he⟩ := h
  change C i = (outerSlots C a.val).get j at he
  rw [←he]
  exact poly i (by simpa using hi)

def canonicalNetworks {C : Refs k} (a : MaxBlock C) (P : PolytopeVertices (outerSlots C a.val).get)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ν : Area d) (finite : (supp ν).Finite) :
    AffineFiberNetworks (blockSpace C a.val) (intrinsicAtoms e ν finite) :=
  P.positiveNetworks (intrinsicAtoms_inside e finite) a.val

/-- Only geometric assertions about the concrete polytopal normal fans
and their weighted tangents remain. -/
def CanonicalFanComparison {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (poly : ∀ i ∉ a.val, isPoly (C i)) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d)
    (P : PolytopeVertices (outerSlots C a.val).get) : Prop :=
  let U := (finite_transverse_support hc a poly).toFinset
  let H := equatorialSubdivision a e poly U
  ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν → isPoly A → (0 : Space d) ∈ A.carrier →
    ∀ h : SampleData ξ ν,
      let N := canonicalNetworks a P e ν h.1
      ((H.directions A).append (N.directions (ambientMeasure e ν))).PolyhedralRefinements (intrinsicReplacement C a e A) ∧
        ∀ i, (N.net i).Balanced

end AFStability.OneBlock
