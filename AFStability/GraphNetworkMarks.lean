import AFStability.GraphPositiveNetworks
import AFStability.GraphRayProvenance
import AFStability.GraphRayMarked
import AFStability.OneBlockTraceSupport

/-! Every selected positive ray of every actual affine network ends at
a genuine normal in the finite support of the fixed block-ball area. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2 AFPart2.Geometry Set
variable {k : ℕ} {C : Refs k} (hc : Critical C) (a : MaxBlock C) (outside : ∀ i ∉ a.val, isPoly (C i))
variable (P : PolytopeVertices (outerSlots C a.val).get)
variable {atoms : Finset (Dir (k+2))} (inside : ∀ i ∈ atoms, i.val ∈ blockSpace C a.val)

include hc outside in
theorem weighted_ray_marked (v : Dir (k+2)) (hv : v.val ∈ blockSpace C a.val) (x d : Space (k+2))
    (h : StraightPiece.ray x d ∈ P.weightedPieces (blockSpace C a.val) v) :
    ∃ u ∈ supp (PartI.area C (subspaceBall (blockSpace C a.val))), u.val = d := by
  let E := blockSpace C a.val
  let p := StraightPiece.ray x d
  let Q := P.allOneFaces Eᗮ v
  obtain ⟨hp,pos⟩ := (P.weighted_mem _ _ _).mp h
  have unit : ‖d‖ = 1 := Q.unit (p:=p) hp
  let u : Dir (k+2) := ⟨d,by simpa using unit⟩
  let w := chartDirection v (x+d)
  have he : u.val ∈ Eᗮ := (Q.in_subspace P hp).2
  have along := Q.full_ray P hv hp
  have weight : 0 < fiberEdgeWeight Eᗮ d (fun i => exposedBody ((outerSlots C a.val).get i) w) := by
    simpa [StraightPiece.actualWeight,StraightPiece.weightAt,StraightPiece.sampleTime,StraightPiece.bounded,
      StraightPiece.point,StraightPiece.start,StraightPiece.axis,w] using pos
  exact ⟨u,positive_ray_marked hc a outside P v.val x u w he along weight,rfl⟩

theorem positiveNetworks_marked (i : atoms) (r : (P.positiveNetworks inside a.val).R i) :
    ∃ u ∈ (OneBlock.finite_transverse_support hc a outside).toFinset,
      u.val = (((P.positiveNetworks inside a.val).net i).line (.inr r)).axis := by
  rcases r with ⟨p,h⟩
  have hh := Finset.mem_filter.mp (show p ∈ ChartNetwork.rayPieces _ from h)
  cases p with
  | segment x d l hl => simp [StraightPiece.bounded] at hh
  | ray x d =>
    obtain ⟨u,hu,eq⟩ := P.weighted_ray_marked hc a outside i.val (inside i.val i.property) x d hh.1
    exact ⟨u,(OneBlock.finite_transverse_support hc a outside).mem_toFinset.mpr hu,eq⟩

end AFStability.Graph.PolytopeVertices
