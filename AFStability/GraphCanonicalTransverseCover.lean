import AFStability.GraphCanonicalCell
import AFStability.GraphPositiveNetworks
import AFStability.GraphPositiveFiber
import AFStability.GraphIntrinsicAtoms
import AFStability.GraphNetworkRadialCover

/-! Every off-equator point in the interior of a positive actual fan edge
belongs to a cone in the finite canonical positive-piece network. -/
noncomputable section
namespace AFStability.Graph.EdgeArc
open AFPart2 AFPart2.Geometry Gluing OneBlock Set MeasureTheory
open scoped Pointwise
variable {k d : ℕ} {R : Body (k+2)} {i : FanEdge R} (G : EdgeArc R i)

theorem canonical_transverse_cover (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A : Body d) (full : direction A = ⊤) (poly : isPoly A)
    (ν : Area d) (surf : IsSurfaceArea A ν) (finite : (supp ν).Finite)
    (P : PolytopeVertices (outerSlots C a.val).get)
    (polyT : ∀ j, isPoly (intrinsicReplacement C a e A j)) (simpleR : simple R)
    (ref : ∀ j, refines R (intrinsicReplacement C a e A j)) (pos : 0 < G.weight (intrinsicReplacement C a e A))
    (t : ℝ) (ht : t∈Ioo 0 G.arc.length) (off : (G.arc.point t).val ∉ (blockSpace C a.val)ᗮ) :
    let N := P.positiveNetworks (intrinsicAtoms_inside e finite) a.val
    let B := N.directions (ambientMeasure e ν)
    ∃ j, G.arc.point t ∈ twoCone (B.sourceDir j) (B.targetDir j) := by
  classical
  intro N B
  let T := intrinsicReplacement C a e A
  let E := blockSpace C a.val
  let J : LocalBody C a := ⟨embeddedBody e A,embeddedBody_inside e _,embeddedBody_full e A full⟩
  let b := replaceLabel hc a J a
  let η := ambientMeasure e ν
  let atoms := intrinsicAtoms e ν finite
  have space : blockSpace T b.val = E := label_space hc a J a
  have intrinsic : IsIntrinsicArea T b.val (blockSpace T b.val) η := by
    rw [space,show b.val = a.val from label_val _ _ _ _]
    exact ambient_repeated a A surf (fun i hi => by simp [T,intrinsicReplacement,hi])
  have covers : supp η ⊆ (atoms : Set _) := intrinsicAtoms_covers e finite
  have hn : (supp η).Finite := atoms.finite_toSet.subset covers
  obtain ⟨j,hj⟩ := a.property.1.1
  have localRef : refines R (embeddedBody e A) := by simpa [intrinsicReplacement,hj] using ref j
  have hw := G.arc.point_open t ht
  have away := G.avoids_equator_of_full_slot E _ (embeddedBody_inside e A) (embeddedBody_full e A full) localRef hw off
  have hk : 0 < k := by have := j.isLt; omega
  obtain ⟨v,hv,fib⟩ := G.constant_fiber T b η intrinsic hn hk polyT simpleR ref pos (fun w h => by rw [space]; exact away w h)
  rw [space] at fib
  obtain ⟨v',hν,rfl⟩ := (mem_intrinsicAtoms e finite v).mp (covers hv)
  let V := embeddedDirection e v'
  let H := P.maximumPattern G.arc.midpoint.val
  let F := P.chartFace Eᗮ V.val H
  have vr : V.val ∈ E := (e v'.val).property
  have href := outside_body_refines C a e A ref
  obtain ⟨x,hx,coord,pattern⟩ := G.open_chart_coordinate P E V vr href hw (fib _ hw)
  have rank := G.canonical_cell_rank C a e A v' P ref fib pos
  have real : P.RealizedOneFace Eᗮ V H := ⟨⟨x,hx.1,pattern.symm⟩,rank⟩
  let label : P.rankOneLabels Eᗮ V := ⟨H,Finset.mem_filter.mpr ⟨Finset.mem_univ _,real⟩⟩
  let Q := P.allOneFaces Eᗮ V
  let parts := Q.cell label
  have hxp : x ∈ ⋃ p ∈ parts.pieces, p.carrier := by rw [←parts.cover]; exact hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hxp
  obtain ⟨hp,xp⟩ := mem_iUnion.mp hp
  have weight := G.canonical_piece_positive C a e A poly ν surf v' P ref fib pos parts p hp
  have allmem : p ∈ Q.pieces := Finset.mem_biUnion.mpr ⟨label,Finset.mem_univ _,hp⟩
  have weighted : p ∈ P.weightedPieces E V := (P.weighted_mem E V p).mpr ⟨allmem,weight⟩
  let v₀ : atoms := ⟨V,covers hv⟩
  obtain ⟨l,hl⟩ := ChartNetwork.piece_surjective (P.weightedPieces E V) p weighted
  have isin : x ∈ ((N.net v₀).straight l).carrier := by
    rw [show (N.net v₀).straight l = _ from P.positiveNetworks_piece (intrinsicAtoms_inside e finite) a.val v₀ l]
    exact hl.symm ▸ xp
  exact ⟨⟨v₀,l⟩,N.mem_twoCone_of_straight η v₀ l isin (Real.sqrt_pos.mpr (by positivity)) coord⟩

end AFStability.Graph.EdgeArc
