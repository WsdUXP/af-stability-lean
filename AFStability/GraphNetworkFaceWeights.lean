import AFStability.GraphCanonicalChartWeight
import AFStability.GraphNetworkWeightCoordinates
import AFStability.GraphPositiveNetworks
import AFStability.GraphIntrinsicAtoms

/-! The canonical collection of positive transverse network arcs has its
actual pointwise mixed-area face weight at every interior direction. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Gluing Set MeasureTheory
variable {k d : ℕ}

set_option maxHeartbeats 1500000 in
theorem positiveNetworks_faceWeight (C : Refs k) (b : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C b.val) (P : PolytopeVertices (outerSlots C b.val).get)
    (A : Body d) (poly : isPoly A) (ν : Area d) (area : IsSurfaceArea A ν) (finite : (supp ν).Finite) :
    let N := P.positiveNetworks (intrinsicAtoms_inside e finite) b.val
    let B := N.directions (ambientMeasure e ν)
    ∀ q t, t ∈ Ioo 0 (B.len q) → B.faceWeight (intrinsicReplacement C b e A) q t = B.weight q := by
  classical
  intro N B q θ hθ
  obtain ⟨i,j⟩ := q
  let E := blockSpace C b.val
  let F := (outerSlots C b.val).get
  let μ := ambientMeasure e ν
  let q : N.Ind := ⟨i,j⟩
  let w := B.unitArc q θ
  let L := (N.net i).line j
  let Q := P.weightedPieces E i.val
  let p := ChartNetwork.piece Q j
  let C₀ := P.allOneFaces Eᗮ i.val
  have hp : p ∈ Q := ChartNetwork.piece_mem Q j
  have hcell := ((P.weighted_mem E i.val p).mp hp).1
  obtain ⟨y,c,lo,hi,hc,place⟩ := networkDirections_interior N.net (fun i => i.val)
    (fun i => (μ : Measure _).real {i.val}) N.perp N.strict i j hθ
  let un (s : StraightPiece (k+2)) (h : s ∈ Q) := C₀.unit ((P.weighted_mem E i.val s).mp h).1
  let rate (s : StraightPiece (k+2)) := s.actualWeight Eᗮ F i.val/chartBinomial b.val
  have ratepos (s) (h : s ∈ Q) : 0 < rate s :=
    div_pos ((P.weighted_mem E i.val s).mp h).2 (chartBinomial_pos b.val)
  obtain ⟨s,hs,eq⟩ := ChartNetwork.piece_interior_param Q un rate ratepos j y lo hi
  change L.point y = p.point s at eq
  change w.val = c • (i.val.val + L.point y) at place
  have dir : chartDirection i.val (p.point s) = w :=
    chartDirection_of_positive i.val w _ c hc (eq ▸ place)
  have he := N.inside i.val i.property
  obtain ⟨const,flat⟩ := C₀.piece_face_data hcell he hs
  have parallel (l) (hl : l ∉ b.val) : ∀ x ∈ (exposedBody (C l) w).carrier,
      ∀ z ∈ (exposedBody (C l) w).carrier, inner ℝ (x-z) L.axis = 0 := by
    have mem : C l ∈ outerSlots C b.val := List.mem_map.mpr ⟨l,by simpa using hl,rfl⟩
    obtain ⟨h,hh⟩ := List.mem_iff_get.mp mem
    rw [←hh,← dir]
    exact flat h
  obtain ⟨v,_,vv⟩ := (mem_intrinsicAtoms e finite i.val).mp i.property
  have val : (e v.val : Space (k+2)) = i.val.val := congrArg Subtype.val vv
  let x₀ : ↥(Eᗮ ⊓ (ℝ ∙ L.axis)ᗮ) := ⟨L.origin,N.origin i j,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr L.perpendicular⟩
  have chart : w.val = c • ((e v.val : Space (k+2)) + (x₀ : Space (k+2)) + y • L.axis) := by
    rw [val]; simpa [ChartLine.point,add_assoc,x₀] using place
  have main := chart_weight_canonical C b e A poly ν area v L.axis (N.axis i j) L.unit x₀ w y c hc chart parallel
  have hmass : (μ : Measure (Dir (k+2))).real {i.val} = (ν : Measure (Dir d)).real {v} := by
    rw [←vv]; exact embedded_atom_mass e ν v
  have hconst : fiberEdgeWeight Eᗮ L.axis (fun h => exposedBody (F h) w) = p.actualWeight Eᗮ F i.val := by
    rw [←dir]; exact const
  have plane : arcPlane (B.sourceDir q) (B.sourceTangent q) =
      (lineFacePlane ((e v.val : Space (k+2)) + (x₀ : Space (k+2))) L.axis)ᗮ := by
    rw [val]; exact network_chart_plane N μ i j
  change B.faceWeight (intrinsicReplacement C b e A) q θ = _
  rw [Directions.faceWeight,plane]
  change projectedEdgeVolume _ (fun h => exposedBody (intrinsicReplacement C b e A h) w) =
    (μ : Measure (Dir (k+2))).real {i.val} * ((N.net i).weight j * L.width)
  rw [main,hmass,hconst]
  rfl

end AFStability.Graph.PolytopeVertices
