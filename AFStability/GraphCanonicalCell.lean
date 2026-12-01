import AFStability.GraphCellSample
import AFStability.GraphCellAxis
import AFStability.GraphCanonicalChartWeight

/-! The sign of the actual spherical edge density forces strictly
positive sample weight in every piece of its realized transverse cell.
This includes the empty outside tuple. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
open scoped Pointwise
variable {k d : ℕ}

theorem outside_body_present (C : Refs k) (s : Finset (Fin k)) (i : Fin k) (hi : i ∉ s) :
    ∃ j, C i = (outerSlots C s).get j := by
  have h : C i ∈ outerSlots C s := List.mem_map.mpr ⟨i,by simpa using hi,rfl⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  exact ⟨j,hj.symm⟩

theorem outside_body_refines (C : Refs k) (b : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C b.val) (A : Body d) {R : Body (k+2)}
    (ref : ∀ i, refines R (intrinsicReplacement C b e A i)) :
    ∀ j, refines R ((outerSlots C b.val).get j) := by
  intro j
  have h := List.get_mem (outerSlots C b.val) j
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have h' : i ∉ b.val := by simpa using hi
  rw [←he]
  simpa [intrinsicReplacement,h'] using ref i

namespace EdgeArc
variable {R : Body (k+2)} {i : FanEdge R} (G : EdgeArc R i)

theorem canonical_cell_rank (C : Refs k) (b : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C b.val) (A : Body d) (v : Dir d)
    (P : PolytopeVertices (outerSlots C b.val).get)
    (ref : ∀ j, refines R (intrinsicReplacement C b e A j))
    (fiber : ∀ w ∈ openTwoCone G.src G.dst, w ∈ sphericalFiber (blockSpace C b.val) (embeddedDirection e v))
    (pos : 0 < G.weight (intrinsicReplacement C b e A)) :
    let F := P.chartFace (blockSpace C b.val)ᗮ (e v.val : Space _) (P.maximumPattern G.arc.midpoint.val)
    Module.finrank ℝ (Submodule.span ℝ (F-F)) = 1 := by
  apply G.positive_cell_rank (intrinsicReplacement C b e A) P _ (embeddedDirection e v) (e v.val).property
    (outside_body_refines C b e A ref) fiber _ pos
  intro j
  by_cases h : j ∈ b.val
  · left
    rw [show intrinsicReplacement C b e A j = embeddedBody e A by simp [intrinsicReplacement,h]]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (blockSpace C b.val).sub_mem (embeddedBody_inside e A hx.1) (embeddedBody_inside e A hy.1)
  · right
    simpa [intrinsicReplacement,h] using outside_body_present C b.val j h

set_option maxHeartbeats 650000 in
theorem canonical_piece_positive (C : Refs k) (b : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C b.val) (A : Body d) (poly : isPoly A)
    (ν : Area d) (area : IsSurfaceArea A ν) (v : Dir d)
    (P : PolytopeVertices (outerSlots C b.val).get) (ref : ∀ j, refines R (intrinsicReplacement C b e A j))
    (fiber : ∀ w ∈ openTwoCone G.src G.dst, w ∈ sphericalFiber (blockSpace C b.val) (embeddedDirection e v))
    (pos : 0 < G.weight (intrinsicReplacement C b e A)) :
    let E := blockSpace C b.val
    let V := embeddedDirection e v
    let F := P.chartFace Eᗮ V.val (P.maximumPattern G.arc.midpoint.val)
    ∀ (parts : LineDecomposition F) (p : StraightPiece (k+2)), p ∈ parts.pieces →
      0 < p.actualWeight Eᗮ (outerSlots C b.val).get V := by
  intro E V F parts p hp
  have rank := G.canonical_cell_rank C b e A v P ref fiber pos
  have ha := parts.axis_mem_span hp
  have hv : V.val ∈ E := (e v.val).property
  have href := outside_body_refines C b e A ref
  obtain ⟨axis,_,x₀,t,c,hc,coord,plane⟩ :=
    G.cell_axis_coordinates P E V hv href fiber p.axis (parts.unit _ hp) rank ha
  have par (j) (hj : j ∉ b.val) (x) (hx : x ∈ (exposedBody (C j) G.arc.midpoint).carrier)
      (y) (hy : y ∈ (exposedBody (C j) G.arc.midpoint).carrier) : inner ℝ (x-y) p.axis = 0 := by
    obtain ⟨s,hs⟩ := outside_body_present C b.val j hj
    rw [hs] at hx hy
    have mem : x-y ∈ direction (exposedBody ((outerSlots C b.val).get s) G.arc.midpoint) :=
      Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
    have perp := P.cell_perpendicular_exposed Eᗮ V.val G.arc.midpoint s mem
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp perp p.axis ha
  have id := chart_weight_canonical C b e A poly ν area v p.axis axis (parts.unit _ hp) x₀ G.arc.midpoint t c hc coord par
  dsimp only at id
  have eqV : V.val = (e v.val : Space (k+2)) := rfl
  rw [eqV] at plane
  rw [plane] at id
  change 0 < projectedEdgeVolume (arcPlane G.src G.arc.tangent) _ at pos
  rw [id] at pos
  have hν : 0 ≤ (ν : Measure (Dir d)).real {v} := measureReal_nonneg
  have scalar : 0 < Real.sqrt (1 + ‖x₀‖^2) := Real.sqrt_pos.mpr (by positivity)
  have bin : 0 < (Nat.choose k b.val.card : ℝ) := by exact_mod_cast Nat.choose_pos (show b.val.card ≤ k by simpa using b.val.card_le_univ)
  have positive := (div_pos_iff_of_pos_right bin).mp ((mul_pos_iff_of_pos_right scalar).mp
    ((mul_pos_iff.mp pos).resolve_right (fun h => hν.not_gt h.1)).2)
  obtain ⟨z,hz,eq,_⟩ := G.open_chart_coordinate P E V hv href G.arc.midpoint_open (fiber _ G.arc.midpoint_open)
  have faces := P.sample_exposes_cell V hv G.arc.midpoint (Real.sqrt_pos.mpr (by positivity : 0<1+‖z‖^2)) eq hz parts rank hp
  change 0 < fiberEdgeWeight Eᗮ p.axis (fun j => exposedBody ((outerSlots C b.val).get j) (chartDirection V (p.point p.sampleTime)))
  simpa only [faces] using positive

end EdgeArc
end AFStability.Graph
