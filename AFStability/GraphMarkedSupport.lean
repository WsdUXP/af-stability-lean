import AFStability.GraphRealizedRefinement
import AFStability.GraphArcSupport

/-! Any orientation of an actual fine edge of positive true weight places
its relative midpoint in the ordinary mixed area support with a ball slot. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k : ℕ} {F : Body (k+2)}

theorem positive_fine_midpoint_in_support (D : Refs k) (hk : 0<k) (poly : ∀ i, isPoly (D i))
    (hf : simple F) (ref : ∀ i, refines F (D i)) (P : ∀ e : FanEdge F, EdgeArc F e)
    (e : FanEdge F) (pos : 0 < (P e).weight D) :
    (P e).arc.midpoint ∈ supp (PartI.area D (ball _)) := by
  classical
  letI : Fintype (FanEdge F) := (edgeSet_finite hf).fintype
  let O := EdgeArc.orientation P
  let Q := O.edgeArc hf
  let B := EdgeArc.directions Q (fun e => (Q e).weight D)
  have he (f : FanEdge F) : Q f = P f := by
    change EdgeArc.mk (P f).src (P f).dst (P f).incident (P f).endpoints (O.arc hf f) = P f
    rw [show O.arc hf f = (P f).arc from Subsingleton.elim _ _]
  have actual := B.ball_area_eq D (actual_polyhedral_refinements D hk poly hf ref O) (PartI.exists_area D)
    (fun f => (Q f).weight_nonneg D ⟨0,hk⟩) (PartI.area D (ball _)) (PartI.area_spec _ _)
  have bp : 0<B.weight e := by change 0<(Q e).weight D;rw [he];exact pos
  have node := B.positive_arc_supported e bp (B.len e/2) ⟨(half_pos (B.lengthPos e)).le,(half_lt_self (B.lengthPos e)).le⟩
  change (Q e).arc.midpoint ∈ B.arcMeasure.support at node
  change (P e).arc.midpoint ∈ ((PartI.area D (ball _) : Measure _).support)
  rwa [←he e,actual]

end AFStability.Graph
