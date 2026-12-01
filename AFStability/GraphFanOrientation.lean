import AFStability.GraphGlobalEdges

/-! Orienting the finite edges before subdivision. Each orientation has
actual facet-ray endpoints and an associated shorter great-circle arc. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

structure FanOrientation (R : Body n) where
  src : FanEdge R → Dir n
  dst : FanEdge R → Dir n
  incident : ∀ e, IncidentPair R (src e) (dst e)
  endpoints : ∀ e, e.val = {src e,dst e}

def orientFan (R : Body n) : FanOrientation R := by
  classical
  choose s t hp he using fun e : FanEdge R => e.property
  exact ⟨s,t,hp,he⟩

namespace FanOrientation
variable {R : Body n} (O : FanOrientation R)

def arc (hr : simple R) (e : FanEdge R) : MinorArc (O.src e) (O.dst e) :=
  let h := (O.incident e).inner_bounds hr
  (minorArc_exists _ _ h.1 h.2).some

theorem facet_src (e : FanEdge R) : O.src e ∈ facetNormals R := by
  obtain ⟨_,x,hx,h,_⟩ := O.incident e
  exact h.2
theorem facet_dst (e : FanEdge R) : O.dst e ∈ facetNormals R := by
  obtain ⟨_,x,hx,_,h⟩ := O.incident e
  exact h.2

end FanOrientation
end AFStability.Graph
