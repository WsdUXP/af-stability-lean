import AFStability.GraphFanSubdivision
import AFStability.GraphRefinement

/-! Orient fine edges along their coarse edge, with the exact shifted
great circle on every real parameter. Unused edges can be oriented freely. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {R F : Body n}

structure EdgeArc (R : Body n) (e : FanEdge R) where
  src : Dir n
  dst : Dir n
  incident : IncidentPair R src dst
  endpoints : e.val = {src,dst}
  arc : MinorArc src dst

def FanOrientation.edgeArc (O : FanOrientation R) (hr : simple R) (e : FanEdge R) : EdgeArc R e :=
  ⟨O.src e,O.dst e,O.incident e,O.endpoints e,O.arc hr e⟩

namespace EdgeArc

def orientation (A : ∀ e : FanEdge R, EdgeArc R e) : FanOrientation R :=
  ⟨fun e => (A e).src,fun e => (A e).dst,fun e => (A e).incident,fun e => (A e).endpoints⟩

def directions (A : ∀ e : FanEdge R, EdgeArc R e) (w : FanEdge R → ℝ) : Directions n (FanEdge R) where
  start e := (A e).src.val
  tangent e := (A e).arc.tangent.val.val
  unitStart _ := by simp
  unitTangent e := (A e).arc.tangent_norm
  orthogonal e := (A e).arc.tangent_ortho
  len e := (A e).arc.length
  lengthPos e := (A e).arc.positive
  weight := w

end EdgeArc
namespace FanSubdivision
variable {O : FanOrientation R} {hr : simple R} {hf : simple F} (S : FanSubdivision O hr hf)

def pieceArc (p : S.Parts) : EdgeArc F (S.part p) :=
  ⟨S.start p,S.finish p,S.adjacent p.1 p.2.val p.2.isLt,rfl,
    (O.arc hr p.1).subArc (S.node_bounds _ _ p.2.isLt.le).1 (S.node_bounds _ _ p.2.isLt).2
      ((S.cuts p.1).strict p.2.val p.2.isLt)⟩

theorem extend_injective {I T : Type*} (f : I ↪ T) (D : T → Type*) (v : ∀ i, D (f i)) (fallback : ∀ t, D t) :
    ∃ G : ∀ t, D t, ∀ i, G (f i) = v i := by
  classical
  have exist (t : T) : ∃ a : D t, ∀ (i : I) (h : f i=t), h ▸ v i = a := by
    by_cases h : ∃ i, f i=t
    · obtain ⟨i,rfl⟩ := h
      refine ⟨v i,fun j eq => ?_⟩
      obtain rfl := f.injective eq
      rfl
    · exact ⟨fallback t,fun i eq => (h ⟨i,eq⟩).elim⟩
  choose G hG using exist
  exact ⟨G,fun i => (hG _ i rfl).symm⟩

theorem orient_fine : ∃ A : ∀ e : FanEdge F, EdgeArc F e, ∀ p, A (S.part p) = S.pieceArc p :=
  extend_injective S.embedding _ S.pieceArc ((orientFan F).edgeArc hf)

def refines_directions (A : ∀ e : FanEdge F, EdgeArc F e) (spec : ∀ p, A (S.part p) = S.pieceArc p)
    (w : FanEdge R → ℝ) (w' : FanEdge F → ℝ) (same : ∀ p, w' (S.part p) = w p.1)
    (zero : ∀ t, t ∉ Set.range S.part → w' t=0) :
    (EdgeArc.directions (O.edgeArc hr) w).Refines (EdgeArc.directions A w') := by
  refine ⟨fun e => (S.cuts e).count,fun e => (S.cuts e).cut,fun e => (S.cuts e).initial,fun e => (S.cuts e).last,
    S.embedding,zero,fun e i => same ⟨e,i⟩,?_,?_⟩
  · intro e i
    change (A (S.part ⟨e,i⟩)).arc.length = _
    rw [spec]
    rfl
  · intro e i s
    let j : S.Parts := ⟨e,i⟩
    change circle (A (S.part j)).src.val (A (S.part j)).arc.tangent.val.val s = _
    rw [spec]
    exact circle_shift _ _ _ _

end FanSubdivision
end AFStability.Graph
