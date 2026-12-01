import AFStability.GraphVertexIncidence

/-! Connectedness of the finite-vertex graph of an embedded chart network. -/
noncomputable section
namespace AFStability.Graph.ChartNetwork
open AFPart2.Geometry Set
variable {n : ℕ} {V S R : Type*} (G : ChartNetwork n V S R)

def straight : S ⊕ R → StraightPiece n
  | .inl s => .segment (G.pos (G.start (.inl s))) (G.line (.inl s)).axis (G.hi s - G.lo (.inl s))
      (sub_nonneg.mpr (G.ordered s))
  | .inr r => .ray (G.pos (G.start (.inr r))) (G.line (.inr r)).axis

def touches : S ⊕ R → V → Prop
  | .inl s, j => j = G.start (.inl s) ∨ j = G.finish s
  | .inr r, j => j = G.start (.inr r)

def vertices : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ e, G.touches e i ∧ G.touches e j
  symm _ _ h := ⟨h.1.symm,h.2.imp (fun _ hx => ⟨hx.2,hx.1⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem touches_start (e : S ⊕ R) : G.touches e (G.start e) := by cases e <;> simp [touches]

theorem reaches_of_touches {e : S ⊕ R} {i j : V} (hi : G.touches e i) (hj : G.touches e j) :
    G.vertices.Reachable i j := by
  by_cases he : i = j
  · exact he ▸ SimpleGraph.Reachable.refl _
  exact SimpleGraph.Adj.reachable (G:=G.vertices) ⟨he,e,hi,hj⟩

theorem touches_of_end {e : S ⊕ R} {p : Space n} (hp : p ∈ (G.straight e).ends) :
    ∃ j, G.touches e j ∧ G.pos j = p := by
  cases e with
  | inr r =>
    change p ∈ {G.pos (G.start (.inr r))} at hp
    exact ⟨_,rfl,(mem_singleton_iff.mp hp).symm⟩
  | inl s =>
    change p ∈ {G.pos (G.start (.inl s)),G.pos (G.start (.inl s)) + (G.hi s - G.lo (.inl s)) • (G.line (.inl s)).axis} at hp
    rcases hp with he | he
    · exact ⟨_,Or.inl rfl,he.symm⟩
    · have hpos : G.pos (G.start (.inl s)) + (G.hi s - G.lo (.inl s)) • (G.line (.inl s)).axis = G.pos (G.finish s) := by
        rw [← G.initial (.inl s),← G.final s]; unfold ChartLine.point; module
      exact ⟨_,Or.inr rfl,hpos.symm.trans (mem_singleton_iff.mp he).symm⟩

/-- A common finite endpoint at every meeting of pieces transfers
connectivity to the graph on actual finite vertices. -/
theorem connected_vertices_of_common (injective : Function.Injective G.pos)
    (covered : ∀ j, ∃ e, G.touches e j)
    (common : ∀ e f, ((G.straight e).carrier ∩ (G.straight f).carrier).Nonempty →
      ∃ p, p ∈ (G.straight e).ends ∧ p ∈ (G.straight f).ends)
    (connected : (pieceGraph G.straight).Connected) : G.vertices.Connected := by
  haveI : Nonempty V := Nonempty.map G.start connected.nonempty
  have step {e f} (h : (pieceGraph G.straight).Adj e f) : G.vertices.Reachable (G.start e) (G.start f) := by
    obtain ⟨p,he,hf⟩ := common e f h.2
    obtain ⟨i,hi,hip⟩ := G.touches_of_end he
    obtain ⟨j,hj,hjp⟩ := G.touches_of_end hf
    have eq := injective (hip.trans hjp.symm)
    exact (G.reaches_of_touches (G.touches_start e) hi).trans (eq ▸ G.reaches_of_touches hj (G.touches_start f))
  refine ⟨?_⟩
  intro j l
  obtain ⟨e,he⟩ := covered j
  obtain ⟨f,hf⟩ := covered l
  have chain : G.vertices.Reachable (G.start e) (G.start f) := by
    obtain ⟨w⟩ := connected.preconnected e f
    clear he hf
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (step h).trans ih
  exact ((G.reaches_of_touches he (G.touches_start e)).trans chain).trans (G.reaches_of_touches (G.touches_start f) hf)

/-- Straight cells meeting face-to-face have a common finite endpoint. -/
theorem connected_vertices (injective : Function.Injective G.pos)
    (covered : ∀ j, ∃ e, G.touches e j)
    (face : ∀ e f, IsExtreme ℝ (G.straight e).carrier ((G.straight e).carrier ∩ (G.straight f).carrier))
    (connected : (pieceGraph G.straight).Connected) : G.vertices.Connected := by
  have unit (e) : ‖(G.straight e).axis‖ = 1 := by cases e <;> exact ChartLine.unit _
  apply G.connected_vertices_of_common injective covered _ connected
  intro e f meet
  exact StraightPiece.common_endpoint (unit e) (unit f) meet (face e f) (by rw [inter_comm];exact face f e)

end AFStability.Graph.ChartNetwork
