import AFStability.GraphArcClassification
import AFStability.GraphMarkedSupport
import AFStability.GraphEquatorEdgeCover

/-! A true transverse edge of the common fan of a full intrinsic body
cannot cross its equator. Its normalized projection therefore equals one
fixed support atom on the whole open edge. -/
noncomputable section
namespace AFStability.Graph.EdgeArc
open AFPart2.Geometry Set MeasureTheory
variable {n k : ℕ} {R : Body (k+2)} {i : FanEdge R} (G : EdgeArc R i)

theorem avoids_equator_of_full_slot (E : Submodule ℝ (Space (k+2))) (K : Body (k+2))
    (inside : K.carrier ⊆ E) (full : direction K = E) (ref : refines R K)
    {w : Dir (k+2)} (hw : w∈openTwoCone G.src G.dst) (off : w.val ∉ Eᗮ) :
    ∀ z ∈ openTwoCone G.src G.dst, z.val ∉ Eᗮ := by
  intro z hz equator
  obtain ⟨p,hp,hs,hd⟩ := G.supporting_point ref
  have eq : exposedBody K w = K := (SetLike.coe_injective ((face_open_twoCone hp hs hd hw).trans
    (face_open_twoCone hp hs hd hz).symm)).trans (exposedBody_of_orthogonal E K inside z equator)
  have incl : direction K ≤ (ℝ ∙ w.val)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have ax : x ∈ (exposedBody K w).carrier := by rw [eq]; exact hx
    have ay : y ∈ (exposedBody K w).carrier := by rw [eq]; exact hy
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact (inner_sub_left _ _ _).trans (sub_eq_zero.mpr (ax.2.trans ay.2.symm))
  rw [full] at incl
  exact off ((Submodule.mem_orthogonal E w.val).mpr (fun x hx =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl hx)))

theorem constant_fiber (D : Refs k) (b : MaxBlock D) (ξ : Area (k+2))
    (intrinsic : IsIntrinsicArea D b.val (blockSpace D b.val) ξ) (finite : (supp ξ).Finite)
    (hk : 0<k) (poly : ∀ j, isPoly (D j)) (simpleR : simple R) (ref : ∀ j, refines R (D j))
    (positive : 0<G.weight D) (away : ∀ w ∈ openTwoCone G.src G.dst, w.val ∉ (blockSpace D b.val)ᗮ) :
    ∃ v ∈ supp ξ, ∀ w ∈ openTwoCone G.src G.dst, w ∈ sphericalFiber (blockSpace D b.val) v := by
  classical
  letI : Fintype (FanEdge R) := (edgeSet_finite simpleR).fintype
  let family (j : FanEdge R) : EdgeArc R j := if h : i = j then h ▸ G else (orientFan R).edgeArc simpleR j
  have at_i : family i = G := by simp [family]
  let O := EdgeArc.orientation family
  let Q := O.edgeArc simpleR
  let B := EdgeArc.directions Q (fun j => (Q j).weight D)
  have ids (j : FanEdge R) : Q j = family j := by
    change EdgeArc.mk (family j).src (family j).dst (family j).incident (family j).endpoints (O.arc simpleR j) = family j
    rw [show O.arc simpleR j = (family j).arc from Subsingleton.elim _ _]
  have hQ : Q i = G := (ids i).trans at_i
  have actual := B.ball_area_eq D (actual_polyhedral_refinements D hk poly simpleR ref O) (PartI.exists_area D)
    (fun j => (Q j).weight_nonneg D ⟨0,hk⟩) (PartI.area D (ball _)) (PartI.area_spec _ _)
  have weight : 0 < B.weight i := by change 0<(Q i).weight D;rw [hQ];exact positive
  have len : B.len i = G.arc.length := congrArg (fun q : EdgeArc R i => q.arc.length) hQ
  have point (t : ℝ) : B.unitArc i t = G.arc.point t := congrArg (fun q : EdgeArc R i => q.arc.point t) hQ
  obtain ⟨v,hv,tag⟩ := B.same_atom_on_open_arc b intrinsic finite (ball _) actual i weight (fun s hs => by
    rw [point]
    exact away _ (G.arc.point_open s (len ▸ hs)))
  refine ⟨v,hv,fun w hw => ?_⟩
  obtain ⟨s,hs,rfl⟩ := G.arc.point_of_cone (G.arc.openCone_iff.mp hw).1
  have hi : s∈Ioo 0 G.arc.length := (G.arc.point_mem_open_subcone le_rfl le_rfl G.arc.positive hs).mp (by
    simpa only [G.arc.point_zero,G.arc.point_last] using hw)
  exact point s ▸ tag s (len.symm ▸ hi)

end AFStability.Graph.EdgeArc
