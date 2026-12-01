import AFStability.GraphRealizedRefinement
import AFStability.GraphMeasuredArcs

/-! The spherical mixed-area density and the full bilinear Dirichlet
formula for an arbitrary polytopal tuple in dimensions at least three. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory
variable {k : ℕ}

structure PolytopalArcFormula (D : Refs k) where
  edges : Type
  finite : Fintype edges
  arcs : Directions (k+2) edges
  nonnegative : ∀ i, 0 ≤ arcs.weight i
  area : (PartI.area D (ball _) : Measure (Dir (k+2))) = arcs.arcMeasure
  mixed : ∀ f g : Virtual (k+2), (k+1:ℝ)*((k+2:ℝ)*form D f g) = ∑ e, arcs.weight e *
    (let z := fun t => homogeneousEval f (arcs.arc e t)
     let y := fun t => homogeneousEval g (arcs.arc e t)
     ∫ t in (0:ℝ)..arcs.len e, z t * y t - deriv z t * deriv y t)

theorem polytopal_arc_formula (D : Refs k) (hk : 0 < k) (hp : ∀ i, isPoly (D i)) :
    Nonempty (PolytopalArcFormula D) := by
  obtain ⟨R,hr,_,_,ref⟩ := Quantitative.finiteRefinement (regular_refinements _) D hp
  letI : Fintype (FanEdge R) := (edgeSet_finite hr).fintype
  let O := orientFan R
  let A := EdgeArc.directions (O.edgeArc hr) (fun e => (O.edgeArc hr e).weight D)
  have realised : A.PolyhedralRefinements D := actual_polyhedral_refinements D hk hp hr ref O
  have pos (i) : 0 ≤ A.weight i := (O.edgeArc hr i).weight_nonneg D ⟨0,hk⟩
  exact ⟨⟨FanEdge R,inferInstance,A,pos,A.ball_area_eq D realised (PartI.exists_area D) pos _ (PartI.area_spec _ _),
    fun f g => A.mixedVolume_pairing D realised (PartI.exists_area D) f g⟩⟩

end AFStability.Graph
