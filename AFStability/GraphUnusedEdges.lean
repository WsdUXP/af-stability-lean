import AFStability.GraphFanSubdivision
import AFStability.GraphOffSkeleton
import AFStability.GraphVanishing

/-! Any unused fine edge is outside the coarse skeleton in its relative
interior. Its actual projected mixed-face volume vanishes. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {R F : Body n} {O : FanOrientation R} {hr : simple R} {hf : simple F}
namespace FanSubdivision
variable (S : FanSubdivision O hr hf)

theorem unused_off {e : FanEdge F} (unused : e ∉ Set.range S.part) (p q : Dir n)
    (edge : IncidentPair F p q) (ends : e.val = {p,q}) (arc : MinorArc p q)
    {w : Dir n} (hw : w ∈ openTwoCone p q) (ref : refines F R) : ¬ onSkeleton R w := by
  classical
  have data := arc.openCone_iff.mp hw
  have notFine : w ∉ facetNormals F := fun h =>
    (facets_in_twoCone hf edge data.1 h).elim data.2.1 data.2.2
  rintro (fac | ⟨u,v,hpair,wuv⟩)
  · exact notFine (Quantitative.facet_subset_of_refining_simple hf ref fac)
  let a : FanEdge R := ⟨{u,v},u,v,hpair,rfl⟩
  let c := S.cuts a
  let path := O.arc hr a
  have rel : ({u,v} : Finset _) = {O.src a,O.dst a} := O.endpoints a
  have wc : w ∈ twoCone (O.src a) (O.dst a) := twoCone_eq_of_pairset hpair.1 rel ▸ wuv
  obtain ⟨t,ht,pt⟩ := path.point_of_cone wc
  have notNode : t ∉ (path.finite_facetTimes hf).toFinset := by
    intro mem
    have h := ((Set.Finite.mem_toFinset _).mp mem).2
    exact notFine (pt ▸ h)
  obtain ⟨i,lo,up⟩ := c.covers ht notNode
  let j : S.Parts := ⟨a,i⟩
  have inside : w ∈ twoCone (S.start j) (S.finish j) := by
    rw [←pt]
    exact (path.point_mem_subcone (S.node_bounds a i.val i.isLt.le).1 (S.node_bounds a (i.val+1) i.isLt).2
      (c.strict i.val i.isLt) ht).mpr ⟨lo.le,up.le⟩
  have eq := incidentPair_overlap hf edge (S.adjacent a i.val i.isLt) hw inside
  apply unused
  refine ⟨j,Subtype.ext ?_⟩
  rw [ends]
  ext d
  change d ∈ ({S.start j,S.finish j} : Finset _) ↔ d ∈ ({p,q} : Finset _)
  simpa only [Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] using Set.ext_iff.mp eq.symm d

end FanSubdivision

/-- The extra-edge zero clause for genuine mixed faces of the reference
bodies, evaluated at any interior direction of the extra edge. -/
theorem unused_projectedEdgeVolume_zero {k : ℕ} {R F : Body (k+2)} {O : FanOrientation R}
    {hr : simple R} {hf : simple F} (S : FanSubdivision O hr hf) (D : Refs k) (hD : ∀ i, refines R (D i))
    (ref : refines F R) {e : FanEdge F} (unused : e ∉ Set.range S.part) (p q : Dir (k+2))
    (edge : IncidentPair F p q) (ends : e.val = {p,q}) (arc : MinorArc p q) {w : Dir (k+2)}
    (hw : w ∈ openTwoCone p q) (P : Submodule ℝ (Space (k+2))) (rank : Module.finrank ℝ P = 2) :
    projectedEdgeVolume P (fun i => exposedBody (D i) w) = 0 := by
  obtain ⟨N,hn,faces⟩ := off_skeleton_normal_span hr (S.unused_off unused p q edge ends arc hw ref)
  exact projectedEdgeVolume_zero_of_three_normals P rank _ N hn (fun i => faces (D i) (hD i))

end AFStability.Graph
