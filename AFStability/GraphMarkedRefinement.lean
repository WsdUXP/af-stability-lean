import AFStability.GraphMarkedRays
import AFStability.GraphMarkedCone
import AFStability.GraphFanCuts

/-! Simultaneous realization of a finite collection of marked spherical
arcs and directions in the normal fan of one simple polytope. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem MinorArc.sorted_marked_edges {u v : Dir n} (q : MinorArc u v) {R F : Body n}
    (hf : simple F) (ref : refines F R) (h0 : 0 ∈ R.carrier)
    (cone : normalsAt R 0 = twoCone u v) (mu : u ∈ facetNormals F) (mv : v ∈ facetNormals F) :
    ∃ c : SortedCuts (q.finite_facetTimes hf).toFinset q.length, ∀ i < c.count,
      IncidentPair F (q.point (c.cut i)) (q.point (c.cut (i+1))) := by
  let S := (q.finite_facetTimes hf).toFinset
  have mem (s : ℝ) : s ∈ S ↔ s ∈ q.facetTimes F := Set.Finite.mem_toFinset _
  have hz : 0 ∈ S := (mem _).mpr ⟨⟨le_rfl,q.positive.le⟩,q.point_zero.symm ▸ mu⟩
  have hl : q.length ∈ S := (mem _).mpr ⟨⟨q.positive.le,le_rfl⟩,q.point_last.symm ▸ mv⟩
  let c := (sortedCuts_exists S hz hl (fun t ht => ((mem _).mp ht).1)).some
  refine ⟨c,fun i hi => q.facet_gap_incident_of_normal_cone hf ref h0 cone
    ((mem _).mp (c.node i hi.le)) ((mem _).mp (c.node _ hi)) (c.strict i hi) ?_⟩
  exact fun t ht => c.gap i hi t ((mem _).mpr ht)

theorem marked_arc_refinement {ι β : Type*} [Fintype ι] [Fintype β]
    (C : ι → Body n) (poly : ∀ i, isPoly (C i)) (marks : Finset (Dir n))
    (u v : β → Dir n) (q : ∀ j, MinorArc (u j) (v j)) :
    ∃ (F : Body n) (hf : simple F), 0 ∈ interior F.carrier ∧ F ≤ ball n ∧
      (∀ i, refines F (C i)) ∧ (∀ w ∈ marks, w ∈ facetNormals F) ∧
      ∀ j, ∃ c : SortedCuts ((q j).finite_facetTimes hf).toFinset (q j).length,
        ∀ i < c.count, IncidentPair F ((q j).point (c.cut i)) ((q j).point (c.cut (i+1))) := by
  classical
  choose K hK h0 cone using fun j => polytope_for_twoCone (q j)
  let D : ι ⊕ β → Body n := Sum.elim C K
  let V := marks ∪ (Finset.univ.image u ∪ Finset.univ.image v)
  obtain ⟨F,hf,hz,ub,ref,verts⟩ := marked_refinement D
    (fun i => by cases i with | inl i => exact poly i | inr j => exact hK j) V
  refine ⟨F,hf,hz,ub,fun i => ref (.inl i),fun w hw => verts w (Finset.mem_union_left _ hw),fun j => ?_⟩
  exact (q j).sorted_marked_edges hf (ref (.inr j)) (h0 j) (cone j)
    (verts _ (by simp [V])) (verts _ (by simp [V]))

end AFStability.Graph
