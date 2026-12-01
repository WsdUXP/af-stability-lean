import AFStability.GraphArcSubcone
import AFStability.GraphGlobalEdges
import AFStability.GraphSortedCuts
import AFStability.PatchSimplicity

/-! Sorting the actual fine facet normals on a coarse spherical edge produces
consecutive pairs that are genuine adjacent facets of the refining polytope. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {u v : Dir n}

theorem twoCone_swap {p q w : Dir n} (h : w ∈ twoCone p q) : w ∈ twoCone q p := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨b,hb,a,ha,e.trans (add_comm _ _)⟩

namespace MinorArc
variable (q : MinorArc u v)

theorem point_zero : q.point 0 = u := by apply Subtype.ext; simp [point,circle]
theorem point_last : q.point q.length = v := Subtype.ext q.endpoint.symm

def facetTimes (F : Body n) : Set ℝ := {s | s ∈ Icc 0 q.length ∧ q.point s ∈ facetNormals F}

theorem finite_facetTimes {F : Body n} (hf : simple F) : (q.facetTimes F).Finite := by
  apply Set.Finite.of_finite_image (f := q.point) _ (fun x hx y hy => q.point_injective hx.1 hy.1)
  exact (Polar.finite_facetNormals F hf.1 hf.2.1).subset (image_subset_iff.mpr (fun _ hx => hx.2))

theorem endpointFacets {R F : Body n} (hf : simple F) (ref : refines F R) (h : IncidentPair R u v) :
    0 ∈ q.facetTimes F ∧ q.length ∈ q.facetTimes F := by
  obtain ⟨_,x,hx,hu,hv⟩ := h
  have inc := Quantitative.facet_subset_of_refining_simple hf ref
  exact ⟨⟨⟨le_rfl,q.positive.le⟩,q.point_zero.symm ▸ inc hu.2⟩,
    ⟨⟨q.positive.le,le_rfl⟩,q.point_last.symm ▸ inc hv.2⟩⟩

theorem point_of_cone {w : Dir n} (hw : w ∈ twoCone u v) : ∃ t ∈ Icc 0 q.length, q.point t = w := by
  obtain ⟨s,hs,r,hr,hw⟩ := hw
  obtain ⟨t,⟨ht,e⟩,_⟩ := q.parameter_of_combination w hs hr hw
  exact ⟨t,ht,Subtype.ext e.symm⟩

private theorem ordered_gap {F : Body n} (hf : simple F) {a b l r : ℝ} (ha : a ∈ q.facetTimes F) (hb : b ∈ q.facetTimes F)
    (hl : l ∈ q.facetTimes F) (hr : r ∈ q.facetTimes F) (ab : a < b)
    (gap : ∀ t ∈ q.facetTimes F, a < t → t < b → False) (lr : l < r)
    (edge : IncidentPair F (q.point l) (q.point r))
    (mid : q.point ((a+b)/2) ∈ twoCone (q.point l) (q.point r)) :
    IncidentPair F (q.point a) (q.point b) := by
  let S := (q.finite_facetTimes hf).toFinset
  have Siff (s : ℝ) : s ∈ S ↔ s ∈ q.facetTimes F := Set.Finite.mem_toFinset _
  let m := (a+b)/2
  have ma : a < m := by dsimp [m]; linarith
  have mb : m < b := by dsimp [m]; linarith
  have hm : m ∈ Icc 0 q.length := ⟨ha.1.1.trans ma.le,mb.le.trans hb.1.2⟩
  have mm := (q.point_mem_subcone hl.1.1 hr.1.2 lr hm).mp mid
  have mnot : m ∉ q.facetTimes F := fun h => gap _ h ma mb
  have sm : l < m := lt_of_le_of_ne mm.1 (fun e => mnot (e ▸ hl))
  have ms : m < r := lt_of_le_of_ne mm.2 (fun e => mnot (e.symm ▸ hr))
  obtain ⟨leq,req⟩ := endpoints_of_gap (S := S) ((Siff _).mpr ha) ((Siff _).mpr hb) ((Siff _).mpr hl) ((Siff _).mpr hr)
    ab (fun t ht => gap t ((Siff _).mp ht)) sm ms (fun t ht h₁ h₂ => by
      have h := (Siff _).mp ht
      have hc := (q.point_mem_subcone hl.1.1 hr.1.2 lr h.1).mpr ⟨h₁,h₂⟩
      exact (facets_in_twoCone hf edge hc h.2).imp (q.point_injective h.1 hl.1) (q.point_injective h.1 hr.1))
  simpa only [leq,req] using edge

theorem facet_gap_incident_of_normal_cone {R F : Body n} (hF : simple F) (ref : refines F R) {y : Space n} (hy : y ∈ R.carrier) (cone : normalsAt R y = twoCone u v)
    {a b : ℝ} (ha : a ∈ q.facetTimes F) (hb : b ∈ q.facetTimes F) (ab : a < b)
    (gap : ∀ t ∈ q.facetTimes F, a < t → t < b → False) : IncidentPair F (q.point a) (q.point b) := by
  let m := (a+b)/2
  have ma : a < m := by dsimp [m]; linarith
  have mb : m < b := by dsimp [m]; linarith
  have hm : m ∈ Icc 0 q.length := ⟨ha.1.1.trans ma.le,mb.le.trans hb.1.2⟩
  have hcone : q.point m ∈ twoCone u v := q.positive_combination m hm
  obtain hf | ⟨p,z,edge,hp,hz,⟨s,hs,t,ht,rep⟩⟩ := fine_twoCone_cover_of_normal_cone hF ref hy cone hcone
  · exact (gap _ ⟨hm,hf⟩ ma mb).elim
  obtain ⟨l,hl,rfl⟩ := q.point_of_cone hp
  obtain ⟨r,hr,rfl⟩ := q.point_of_cone hz
  have ed := edge
  obtain ⟨_,x,_,pl,pr⟩ := ed
  have hₗ : l ∈ q.facetTimes F := ⟨hl,pl.2⟩
  have hᵣ : r ∈ q.facetTimes F := ⟨hr,pr.2⟩
  have mid : q.point m ∈ twoCone (q.point l) (q.point r) := ⟨s,hs.le,t,ht.le,rep⟩
  rcases lt_trichotomy l r with h|h|h
  · exact q.ordered_gap hF ha hb hₗ hᵣ ab gap h edge mid
  · exact (edge.1 (congrArg q.point h)).elim
  · exact q.ordered_gap hF ha hb hᵣ hₗ ab gap h (incidentPair_symm edge) (twoCone_swap mid)

theorem facet_gap_incident {R F : Body n} (hR : simple R) (hF : simple F) (ref : refines F R) (coarse : IncidentPair R u v)
    {a b : ℝ} (ha : a ∈ q.facetTimes F) (hb : b ∈ q.facetTimes F) (ab : a < b)
    (gap : ∀ t ∈ q.facetTimes F, a < t → t < b → False) : IncidentPair F (q.point a) (q.point b) := by
  obtain ⟨y,hy,hi⟩ := coarse.isolate hR
  exact q.facet_gap_incident_of_normal_cone hF ref hy (normal_eq_twoCone hR hy coarse.1 hi) ha hb ab gap

theorem sorted_fine_edges {R F : Body n} (hr : simple R) (hf : simple F) (ref : refines F R) (pair : IncidentPair R u v) :
    ∃ c : SortedCuts (q.finite_facetTimes hf).toFinset q.length, ∀ i < c.count, IncidentPair F (q.point (c.cut i)) (q.point (c.cut (i+1))) := by
  obtain ⟨hz,hl⟩ := q.endpointFacets hf ref pair
  let S := (q.finite_facetTimes hf).toFinset
  have mem (t : ℝ) : t ∈ S ↔ t ∈ q.facetTimes F := Set.Finite.mem_toFinset _
  let c := (sortedCuts_exists S ((mem _).mpr hz) ((mem _).mpr hl) (fun t ht => ((mem _).mp ht).1)).some
  refine ⟨c,fun i hi => q.facet_gap_incident hr hf ref pair ((mem _).mp (c.node i hi.le)) ((mem _).mp (c.node _ hi)) (c.strict i hi) ?_⟩
  exact fun t ht => c.gap i hi t ((mem _).mpr ht)

end MinorArc
end AFStability.Graph
