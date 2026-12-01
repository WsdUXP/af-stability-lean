import AFStability.GraphFanCuts
import AFStability.GraphOffSkeleton

/-! The outgoing directions of the one-dimensional spherical skeleton at
a facet ray correspond precisely to its adjacent two-cones. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Filter Set
open scoped Topology
variable {n : ℕ}

def tangentRay (u : Dir n) (a : TangentDir u) (t : ℝ) : Dir n :=
  ⟨circle u.val a.val.val t,by
    simp only [Metric.mem_sphere,dist_zero_right]
    exact circle_norm _ _ (by simp) (by change ‖a.val‖ = 1; simp)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.val.property) _⟩

theorem tangentRay_zero (u : Dir n) (a : TangentDir u) : tangentRay u a 0 = u := by
  apply Subtype.ext; simp [tangentRay,circle]

theorem tangentRay_continuous (u : Dir n) (a : TangentDir u) : Continuous (tangentRay u a) := by
  apply Continuous.subtype_mk; unfold circle; fun_prop

private theorem inner_tangentRay (u : Dir n) (a : TangentDir u) (t : ℝ) :
    inner ℝ u.val (tangentRay u a t).val = Real.cos t := by
  have ha := Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.val.property
  simp [tangentRay,circle,inner_add_right,real_inner_smul_right,ha]

private theorem tangent_of_common (u : Dir n) (a b : TangentDir u) {s t : ℝ}
    (hs : s ∈ Ico 0 Real.pi) (ht : t ∈ Ioo 0 Real.pi) (eq : tangentRay u b s = tangentRay u a t) : b = a := by
  have hh := congrArg (fun w : Dir n => inner ℝ u.val w.val) eq
  change inner ℝ u.val (tangentRay u b s).val = inner ℝ u.val (tangentRay u a t).val at hh
  rw [inner_tangentRay,inner_tangentRay] at hh
  have st : s = t := by
    rw [← Real.arccos_cos hs.1 hs.2.le,← Real.arccos_cos ht.1.le ht.2.le,hh]
  subst s
  have h := congrArg Subtype.val eq
  change Real.cos t • u.val + Real.sin t • b.val.val =
    Real.cos t • u.val + Real.sin t • a.val.val at h
  have hp := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h' := congrArg (fun z : Space n => (Real.sin t)⁻¹ • z) (add_left_cancel h)
  exact Subtype.ext (Subtype.ext (by simpa only [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] using h'))

theorem twoCone_closed_of_incident {R : Body n} (hr : simple R) {p q : Dir n} (h : IncidentPair R p q) :
    IsClosed (twoCone p q) := by
  obtain ⟨low,high⟩ := h.inner_bounds hr
  let A := (minorArc_exists p q low high).some
  have eq : twoCone p q = A.point '' Icc 0 A.length := by
    ext z
    constructor
    · exact A.point_of_cone
    · rintro ⟨s,hs,rfl⟩; exact A.positive_combination s hs
  rw [eq]
  exact (isCompact_Icc.image (tangentRay_continuous p A.tangent)).isClosed

/-- It suffices that the small positive geodesic germ lies in the actual
skeleton. No area measure, combinatorial enumeration, or unproved
correspondence between cones and tangent directions is used. -/
theorem incident_of_skeleton_germ {R : Body n} (hr : simple R) (u : Dir n) (hu : u ∈ facetNormals R)
    (a : TangentDir u) (covered : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, onSkeleton R (tangentRay u a t)) :
    ∃ v, IncidentPair R u v ∧ ∃ q : MinorArc u v, q.tangent = a := by
  classical
  let ray := tangentRay u a
  have tr : Tendsto ray (𝓝 0) (𝓝 u) := by
    simpa only [ray,tangentRay_zero] using (tangentRay_continuous u a).tendsto 0
  have ffin := Polar.finite_facetNormals R hr.1 hr.2.1
  letI : Fintype (facetNormals R) := ffin.fintype
  have inc (p q : facetNormals R) : ∀ᶠ t in 𝓝 0, IncidentPair R p.val q.val →
      ray t ∈ twoCone p.val q.val → u ∈ twoCone p.val q.val := by
    by_cases h : IncidentPair R p.val q.val
    · by_cases hi : u ∈ twoCone p.val q.val
      · exact Eventually.of_forall fun _ _ _ => hi
      · have hc := twoCone_closed_of_incident hr h
        filter_upwards [tr (hc.isOpen_compl.mem_nhds hi)] with t ht
        exact fun _ ht' => False.elim (ht ht')
    · exact Eventually.of_forall fun _ H => False.elim (h H)
  have all := Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr (inc p)
  have off : ∀ᶠ t in 𝓝 0, ray t ∉ facetNormals R \ {u} :=
    tr ((show (facetNormals R \ {u}).Finite from ffin.diff).isClosed.isOpen_compl.mem_nhds (by simp))
  have pos : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, t ∈ Ioo 0 Real.pi :=
    pos.and ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,htcov,htoff,htinc⟩ := (small.and (covered.and
    ((off.filter_mono nhdsWithin_le_nhds).and (all.filter_mono nhdsWithin_le_nhds)))).exists
  have ne : ray t ≠ u := by
    intro eq
    have H := congrArg (fun w : Dir n => inner ℝ u.val w.val) eq
    change inner ℝ u.val (tangentRay u a t).val = inner ℝ u.val u.val at H
    rw [inner_tangentRay] at H
    have one : Real.cos t = 1 := by simpa using H
    have hzero := Real.arccos_cos ht.1.le ht.2.le
    rw [one,Real.arccos_one] at hzero
    exact ht.1.ne hzero
  rcases htcov with isFacet | ⟨p,q,hpq,hw⟩
  · exact False.elim (htoff ⟨isFacet,by simpa using ne⟩)
  · obtain ⟨hpne,x,hx,hp,hq⟩ := hpq
    have pair : IncidentPair R p q := ⟨hpne,x,hx,hp,hq⟩
    have base := htinc (⟨p,hp.2⟩ : facetNormals R) ⟨q,hq.2⟩ pair hw
    have orient {v : Dir n} (H : IncidentPair R u v) (hw : ray t ∈ twoCone u v) :
        ∃ v, IncidentPair R u v ∧ ∃ q : MinorArc u v, q.tangent = a := by
      obtain ⟨l,r⟩ := H.inner_bounds hr
      let q := (minorArc_exists u v l r).some
      obtain ⟨s,hs,eq⟩ := q.point_of_cone hw
      exact ⟨v,H,q,tangent_of_common u a q.tangent ⟨hs.1,hs.2.trans_lt q.short⟩ ht eq⟩
    rcases facets_in_twoCone hr pair base hu with h|h
    · subst p; exact orient pair hw
    · subst q; exact orient (incidentPair_symm pair) (twoCone_swap hw)

/-- Two edges leaving a facet with the same unit tangent coincide. -/
theorem neighbor_unique {R : Body n} (hr : simple R) {u v w : Dir n} (hv : IncidentPair R u v)
    (hw : IncidentPair R u w) (p : MinorArc u v) (q : MinorArc u w) (tangents : p.tangent = q.tangent) : v = w := by
  let t := min p.length q.length / 2
  have ht : 0 < t := half_pos (lt_min p.positive q.positive)
  have tp : t < p.length := (half_lt_self (lt_min p.positive q.positive)).trans_le (min_le_left _ _)
  have tq : t < q.length := (half_lt_self (lt_min p.positive q.positive)).trans_le (min_le_right _ _)
  have hn : p.point t ∈ openTwoCone u v := by
    have H := p.point_mem_open_subcone (l := 0) (r := p.length) le_rfl le_rfl p.positive ⟨ht.le,tp.le⟩
    simpa [p.point_zero,p.point_last] using H.mpr ⟨ht,tp⟩
  have eq : p.point t = q.point t := Subtype.ext (by change circle _ _ _ = circle _ _ _; rw [tangents])
  have hs := incidentPair_overlap hr hv hw hn (eq.symm ▸ q.positive_combination t ⟨ht.le,tq.le⟩)
  have H : v ∈ ({u,w} : Set _) := hs ▸ (by simp : v ∈ ({u,v} : Set _))
  exact (mem_insert_iff.mp H).resolve_left hv.1.symm

end AFStability.Graph
