import AFStability.GraphRefinedCones
import AFStability.GraphMinorArc

/-! Finite unoriented edges of the actual simple fan and disjointness of
their relative interiors. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem twoCone_trans {u v p q w : Dir n} (hp : p ∈ twoCone u v) (hq : q ∈ twoCone u v)
    (hw : w ∈ twoCone p q) : w ∈ twoCone u v := by
  obtain ⟨a,ha,b,hb,hp⟩ := hp
  obtain ⟨c,hc,d,hd,hq⟩ := hq
  obtain ⟨s,hs,t,ht,hw⟩ := hw
  refine ⟨s*a+t*c,by positivity,s*b+t*d,by positivity,?_⟩
  rw [hw,hp,hq,smul_add,smul_add,add_smul,add_smul,smul_smul,smul_smul,smul_smul,smul_smul]
  abel

theorem IncidentPair.inner_bounds {R : Body n} (hr : simple R) {u v : Dir n} (h : IncidentPair R u v) :
    -1 < inner ℝ u.val v.val ∧ inner ℝ u.val v.val < 1 := by
  classical
  obtain ⟨ne,x,hx,hu,hv⟩ := h
  let H := facetHalfspacesOfFullPolytope R hr.1 hr.2.1
  obtain ⟨d,hd⟩ := interpolate_independent_vectors _ (simple_incident_independent H hr x hx)
    (fun z : incident R x => if z.val = u then (0 : ℝ) else 1)
  have U : inner ℝ d u.val = 0 := by simpa using hd ⟨u,hu⟩
  have V : inner ℝ d v.val = 1 := by simpa [ne.symm] using hd ⟨v,hv⟩
  have hp : u.val+v.val ≠ 0 := by
    intro he
    have := congrArg (fun z => inner ℝ d z) he
    simp [inner_add_right,U,V] at this
  have hn : u.val-v.val ≠ 0 := sub_ne_zero.mpr (fun e => ne (Subtype.ext e))
  have p := norm_add_sq_real u.val v.val
  have m := norm_sub_sq_real u.val v.val
  have un : ‖u.val‖ = 1 := by simp
  have vn : ‖v.val‖ = 1 := by simp
  constructor <;> nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hp),sq_pos_of_pos (norm_pos_iff.mpr hn)]

theorem incidentPair_overlap {R : Body n} (hs : simple R) {u v p q w : Dir n}
    (huv : IncidentPair R u v) (hpq : IncidentPair R p q)
    (hw : w ∈ openTwoCone u v) (hw' : w ∈ twoCone p q) : ({u,v} : Set _) = {p,q} := by
  obtain ⟨x,hx,xi⟩ := huv.isolate hs
  obtain ⟨y,hy,yi⟩ := hpq.isolate hs
  have yu : u ∈ incident R x := xi ▸ mem_insert _ _
  have yv : v ∈ incident R x := xi ▸ mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨a,ha,b,hb,e⟩ := hw
  have ux : w ∈ normalsAt R x := twoCone_normal hx yu.1 yv.1 ⟨a,ha.le,b,hb.le,e⟩
  have uy : w ∈ normalsAt R y := (normal_eq_twoCone hs hy hpq.1 yi).symm ▸ hw'
  have eq (z : Space n) : linearFn z w = a*linearFn z u + b*linearFn z v := by
    simp [linearFn,e,inner_add_right,real_inner_smul_right]
  have sum := (show linearFn x w = supportFn R w from ux).trans (Eq.symm uy)
  rw [eq,eq,show linearFn x u = supportFn R u from yu.1,show linearFn x v = supportFn R v from yv.1] at sum
  have du : 0 ≤ supportFn R u - linearFn y u := sub_nonneg.mpr (inner_le_supportFn R u hy)
  have dv : 0 ≤ supportFn R v - linearFn y v := sub_nonneg.mpr (inner_le_supportFn R v hy)
  have uz : linearFn y u = supportFn R u := by
    by_contra he
    have dp : 0 < supportFn R u - linearFn y u := lt_of_le_of_ne du (Ne.symm (sub_ne_zero.mpr (Ne.symm he)))
    nlinarith [mul_pos ha dp,mul_nonneg hb.le dv]
  have vz : linearFn y v = supportFn R v := by nlinarith
  have member (s : Dir n) (hy' : s ∈ incident R y) : s = p ∨ s = q := by
    simpa only [yi,mem_insert_iff,mem_singleton_iff] using hy'
  obtain h|h := member u ⟨uz,yu.2⟩ <;> obtain e'|e' := member v ⟨vz,yv.2⟩
  · exact (huv.1 (h.trans e'.symm)).elim
  · rw [h,e']
  · rw [h,e',pair_comm]
  · exact (huv.1 (h.trans e'.symm)).elim

def edgeSet (R : Body n) : Set (Finset (Dir n)) := {e | ∃ u v : Dir n, IncidentPair R u v ∧ e = {u,v}}
abbrev FanEdge (R : Body n) := ↥(edgeSet R)

theorem edgeSet_finite {R : Body n} (hr : simple R) : (edgeSet R).Finite := by
  classical
  let H := facetHalfspacesOfFullPolytope R hr.1 hr.2.1
  apply H.rays.powerset.finite_toSet.subset
  rintro e ⟨u,v,⟨_,x,hx,hu,hv⟩,rfl⟩
  apply Finset.mem_powerset.mpr
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with e | e
  · subst t
    exact show u ∈ (H.rays : Set (Dir n)) from H.facets.symm ▸ hu.2
  · subst t
    exact show v ∈ (H.rays : Set (Dir n)) from H.facets.symm ▸ hv.2

end AFStability.Graph
