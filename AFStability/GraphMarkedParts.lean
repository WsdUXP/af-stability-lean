import AFStability.GraphMarkedCoverage
import AFStability.GraphOrientedSubdivision

/-! A subdivision of independently specified marked arcs by the actual
unoriented edges of a common simple fan. Relative disjointness makes the
assignment of a fine edge to its enclosing marked arc unique. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {ι : Type*} {u v : ι → Dir n} {F : Body n}

structure MarkedSubdivision (q : ∀ i, MinorArc (u i) (v i)) (hf : simple F) where
  cuts : ∀ i, SortedCuts (((q i).finite_facetTimes hf).toFinset) (q i).length
  adjacent : ∀ i j, j < (cuts i).count →
    IncidentPair F ((q i).point ((cuts i).cut j)) ((q i).point ((cuts i).cut (j+1)))

theorem ordered_or_reversed_of_pairset {α : Type*} [DecidableEq α] {a b c d : α} (ne : a ≠ b)
    (eq : ({a,b} : Finset α) = {c,d}) : a=c ∧ b=d ∨ a=d ∧ b=c := by
  have ha : a=c ∨ a=d := by simpa using (show a∈({c,d}:Finset α) by rw [←eq];simp)
  have hb : b=c ∨ b=d := by simpa using (show b∈({c,d}:Finset α) by rw [←eq];simp)
  rcases ha with h|h <;> rcases hb with g|g
  · exact (ne (h.trans g.symm)).elim
  · exact Or.inl ⟨h,g⟩
  · exact Or.inr ⟨h,g⟩
  · exact (ne (h.trans g.symm)).elim

namespace MarkedSubdivision
variable {q : ∀ i, MinorArc (u i) (v i)} {hf : simple F} (S : MarkedSubdivision q hf)
abbrev Parts := (i : ι) × Fin (S.cuts i).count
def start (p : S.Parts) := (q p.1).point ((S.cuts p.1).cut p.2.val)
def finish (p : S.Parts) := (q p.1).point ((S.cuts p.1).cut (p.2.val+1))
def part (p : S.Parts) : FanEdge F :=
  ⟨{S.start p,S.finish p},S.start p,S.finish p,S.adjacent p.1 p.2.val p.2.isLt,rfl⟩

theorem node_bounds (i : ι) (j : ℕ) (hj : j ≤ (S.cuts i).count) :
    (S.cuts i).cut j ∈ Icc 0 (q i).length :=
  (show (S.cuts i).cut j ∈ (q i).facetTimes F from (Set.Finite.mem_toFinset _).mp ((S.cuts i).node j hj)).1

def pieceArc (p : S.Parts) : EdgeArc F (S.part p) :=
  ⟨S.start p,S.finish p,S.adjacent p.1 p.2.val p.2.isLt,rfl,
    (q p.1).subArc (S.node_bounds _ _ p.2.isLt.le).1 (S.node_bounds _ _ p.2.isLt).2
      ((S.cuts p.1).strict p.2.val p.2.isLt)⟩

theorem open_contained (p : S.Parts) : openTwoCone (S.start p) (S.finish p) ⊆ openTwoCone (u p.1) (v p.1) := by
  intro w hw
  let a := q p.1
  let l := (S.cuts p.1).cut p.2.val
  let r := (S.cuts p.1).cut (p.2.val+1)
  have hl := S.node_bounds _ _ p.2.isLt.le
  have hr := S.node_bounds _ _ p.2.isLt
  have hclosed := ((S.pieceArc p).arc.openCone_iff.mp hw).1
  have comp := twoCone_trans (a.positive_combination l hl) (a.positive_combination r hr) hclosed
  obtain ⟨t,ht,rfl⟩ := a.point_of_cone comp
  have gap := (a.point_mem_open_subcone hl.1 hr.2 ((S.cuts p.1).strict _ p.2.isLt) ht).mp hw
  simpa only [a.point_zero,a.point_last] using
    (a.point_mem_open_subcone le_rfl le_rfl a.positive ht).mpr ⟨hl.1.trans_lt gap.1,gap.2.trans_le hr.2⟩

/-- Distinct great-circle planes may meet at an isolated direction.
Only an overlap of two distinct interior points forces equal arc labels. -/
def DistinctArcInteriors (u v : ι → Dir n) : Prop :=
  ∀ i j x y, x≠y → x ∈ openTwoCone (u i) (v i) → y ∈ openTwoCone (u i) (v i) →
    x ∈ openTwoCone (u j) (v j) → y ∈ openTwoCone (u j) (v j) → i=j

private theorem owner (sep : DistinctArcInteriors u v) {p r : S.Parts} (eq : S.part p=S.part r) : p.1=r.1 := by
  let a := (S.pieceArc p).arc
  let l := a.length/3
  let h := 2*a.length/3
  have pos := a.positive
  have il : l ∈ Ioo 0 a.length := by dsimp [l]; constructor <;> linarith
  have ih : h ∈ Ioo 0 a.length := by dsimp [h]; constructor <;> linarith
  have ne : a.point l≠a.point h := by
    intro e
    have eq := a.point_injective ⟨il.1.le,il.2.le⟩ ⟨ih.1.le,ih.2.le⟩ e
    dsimp [l,h] at eq
    linarith
  have same : (S.start p=S.start r ∧ S.finish p=S.finish r) ∨ (S.start p=S.finish r ∧ S.finish p=S.start r) :=
    ordered_or_reversed_of_pairset (S.pieceArc p).incident.1 (congrArg Subtype.val eq)
  have both {t : ℝ} (ht : t ∈ Ioo 0 a.length) :
      a.point t ∈ openTwoCone (u p.1) (v p.1) ∧ a.point t ∈ openTwoCone (u r.1) (v r.1) := by
    have mid : a.point t ∈ openTwoCone (S.start p) (S.finish p) := by
      simpa only [a.point_zero,a.point_last] using
        (a.point_mem_open_subcone le_rfl le_rfl pos ⟨ht.1.le,ht.2.le⟩).mpr ht
    refine ⟨S.open_contained p mid,S.open_contained r ?_⟩
    rcases same with ⟨f,g⟩|⟨f,g⟩
    · exact f ▸ g ▸ mid
    · obtain ⟨s,hs,t,ht,e⟩ := mid
      exact ⟨t,ht,s,hs,by simpa only [f,g,add_comm] using e⟩
  exact sep _ _ _ _ ne (both il).1 (both ih).1 (both il).2 (both ih).2

private theorem localInjective (e : ι) (i j : Fin (S.cuts e).count)
    (eq : S.part ⟨e,i⟩=S.part ⟨e,j⟩) : i=j := by
  let c := S.cuts e
  let a := q e
  let f (z : ℕ) := a.point (c.cut z)
  have inj (s t : ℕ) (hs : s ≤ c.count) (ht : t ≤ c.count) (h : f s=f t) : s=t :=
    c.indexInjective hs ht (a.point_injective (S.node_bounds _ _ hs) (S.node_bounds _ _ ht) h)
  have he : ({f i.val,f (i.val+1)} : Finset _) = {f j.val,f (j.val+1)} := congrArg Subtype.val eq
  rcases ordered_or_reversed_of_pairset (S.pieceArc ⟨e,i⟩).incident.1 he with ⟨h,_⟩|⟨h,g⟩
  · exact Fin.ext (inj _ _ i.isLt.le j.isLt.le h)
  · have := inj _ _ i.isLt.le j.isLt h
    have := inj _ _ i.isLt j.isLt.le g
    omega

theorem part_injective (sep : DistinctArcInteriors u v) :
    Function.Injective S.part := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have ef : e=f := S.owner sep h
  subst f
  exact congrArg (Sigma.mk e) (S.localInjective e i j h)

theorem covered_mem_range (e : FanEdge F) (A : EdgeArc F e) {w : Dir n}
    (inside : w ∈ openTwoCone A.src A.dst) {i : ι} (coarse : w ∈ twoCone (u i) (v i)) :
    e ∈ Set.range S.part := by
  have union := (q i).cone_eq_sorted_union (S.cuts i) (fun _ ht => ((Set.Finite.mem_toFinset _).mp ht).1)
  rw [union,Set.mem_iUnion] at coarse
  obtain ⟨j,hj⟩ := coarse
  let p : S.Parts := ⟨i,j⟩
  have eq := incidentPair_overlap hf A.incident (S.pieceArc p).incident inside hj
  refine ⟨p,Subtype.ext ?_⟩
  rw [A.endpoints]
  exact Finset.coe_injective (by simpa [part,pieceArc] using eq.symm)

end MarkedSubdivision
end AFStability.Graph
