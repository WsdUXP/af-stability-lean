import AFStability.GraphMarkedRefinement

/-! The two-cone of each marked arc is the finite union of the normal
two-cones of the adjacent facet pairs constructed on that arc. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

theorem SortedCuts.coversClosed {S : Finset ℝ} {L : ℝ} (c : SortedCuts S L)
    (pos : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∃ i : Fin c.count, t ∈ Icc (c.cut i.val) (c.cut (i.val+1)) := by
  classical
  have count : 0 < c.count := by
    by_contra! h
    have e : c.count=0 := by omega
    exact pos.ne (c.initial.symm.trans (e ▸ c.last))
  by_cases eq : t=L
  · have eqn : c.count-1+1=c.count := by omega
    refine ⟨⟨c.count-1,by omega⟩,?_⟩
    have peak : c.cut (c.count-1+1) = t := (congrArg c.cut eqn).trans (c.last.trans eq.symm)
    exact ⟨(c.strict (c.count-1) (by omega)).le.trans_eq peak,peak.symm.le⟩
  · have ex : ∃ j, j ≤ c.count ∧ t < c.cut j := ⟨c.count,le_rfl,c.last.symm ▸ lt_of_le_of_ne ht.2 eq⟩
    let j := Nat.find ex
    have hj : j ≤ c.count ∧ t < c.cut j := Nat.find_spec ex
    have jp : j ≠ 0 := fun h => (not_lt.mpr ht.1) (c.initial ▸ (h ▸ hj.2))
    have step : j-1+1=j := by omega
    have lo : c.cut (j-1) ≤ t := le_of_not_gt fun h => Nat.find_min ex (show j-1 < j by omega) ⟨by omega,h⟩
    exact ⟨⟨j-1,by omega⟩,lo,step.symm ▸ hj.2.le⟩

theorem MinorArc.cone_eq_sorted_union {u v : Dir n} (q : MinorArc u v) {S : Finset ℝ}
    (c : SortedCuts S q.length) (bounds : ∀ t ∈ S, t ∈ Icc 0 q.length) :
    twoCone u v = ⋃ i : Fin c.count, twoCone (q.point (c.cut i.val)) (q.point (c.cut (i.val+1))) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · intro hw
    obtain ⟨t,ht,rfl⟩ := q.point_of_cone hw
    obtain ⟨i,hi⟩ := c.coversClosed q.positive ht
    exact ⟨i,(q.point_mem_subcone (bounds _ (c.node i.val i.isLt.le)).1
      (bounds _ (c.node (i.val+1) i.isLt)).2 (c.strict _ i.isLt) ht).mpr hi⟩
  · rintro ⟨i,hi⟩
    let l := c.cut i.val
    let r := c.cut (i.val+1)
    have hl := (bounds _ (c.node i.val i.isLt.le)).1
    have hr := (bounds _ (c.node (i.val+1) i.isLt)).2
    let p := q.subArc hl hr (c.strict _ i.isLt)
    obtain ⟨t,ht,rfl⟩ := p.point_of_cone hi
    have hlen : t ≤ r-l := ht.2
    have hlow : 0 ≤ t := ht.1
    have hlt : 0 ≤ l := hl
    have hrt : r ≤ q.length := hr
    have eq : p.point t = q.point (t+l) := Subtype.ext (circle_shift _ _ _ _)
    rw [eq]
    exact q.positive_combination _ ⟨by linarith,by linarith⟩

end AFStability.Graph
