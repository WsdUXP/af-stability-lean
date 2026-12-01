import AFStability.GraphFanCuts
import AFStability.GraphFanOrientation
import AFStability.GraphCutCoverage

/-! Each ordered subinterval of every coarse edge determines a different
actual fine edge. This is the global injection of the subdivision. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {R F : Body n}

structure FanSubdivision (O : FanOrientation R) (hr : simple R) (hf : simple F) where
  cuts : ∀ e, SortedCuts (((O.arc hr e).finite_facetTimes hf).toFinset) (O.arc hr e).length
  adjacent : ∀ e i, i < (cuts e).count → IncidentPair F ((O.arc hr e).point ((cuts e).cut i)) ((O.arc hr e).point ((cuts e).cut (i+1)))

def subdivideFan (O : FanOrientation R) (hr : simple R) (hf : simple F) (ref : refines F R) : FanSubdivision O hr hf := by
  choose c hc using fun e => (O.arc hr e).sorted_fine_edges hr hf ref (O.incident e)
  exact ⟨c,hc⟩

theorem twoCone_eq_of_pairset {p q z t : Dir n} (hp : p ≠ q) (h : ({p,q} : Finset _) = {z,t}) :
    twoCone p q = twoCone z t := by
  classical
  have pm : p=z ∨ p=t := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (show p∈({z,t}:Finset _) by rw [←h]; simp)
  have qm : q=z ∨ q=t := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (show q∈({z,t}:Finset _) by rw [←h]; simp)
  rcases pm with rfl|rfl <;> rcases qm with e|e
  · exact (hp e.symm).elim
  · rw [e]
  · rw [e]; exact ext (fun _ => ⟨twoCone_swap,twoCone_swap⟩)
  · exact (hp e.symm).elim

namespace FanSubdivision
variable {O : FanOrientation R} {hr : simple R} {hf : simple F} (S : FanSubdivision O hr hf)

abbrev Parts := (e : FanEdge R) × Fin (S.cuts e).count
def start (p : S.Parts) := (O.arc hr p.1).point ((S.cuts p.1).cut p.2.val)
def finish (p : S.Parts) := (O.arc hr p.1).point ((S.cuts p.1).cut (p.2.val+1))
def part (p : S.Parts) : FanEdge F :=
  ⟨{S.start p,S.finish p},S.start p,S.finish p,S.adjacent p.1 p.2.val p.2.isLt,rfl⟩

theorem node_bounds (e : FanEdge R) (i : ℕ) (hi : i ≤ (S.cuts e).count) :
    (S.cuts e).cut i ∈ Icc 0 (O.arc hr e).length :=
  (show (S.cuts e).cut i ∈ (O.arc hr e).facetTimes F from (Set.Finite.mem_toFinset _).mp ((S.cuts e).node i hi)).1

theorem part_in_coarse (p : S.Parts) : S.start p ∈ twoCone (O.src p.1) (O.dst p.1) ∧ S.finish p ∈ twoCone (O.src p.1) (O.dst p.1) :=
  ⟨(O.arc hr p.1).positive_combination _ (S.node_bounds _ _ p.2.isLt.le),
   (O.arc hr p.1).positive_combination _ (S.node_bounds _ _ p.2.isLt)⟩

private theorem owner {p r : S.Parts} (eq : S.part p = S.part r) : p.1 = r.1 := by
  classical
  let e := p.1
  let arc := O.arc hr e
  let c := S.cuts e
  let l := c.cut p.2.val
  let h := c.cut (p.2.val+1)
  let m := (l+h)/2
  have lt : l < h := c.strict p.2 p.2.isLt
  have hl : l ∈ Icc 0 arc.length := S.node_bounds _ _ p.2.isLt.le
  have hh : h ∈ Icc 0 arc.length := S.node_bounds _ _ p.2.isLt
  have ml : l < m := by dsimp [m]; linarith
  have mh : m < h := by dsimp [m]; linarith
  have hm : m ∈ Icc 0 arc.length := ⟨hl.1.trans ml.le,mh.le.trans hh.2⟩
  have orig : arc.point m ∈ openTwoCone (O.src e) (O.dst e) := by
    simpa only [arc.point_zero,arc.point_last] using (arc.point_mem_open_subcone le_rfl le_rfl arc.positive hm).mpr ⟨hl.1.trans_lt ml,mh.trans_le hh.2⟩
  have sub : arc.point m ∈ twoCone (S.start p) (S.finish p) :=
    (arc.point_mem_subcone hl.1 hh.2 lt hm).mpr ⟨ml.le,mh.le⟩
  have equal : ({S.start p,S.finish p} : Finset _) = {S.start r,S.finish r} := congrArg Subtype.val eq
  have toOther (z : Dir n) (hz : z ∈ ({S.start p,S.finish p} : Finset _)) : z ∈ twoCone (O.src r.1) (O.dst r.1) := by
    rw [equal] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    exact hz.elim (fun h => h ▸ (S.part_in_coarse r).1) (fun h => h ▸ (S.part_in_coarse r).2)
  have matchSet := incidentPair_overlap hr (O.incident e) (O.incident r.1) orig
    (twoCone_trans (toOther _ (by simp)) (toOther _ (by simp)) sub)
  apply Subtype.ext
  rw [O.endpoints,O.endpoints]
  exact Finset.coe_injective (by simpa only [Finset.coe_insert,Finset.coe_singleton] using matchSet)

private theorem localInjective (e : FanEdge R) (i j : Fin (S.cuts e).count)
    (eq : S.part ⟨e,i⟩ = S.part ⟨e,j⟩) : i=j := by
  classical
  let c := S.cuts e
  let q := O.arc hr e
  let f (h : ℕ) := q.point (c.cut h)
  have he : ({f i.val,f (i.val+1)} : Finset _) = {f j.val,f (j.val+1)} := congrArg Subtype.val eq
  have inj (x y : ℕ) (hx : x ≤ c.count) (hy : y ≤ c.count) (hh : f x = f y) : x=y :=
    c.indexInjective hx hy (q.point_injective (S.node_bounds _ _ hx) (S.node_bounds _ _ hy) hh)
  have first : f i.val=f j.val ∨ f i.val=f (j.val+1) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (show f i.val ∈ ({f j.val,f (j.val+1)} : Finset _) by rw [←he];simp)
  have last : f (i.val+1)=f j.val ∨ f (i.val+1)=f (j.val+1) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (show f (i.val+1) ∈ ({f j.val,f (j.val+1)} : Finset _) by rw [←he];simp)
  rcases first with a|a
  · exact Fin.ext (inj _ _ i.isLt.le j.isLt.le a)
  have bad := inj _ _ i.isLt.le j.isLt a
  rcases last with a|a
  · have := inj _ _ i.isLt j.isLt.le a; omega
  · have := inj _ _ i.isLt j.isLt a; omega

theorem part_injective : Function.Injective S.part := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have ef : e=f := S.owner h
  subst f
  exact congrArg (Sigma.mk e) (S.localInjective e i j h)

def embedding : S.Parts ↪ FanEdge F := ⟨S.part,S.part_injective⟩

end FanSubdivision
end AFStability.Graph
