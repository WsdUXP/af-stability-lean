import AFStability.PolytopeGeometryHalfspaces
import AFPart2.PolyhedralNormals

/-! The two-dimensional cones of an actual simple polytope. Their two
extreme facet normals can be isolated from the other active facets by a
feasible displacement. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

def IncidentPair (R : Body n) (u v : Dir n) : Prop :=
  u ≠ v ∧ ∃ x ∈ R.carrier, u ∈ incident R x ∧ v ∈ incident R x

def twoCone (u v : Dir n) : Set (Dir n) :=
  {w | ∃ s ≥ (0 : ℝ), ∃ t ≥ (0 : ℝ), w.val = s • u.val + t • v.val}

theorem incidentPair_symm {R : Body n} {u v : Dir n} (h : IncidentPair R u v) : IncidentPair R v u := by
  obtain ⟨hne,x,hx,hu,hv⟩ := h
  exact ⟨hne.symm,x,hx,hv,hu⟩

/-- At the relative interior of any subface of a simplicial normal cone,
precisely the prescribed subset of its original facets is active. -/
theorem isolate_incident {R : Body n} (hs : simple R) {x : Space n} (hx : x ∈ R.carrier)
    (U : Set (Dir n)) (hU : U ⊆ incident R x) :
    ∃ y ∈ R.carrier, incident R y = U := by
  classical
  let H := facetHalfspacesOfFullPolytope R hs.1 hs.2.1
  obtain ⟨d,hd⟩ := interpolate_independent_vectors _ (simple_incident_independent H hs x hx)
    (fun i : incident R x => if i.val ∈ U then (0 : ℝ) else -1)
  have val (u : Dir n) (hu : u ∈ incident R x) :
      linearFn d u = if u ∈ U then 0 else -1 := hd ⟨u,hu⟩
  have neg (i : ↥H.rays) (hi : i.val ∈ normalsAt R x) : linearFn d i.val ≤ 0 := by
    rw [val _ ⟨hi,H.facets ▸ i.property⟩]
    split <;> norm_num
  obtain ⟨ε,hε,feas⟩ := short_feasible_step H hx neg
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hfull := feas ε hε.le le_rfl
  refine ⟨x+t•d,feas t ht.le (half_le_self hε.le),?_⟩
  have formula (c : ℝ) (u : Dir n) : linearFn (x+c•d) u = linearFn x u + c*linearFn d u := by
    simp [linearFn,inner_add_left,real_inner_smul_left]
  ext u
  constructor
  · intro hu
    have hu₂ := hu.2
    have hy : linearFn (x+t•d) u = supportFn R u := hu.1
    have h₀ := inner_le_supportFn R u hx
    have h₁ := inner_le_supportFn R u hfull
    change linearFn (x+ε•d) u ≤ supportFn R u at h₁
    rw [formula] at hy h₁
    have heq : linearFn x u = supportFn R u := by
      change linearFn x u ≤ supportFn R u at h₀
      dsimp [t] at hy
      linarith
    have vd := val u ⟨heq,hu₂⟩
    by_contra hn
    rw [if_neg hn] at vd
    rw [vd,heq] at hy
    linarith
  · intro hu
    have hx' := hU hu
    refine ⟨?_,hx'.2⟩
    change linearFn (x+t•d) u = supportFn R u
    rw [formula,val u hx',if_pos hu,mul_zero,add_zero]
    exact hx'.1

theorem IncidentPair.isolate {R : Body n} {u v : Dir n} (h : IncidentPair R u v) (hs : simple R) :
    ∃ y ∈ R.carrier, incident R y = {u,v} := by
  obtain ⟨_,x,hx,hu,hv⟩ := h
  exact isolate_incident hs hx _ (insert_subset hu (singleton_subset_iff.mpr hv))

/-- If two support directions are attained at x, x supports their entire
spherical cone. -/
theorem twoCone_normal {R : Body n} {x : Space n} (hx : x ∈ R.carrier) {u v w : Dir n}
    (hu : u ∈ normalsAt R x) (hv : v ∈ normalsAt R x) (hw : w ∈ twoCone u v) : w ∈ normalsAt R x := by
  obtain ⟨s,hs,t,ht,h⟩ := hw
  obtain ⟨y,hy,hyw⟩ := exists_supportPoint R w
  have formula (p : Space n) : linearFn p w = s*linearFn p u+t*linearFn p v := by
    simp [linearFn,h,inner_add_right,real_inner_smul_right]
  change linearFn x w = supportFn R w
  apply le_antisymm (inner_le_supportFn R w hx)
  rw [←hyw]
  change linearFn y w ≤ linearFn x w
  rw [formula,formula]
  exact add_le_add (mul_le_mul_of_nonneg_left ((inner_le_supportFn R u hy).trans_eq hu.symm) hs)
    (mul_le_mul_of_nonneg_left ((inner_le_supportFn R v hy).trans_eq hv.symm) ht)

theorem normal_eq_twoCone {R : Body n} (hs : simple R) {x : Space n} (hx : x ∈ R.carrier)
    {u v : Dir n} (hne : u ≠ v) (hi : incident R x = {u,v}) : normalsAt R x = twoCone u v := by
  classical
  have hu : u ∈ incident R x := hi ▸ mem_insert _ _
  have hv : v ∈ incident R x := hi ▸ mem_insert_of_mem _ (mem_singleton _)
  let H := facetHalfspacesOfFullPolytope R hs.1 hs.2.1
  let G := generation_of_independent_active_normals H (simple_incident_independent H hs)
  let i : ↥G.rays := ⟨u,show u ∈ (G.rays : Set (Dir n)) from G.facets.symm ▸ hu.2⟩
  let j : ↥G.rays := ⟨v,show v ∈ (G.rays : Set (Dir n)) from G.facets.symm ▸ hv.2⟩
  have ij : i ≠ j := fun e => hne (congrArg Subtype.val e)
  ext w
  refine ⟨fun hw => ?_,twoCone_normal hx hu.1 hv.1⟩
  obtain ⟨c,hc,active,eq⟩ := G.generate x hx w hw
  refine ⟨c i,hc i,c j,hc j,eq.trans ?_⟩
  have hzero (l : ↥G.rays) (hl : l ∉ ({i,j} : Finset _)) : c l • (l.val : Space n) = 0 := by
    by_cases hz : c l = 0
    · simp [hz]
    have ha : l.val ∈ incident R x := ⟨active l hz,G.facets ▸ l.property⟩
    rw [hi] at ha
    obtain (h|h) := mem_insert_iff.mp ha
    · exact (hl (Finset.mem_insert.mpr (.inl (Subtype.ext h)))).elim
    · exact (hl (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Subtype.ext (mem_singleton_iff.mp h)))))).elim
  rw [← Finset.sum_subset (Finset.subset_univ {i,j}) (fun l _ hl => hzero l hl)]
  simp [ij,i,j]

end AFStability.Graph
