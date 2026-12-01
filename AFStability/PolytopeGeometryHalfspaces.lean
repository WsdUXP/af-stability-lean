import AFStability.PolytopeGeometryFacets

/-! A full-dimensional finite vertex hull is the intersection of its finite
family of facet supporting halfspaces. -/
noncomputable section
namespace AFStability.Polar
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ}

theorem normalPolar_direction {R : Body n} {o : Space n} {u : Dir n}
    (hg : 0 < supportFn R u - linearFn o u) :
    ‖normalPolar R o u‖⁻¹ • normalPolar R o u = (u : Space n) := by
  have hu : ‖(u : Space n)‖ = 1 := by simp
  simp [normalPolar,norm_smul,hu,abs_of_pos hg,smul_smul,hg.ne']

/-- The polar's finitely many extreme points include the normalized normal
of every facet, so the set of geometric facets is finite. -/
theorem finite_facetNormals (R : Body n) (hp : isPoly R) (full : direction R = ⊤) :
    (facetNormals R).Finite := by
  classical
  obtain ⟨o,r,hr,hc⟩ := interior_ball R full
  let E := (polar R o).extremePoints ℝ
  letI : Fintype E := (finite_extreme R hp o).fintype
  let embed (u : facetNormals R) : E := ⟨_,normalPolar_extreme (gap_pos hr hc u.val) u.property⟩
  haveI := Finite.of_injective embed (by
    intro u v he
    have he' : normalPolar R o u.val = normalPolar R o v.val := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    simpa only [normalPolar_direction (gap_pos hr hc _)] using
      congrArg (fun w : Space n => ‖w‖⁻¹ • w) he')
  exact Set.toFinite _

/-- Conversely, each nonzero extreme point of the polar is the normalized
supporting functional of a geometric facet. -/
theorem extreme_normalPolar {R : Body n} {V : Finset (Space n)}
    (hV : R.carrier = convexHull ℝ (V : Set (Space n))) {o : Space n} {r : ℝ} (hr : 0 < r)
    (hc : Metric.closedBall o r ⊆ R.carrier) {w : Space n}
    (hw : w ∈ (polar R o).extremePoints ℝ) (hn : w ≠ 0) :
    ∃ u ∈ facetNormals R, w = normalPolar R o u := by
  let u : Dir n := ⟨‖w‖⁻¹ • w, by simp [norm_smul,hn]⟩
  have hp := norm_pos_iff.mpr hn
  have hspan := active_span hV o hw
  have bound : w ∈ polar R o := extremePoints_subset hw
  have calcGap (x : Space n) : linearFn x u - linearFn o u = ‖w‖⁻¹ * inner ℝ (x-o) w := by
    change inner ℝ x (‖w‖⁻¹ • w) - inner ℝ o (‖w‖⁻¹ • w) = _
    rw [real_inner_smul_right,real_inner_smul_right,inner_sub_left,mul_sub]
  have exactive : ∃ i : ↥V, inner ℝ (i.val-o) w = 1 := by
    by_contra! h
    exact hn (eq_of_spanning_tests hspan (fun _ ⟨i,hi,_⟩ => (h i hi).elim))
  obtain ⟨i,hi⟩ := exactive
  obtain ⟨x,hx,hxu⟩ := exists_supportPoint R u
  have hgap : supportFn R u - linearFn o u = ‖w‖⁻¹ := by
    apply le_antisymm
    · have h1 := mul_le_mul_of_nonneg_left (bound x hx) (inv_nonneg.mpr hp.le)
      rw [← calcGap,mul_one] at h1
      exact (show linearFn x u = supportFn R u from hxu) ▸ h1
    · have h2 := calcGap i.val
      rw [hi,mul_one] at h2
      exact h2 ▸ sub_le_sub_right (inner_le_supportFn R u (hV ▸ subset_convexHull ℝ _ i.property)) _
  have hfull : faceSpan R o u = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨j.val,⟨hV ▸ subset_convexHull ℝ _ j.property, ?_⟩,rfl⟩
    change linearFn j.val u = supportFn R u
    have h := calcGap j.val
    rw [show inner ℝ (j.val-o) w = 1 from hj,mul_one,← hgap] at h
    linarith
  refine ⟨u,?_,?_⟩
  · have h := finrank_faceSpan u (gap_pos hr hc u)
    rw [hfull,finrank_top,finrank_euclideanSpace_fin] at h
    exact h.symm
  · simp [normalPolar,hgap,u,smul_smul,hp.ne']

/-- The inequalities of all facets cut out the original compact polytope. -/
theorem mem_iff_facets (R : Body n) (hp : isPoly R) (full : direction R = ⊤) (z : Space n) :
    z ∈ R.carrier ↔ ∀ u ∈ facetNormals R, linearFn z u ≤ supportFn R u := by
  constructor
  · exact fun hz u _ => inner_le_supportFn R u hz
  intro h
  obtain ⟨V,hV⟩ := hp
  obtain ⟨o,r,hr,hc⟩ := interior_ball R full
  let T := {w : Space n | inner ℝ (z-o) w ≤ 1}
  have convT : Convex ℝ T := convex_halfSpace_le (innerSL ℝ (z-o)).toLinearMap.isLinear 1
  have closedT : IsClosed T := isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hpol : polar R o ⊆ T := by
    rw [← closure_convexHull_extremePoints (compact_polar hr hc) (convex_polar R o)]
    apply (IsClosed.closure_subset_iff closedT).2 (convexHull_min _ convT)
    intro w hw
    by_cases hz : w = 0
    · simp [hz,T]
    obtain ⟨u,hu,rfl⟩ := extreme_normalPolar hV hr hc hw hz
    change inner ℝ (z-o) (normalPolar R o u) ≤ 1
    rw [normalPolar,real_inner_smul_right,← div_eq_inv_mul,div_le_one (gap_pos hr hc _),inner_sub_left]
    exact sub_le_sub_right (h u hu) _
  have hle : supportFn (pointBody z) ≤ supportFn R := by
    rw [supportFn_pointBody]
    intro u
    have hu := gap_pos hr hc u
    have ht := hpol (normalPolar_mem hu)
    change inner ℝ (z-o) (normalPolar R o u) ≤ 1 at ht
    rw [normalPolar,real_inner_smul_right,← div_eq_inv_mul,div_le_one hu,inner_sub_left] at ht
    exact (sub_le_sub_iff_right _).mp ht
  exact body_le_of_supportFn_le hle (show z ∈ (pointBody z).carrier by simp [pointBody])

end AFStability.Polar

namespace AFStability
open AFPart2.Geometry Set

/-- Finite facet halfspaces constructed directly from the finite vertex-hull
definition of a full-dimensional polytope. -/
def facetHalfspacesOfFullPolytope {n : ℕ} (R : Body n) (hp : isPoly R)
    (full : direction R = ⊤) : FacetHalfspaces R := by
  classical
  let f := Polar.finite_facetNormals R hp full
  refine ⟨f.toFinset, f.coe_toFinset,?_⟩
  intro x
  rw [Polar.mem_iff_facets R hp full]
  exact ⟨fun h i => h i.val (f.mem_toFinset.mp i.property),
    fun h u hu => h ⟨u, f.mem_toFinset.mpr hu⟩⟩

/-- A common simple refining polytope suffices for stability of a critical
polytopal reference family. -/
theorem stable_of_common_simple_refinement {k : ℕ} (C : Refs k) (hc : Critical C)
    (hp : ∀ i, isPoly (C i)) (R : Body (k+2)) (hs : simple R)
    (href : ∀ i, refines R (C i)) : Stable C :=
  stable_of_refining_polytope C hc hp R hs (facetHalfspacesOfFullPolytope R hs.1 hs.2.1) href

end AFStability
