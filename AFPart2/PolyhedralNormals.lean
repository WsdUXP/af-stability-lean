import AFPart2.RayGeneration
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Module

/-! # Normal cone coefficients from facet halfspaces

For a simple polytope, the only polyhedral input in this file is its ordinary
finite presentation by the supporting halfspaces of its facets. -/

noncomputable section
namespace AFPart2.Geometry
open Set
variable {n : ℕ}

/-- Finite facet halfspace description; all offsets are the actual support values. -/
structure FacetHalfspaces (R : Body n) where
  rays : Finset (Dir n)
  facets : (rays : Set (Dir n)) = facetNormals R
  intersects : ∀ z, z ∈ R.carrier ↔ ∀ i : ↥rays, linearFn z i.val ≤ supportFn R i.val

/-- Active constraints determine feasibility of a short forward displacement.
The common step size accounts for every inactive constraint's slack. -/
theorem short_feasible_step {R : Body n} (H : FacetHalfspaces R) {x d : Space n}
    (hx : x ∈ R.carrier) (hd : ∀ i : ↥H.rays, i.val ∈ normalsAt R x → linearFn d i.val ≤ 0) :
    ∃ ε > (0:ℝ), ∀ t, 0 ≤ t → t ≤ ε → x + t • d ∈ R.carrier := by
  classical
  let s (i : ↥H.rays) := supportFn R i.val - linearFn x i.val
  let q (i : ↥H.rays) := |linearFn d i.val| / s i
  let D := 1 + ∑ i, q i
  have hs (i : ↥H.rays) : 0 ≤ s i := sub_nonneg.mpr (inner_le_supportFn R _ hx)
  have hq (i : ↥H.rays) : 0 ≤ q i := div_nonneg (abs_nonneg _) (hs _)
  have hsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun _ _ => hq _)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one hsum
  refine ⟨D⁻¹,inv_pos.mpr hD,?_⟩
  intro t ht htD
  apply (H.intersects _).2
  intro i
  change inner ℝ (x+t•d) (i.val : Space n) ≤ _
  rw [inner_add_left,real_inner_smul_left]
  by_cases ha : i.val ∈ normalsAt R x
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hd i ha))).trans (inner_le_supportFn R _ hx)
  have hs' : 0 < s i := sub_pos.mpr (lt_of_le_of_ne (inner_le_supportFn R i.val hx) ha)
  have qi : q i ≤ D := calc
    _ ≤ ∑ j, q j := Finset.single_le_sum (f:=q) (fun j _ => hq j) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have hbound := (div_le_iff₀ hs').mp qi
  have hdiv : |linearFn d i.val| / D ≤ s i := (div_le_iff₀ hD).2 (by simpa [mul_comm] using hbound)
  have hstep : t * linearFn d i.val ≤ s i := calc
    _ ≤ t * |linearFn d i.val| := mul_le_mul_of_nonneg_left (le_abs_self _) ht
    _ ≤ D⁻¹ * |linearFn d i.val| := mul_le_mul_of_nonneg_right htD (abs_nonneg _)
    _ ≤ _ := by simpa [div_eq_inv_mul] using hdiv
  change linearFn x i.val + t * linearFn d i.val ≤ _
  linarith only [show t * linearFn d i.val ≤ supportFn R i.val - linearFn x i.val from hstep]

/-- Polarity between normal vectors and feasible tangents, obtained from the
halfspace description. -/
theorem normal_test_tangent {R : Body n} (H : FacetHalfspaces R) {x d : Space n}
    (hx : x ∈ R.carrier) (hd : ∀ i : ↥H.rays, i.val ∈ normalsAt R x → linearFn d i.val ≤ 0)
    {u : Dir n} (hu : u ∈ normalsAt R x) : linearFn d u ≤ 0 := by
  obtain ⟨ε,hε,hfeas⟩ := short_feasible_step H hx hd
  have h := inner_le_supportFn R u (hfeas ε hε.le le_rfl)
  rw [← show linearFn x u = supportFn R u from hu] at h
  simp only [linearFn,inner_add_left,real_inner_smul_left] at h
  have hm : ε * inner ℝ d (u : Space n) ≤ 0 := by linarith only [h]
  exact nonpos_of_mul_nonpos_right hm hε

/-- Nonnegative coefficients computed by interpolating dual vectors on the
active normals. This is the finite normal cone theorem for independent active
constraints. -/
def generation_of_independent_active_normals {R : Body n} (H : FacetHalfspaces R)
    (indep : ∀ x ∈ R.carrier, LinearIndependent ℝ (fun i : incident R x => (i.val : Space n))) :
    FacetRayGeneration R where
  rays := H.rays
  facets := H.facets
  generate := by
    classical
    intro x hx u hu
    let I := ↥H.rays
    let J := {j : I // j.val ∈ normalsAt R x}
    let incl (j : J) : incident R x := ⟨j.val.val, j.property, H.facets ▸ j.val.property⟩
    have hinj : Function.Injective incl := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun i : incident R x => i.val) h))
    have hlin := (indep x hx).comp incl hinj
    choose z hz using fun i : I => interpolate_independent_vectors _ hlin
      (fun j : J => if j.val = i then (1:ℝ) else 0)
    have hz' (i j : I) (hj : j.val ∈ normalsAt R x) :
        linearFn (z i) j.val = if j = i then (1:ℝ) else 0 := hz i ⟨j,hj⟩
    let c (i : I) := linearFn (z i) u
    have hc (i : I) : 0 ≤ c i := by
      have htest (j : I) (hj : j.val ∈ normalsAt R x) : linearFn (-z i) j.val ≤ 0 := by
        simp only [linearFn, inner_neg_left, neg_nonpos]
        change 0 ≤ linearFn (z i) j.val
        rw [hz' i j hj]; split <;> norm_num
      simpa [linearFn,c] using normal_test_tangent H hx htest hu
    refine ⟨c,hc,?_,?_⟩
    · intro i hi
      by_contra hh
      have htest (j : I) (hj : j.val ∈ normalsAt R x) : linearFn (z i) j.val ≤ 0 := by
        have hji : j ≠ i := fun e => hh (e ▸ hj)
        rw [hz' i j hj, if_neg hji]
      exact hi (le_antisymm (normal_test_tangent H hx htest hu) (hc i))
    · apply ext_inner_left ℝ
      intro a
      let b := a - ∑ i : I, linearFn a i.val • z i
      have hb (j : I) (hj : j.val ∈ normalsAt R x) : linearFn b j.val = 0 := by
        simp only [b,linearFn,inner_sub_left,sum_inner,real_inner_smul_left]
        change linearFn a j.val - ∑ i : I, linearFn a i.val * linearFn (z i) j.val = 0
        simp_rw [hz' _ j hj]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · simp
      have hbu := normal_test_tangent H hx (fun j hj => (hb j hj).le) hu
      have hn (j : I) (hj : j.val ∈ normalsAt R x) : linearFn (-b) j.val ≤ 0 := by simpa [linearFn] using (hb j hj).ge
      have h0 : linearFn b u = 0 := le_antisymm hbu (by simpa [linearFn] using normal_test_tangent H hx hn hu)
      simp only [b,linearFn,inner_sub_left,sum_inner,real_inner_smul_left] at h0
      rw [inner_sum]
      simpa only [c,linearFn,real_inner_smul_right,mul_comm] using sub_eq_zero.mp h0

/-- There is an extreme point carrying every supporting hyperplane active at
`x`. The intersection of these exposed faces is a compact face. -/
theorem extreme_point_with_incident_normals (R : Body n) (x : Space n) (hx : x ∈ R.carrier) :
    ∃ y ∈ R.carrier.extremePoints ℝ, incident R x ⊆ incident R y := by
  classical
  let Z := R.carrier ∩ ⋂ i : incident R x, {z | linearFn z i.val = supportFn R i.val}
  have closedSlice (i : incident R x) : IsClosed {z | linearFn z i.val = supportFn R i.val} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hcomp : IsCompact Z := R.isCompact'.inter_right (isClosed_iInter closedSlice)
  have hxZ : x ∈ Z := ⟨hx,mem_iInter.mpr (fun i => i.property.1)⟩
  have hface : IsExtreme ℝ R.carrier Z := by
    refine ⟨inter_subset_left,?_⟩
    rintro p hp q hq w hw ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hp,mem_iInter.mpr (fun i => ?_)⟩
    have he : linearFn (a • p + b • q) i.val = supportFn R i.val := mem_iInter.mp hw.2 i
    simp only [linearFn,inner_add_left,real_inner_smul_left] at he
    have hp' := inner_le_supportFn R i.val hp
    have hq' := inner_le_supportFn R i.val hq
    change inner ℝ p (i.val : Space n) = supportFn R i.val
    apply le_antisymm hp'
    by_contra! hlt
    nlinarith only [he, mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hq'),
      congrArg (fun t : ℝ => t * supportFn R i.val) hab]
  obtain ⟨y,hy⟩ := hcomp.extremePoints_nonempty ⟨x,hxZ⟩
  have hyZ : y ∈ Z := extremePoints_subset hy
  exact ⟨y,hface.extremePoints_subset_extremePoints hy,fun i hi => ⟨mem_iInter.mp hyZ.2 ⟨i,hi⟩,hi.2⟩⟩

/-- If an extreme point's active facets failed to span, the orthogonal
complement would contain a direction admitting two opposite feasible steps. -/
theorem extreme_active_spans {R : Body n} (H : FacetHalfspaces R) {x : Space n}
    (hx : x ∈ R.carrier.extremePoints ℝ) :
    Submodule.span ℝ (Set.range (fun i : incident R x => (i.val : Space n))) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (fun i : incident R x => (i.val : Space n)))
  apply (Submodule.orthogonal_eq_bot_iff (K:=W)).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro d hd
  have h0 (i : ↥H.rays) (hi : i.val ∈ normalsAt R x) : linearFn d i.val = 0 := by
    exact (W.mem_orthogonal' d).mp hd (i.val : Space n)
      (Submodule.subset_span ⟨⟨i.val,hi,H.facets ▸ i.property⟩,rfl⟩)
  obtain ⟨a,ha,hpa⟩ := short_feasible_step H (extremePoints_subset hx) (fun i hi => (h0 i hi).le)
  obtain ⟨b,hb,hpb⟩ := short_feasible_step H (extremePoints_subset hx) (d := -d)
    (fun i hi => by simpa [linearFn] using (h0 i hi).ge)
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have hleft := hpa t ht.le (min_le_left _ _)
  have hright := hpb t ht.le (min_le_right _ _)
  have hmid : x ∈ openSegment ℝ (x+t•d) (x+t•(-d)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have he := (mem_extremePoints_iff_left.mp hx).2 _ hleft _ hright hmid
  have hz : t • d = 0 := by simpa only [add_eq_left] using he
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

/-- The definition of simplicity in `Fan.lean` (exactly `n` incident facets
at each extreme point) implies independence of all incident facet normals,
including at points on positive-dimensional faces. -/
theorem simple_incident_independent {R : Body n} (H : FacetHalfspaces R) (hs : simple R)
    (x : Space n) (hx : x ∈ R.carrier) :
    LinearIndependent ℝ (fun i : incident R x => (i.val : Space n)) := by
  classical
  obtain ⟨y,hy,inc⟩ := extreme_point_with_incident_normals R x hx
  have hfinite : (facetNormals R).Finite := H.facets ▸ H.rays.finite_toSet
  letI : Fintype (incident R y) := (hfinite.subset inter_subset_right).fintype
  have card : Fintype.card (incident R y) = n := by
    have h := hs.2.2 y hy
    change (incident R y).ncard = n at h
    exact (by simpa [← Nat.card_eq_fintype_card, Set.ncard] using h)
  have hi : LinearIndependent ℝ (fun i : incident R y => (i.val : Space n)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (extreme_active_spans H hy).ge
      (card.trans (finrank_euclideanSpace_fin).symm)
  exact hi.comp (fun i : incident R x => (⟨i.val,inc i.property⟩ : incident R y))
    (fun a b e => Subtype.ext (congrArg (fun i : incident R y => i.val) e))

/-- Construct the Section 4 normal-fan presentation directly from a simple
polytope with its facet halfspaces. Ray generation, independence, and overlaps
are conclusions of this file and `RayGeneration`. -/
theorem fanPresentation_of_facet_halfspaces {k : ℕ} (C : Refs k) (R : Body (k+2))
    (hs : simple R) (H : FacetHalfspaces R) (μ : Body (k+2) → Area (k+2))
    (harea : ∀ X, IsArea C X (μ X)) (maximal : ∀ X, supp (μ X) ⊆ supp (μ (ball _)))
    (hsupp : supp (μ R) ⊆ facetNormals R) : Nonempty (FanPresentation C R (μ R)) := by
  let hi := simple_incident_independent H hs
  exact fanPresentation_of_polyhedral_rays C R hs.1 μ harea maximal
    (generation_of_independent_active_normals H hi) hi hsupp

end AFPart2.Geometry
