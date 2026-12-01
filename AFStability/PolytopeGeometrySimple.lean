import AFStability.PolytopeGeometryHalfspaces

/-! Simplicity from perturbing a finite halfspace system into general position. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry Set
variable {n : ℕ}

/-- The polar of an intersection of halfspaces, based at an interior point,
is the convex hull of zero and the normalized defining normals. Including zero
also covers an empty row family in dimension zero. -/
theorem polar_of_finite_halfspaces (Q : Body n) (U : Finset (Dir n)) (b : ↥U → ℝ)
    (memQ : ∀ x, x ∈ Q.carrier ↔ ∀ i : ↥U, linearFn x i.val ≤ b i)
    {o : Space n} (hg : ∀ i, 0 < b i - linearFn o i.val) :
    Polar.polar Q o = convexHull ℝ (insert 0 (range (fun i : ↥U =>
      (b i - linearFn o i.val)⁻¹ • (i.val : Space n)))) := by
  let g (i : ↥U) := b i - linearFn o i.val
  let v (i : ↥U) := (g i)⁻¹ • (i.val : Space n)
  let S := insert (0 : Space n) (range v)
  have finite : S.Finite := (finite_range v).insert 0
  change Polar.polar Q o = convexHull ℝ S
  apply le_antisymm
  · intro w hw
    by_contra hn
    obtain ⟨L,c,hL,hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (finite.isCompact_convexHull ℝ).isClosed hn
    have cpos : 0 < c := by simpa using hL 0 (subset_convexHull ℝ S (mem_insert _ _))
    let d := (InnerProductSpace.toDual ℝ (Space n)).symm L
    have hd (y : Space n) : inner ℝ d y = L y := InnerProductSpace.toDual_symm_apply
    have hfeas : o + c⁻¹ • d ∈ Q.carrier := by
      apply (memQ _).mpr
      intro i
      have h := hL (v i) (subset_convexHull ℝ S (mem_insert_of_mem _ (mem_range_self i)))
      rw [← hd] at h
      change inner ℝ d ((g i)⁻¹ • (i.val : Space n)) < c at h
      rw [real_inner_smul_right,← div_eq_inv_mul,div_lt_iff₀ (hg i)] at h
      have hb : c⁻¹ * inner ℝ d (i.val : Space n) ≤ g i := by
        rw [← div_eq_inv_mul,div_le_iff₀ cpos]
        simpa [mul_comm] using h.le
      change inner ℝ (o + c⁻¹ • d) (i.val : Space n) ≤ b i
      rw [inner_add_left,real_inner_smul_left]
      linarith only [show c⁻¹ * inner ℝ d (i.val : Space n) ≤ b i - inner ℝ o (i.val : Space n) from hb]
    have he := hw _ hfeas
    rw [add_sub_cancel_left,real_inner_smul_left,hd,← div_eq_inv_mul,div_le_one cpos] at he
    exact (not_lt_of_ge he) hc
  · apply convexHull_min _ (Polar.convex_polar Q o)
    rintro w (rfl | ⟨i,rfl⟩) x hx
    · simp
    · change inner ℝ (x-o) ((g i)⁻¹ • (i.val : Space n)) ≤ 1
      rw [real_inner_smul_right,← div_eq_inv_mul,div_le_one (hg _),inner_sub_left]
      exact sub_le_sub_right ((memQ x).mp hx i) _

/-- Every facet direction is a defining row, and its right hand side is the
actual support number. Redundant rows therefore cause no ambiguity. -/
theorem facet_row_of_finite_halfspaces (Q : Body n) (U : Finset (Dir n)) (b : ↥U → ℝ)
    (memQ : ∀ x, x ∈ Q.carrier ↔ ∀ i : ↥U, linearFn x i.val ≤ b i)
    (full : direction Q = ⊤) {u : Dir n} (hu : u ∈ facetNormals Q) :
    ∃ i : ↥U, i.val = u ∧ b i = supportFn Q u := by
  obtain ⟨o,r,hr,hc⟩ := Polar.interior_ball Q full
  have ub (i : ↥U) : supportFn Q i.val ≤ b i := by
    obtain ⟨x,hx,he⟩ := exists_supportPoint Q i.val
    exact he ▸ (memQ x).mp hx i
  have hg (i : ↥U) : 0 < b i - linearFn o i.val :=
    lt_of_lt_of_le (Polar.gap_pos hr hc i.val) (sub_le_sub_right (ub i) _)
  have gap := Polar.gap_pos hr hc u
  have he := Polar.normalPolar_extreme (R:=Q) gap hu
  rw [polar_of_finite_halfspaces Q U b memQ hg] at he
  have mem := extremePoints_convexHull_subset he
  rcases mem with hzero | ⟨i,hi⟩
  · have hdir := Polar.normalPolar_direction gap
    rw [show Polar.normalPolar Q o u = 0 from hzero] at hdir
    have hnorm := congrArg norm hdir
    simp at hnorm
  have hnorm (y : Dir n) : ‖(y : Space n)‖ = 1 := by simp
  have hpos : 0 < (b i - linearFn o i.val)⁻¹ := inv_pos.mpr (hg i)
  have eu : i.val = u := by
    apply Subtype.ext
    have hval := congrArg (fun w : Space n => ‖w‖⁻¹ • w) hi
    simpa [Polar.normalPolar_direction gap,norm_smul,hnorm,abs_of_pos hpos,abs_of_pos (hg i),smul_smul,(hg i).ne'] using hval
  refine ⟨i,eu,?_⟩
  have hval := congrArg norm hi
  simp only [Polar.normalPolar,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,
    abs_of_pos (inv_pos.mpr gap),hnorm,mul_one,inv_inj] at hval
  rw [eu] at hval
  linarith

/-- A full-dimensional bounded system is simple if at most `n` of its rows
are tight at any feasible point. The opposite inequality at vertices follows
from generation of direction space by the incident facets. -/
theorem simple_of_finite_halfspaces (Q : Body n) (U : Finset (Dir n)) (b : ↥U → ℝ)
    (memQ : ∀ x, x ∈ Q.carrier ↔ ∀ i : ↥U, linearFn x i.val ≤ b i)
    (full : direction Q = ⊤)
    (few : ∀ x ∈ Q.carrier, ({i : ↥U | linearFn x i.val = b i} : Set (↥U)).ncard ≤ n) :
    simple Q := by
  classical
  have hpoly := isPoly_of_finite_halfspaces Q U b memQ
  let H := facetHalfspacesOfFullPolytope Q hpoly full
  refine ⟨hpoly,full,?_⟩
  intro x hx
  change (incident Q x).ncard = n
  have fin : (incident Q x).Finite := (Polar.finite_facetNormals Q hpoly full).subset inter_subset_right
  letI : Fintype (incident Q x) := fin.fintype
  let A := {i : ↥U | linearFn x i.val = b i}
  have comp (u : incident Q x) : ∃ i : A, i.val.val = u.val := by
    obtain ⟨i,hi,hb⟩ := facet_row_of_finite_halfspaces Q U b memQ full u.property.2
    exact ⟨⟨i,by change linearFn x i.val = b i; rw [hi,hb]; exact u.property.1⟩, hi⟩
  have hs := extreme_active_spans H hx
  have hc := finrank_range_le_card (R:=ℝ) (fun i : incident Q x => (i.val : Space n))
  change Module.finrank ℝ (Submodule.span ℝ _) ≤ _ at hc
  rw [hs,finrank_top,finrank_euclideanSpace_fin] at hc
  have hcard : Fintype.card (incident Q x) ≤ Fintype.card A := by
    apply Fintype.card_le_of_injective (fun i => (comp i).choose)
    intro i j he
    exact Subtype.ext ((comp i).choose_spec.symm.trans ((congrArg (fun p : A => p.val.val) he).trans (comp j).choose_spec))
  have hf : A.ncard ≤ n := few x (extremePoints_subset hx)
  have hf' : Fintype.card A ≤ n := by simpa [Set.ncard,← Nat.card_eq_fintype_card] using hf
  simpa [Set.ncard,← Nat.card_eq_fintype_card] using le_antisymm (hcard.trans hf') hc

/-- Positive generation of every normal cone upgrades compatibility of the
active defining rows to refinement of the entire normal fan. -/
theorem refines_of_common_active_rows (Q R : Body n) (U : Finset (Dir n)) (b : ↥U → ℝ)
    (memQ : ∀ x, x ∈ Q.carrier ↔ ∀ i : ↥U, linearFn x i.val ≤ b i) (hs : simple Q)
    (common : ∀ x ∈ Q.carrier, ∃ y ∈ R.carrier,
      ∀ i : ↥U, linearFn x i.val = b i → i.val ∈ normalsAt R y) : refines Q R := by
  let H := facetHalfspacesOfFullPolytope Q hs.1 hs.2.1
  let F := generation_of_independent_active_normals H (simple_incident_independent H hs)
  intro x hx
  obtain ⟨y,hy,compatible⟩ := common x hx
  refine ⟨y,hy,?_⟩
  intro u hu
  obtain ⟨c,hc,active,decomp⟩ := F.generate x hx u hu
  have test (p : Space n) : linearFn p u = ∑ i, c i * linearFn p i.val := by
    simp [linearFn,decomp,inner_sum,real_inner_smul_right]
  obtain ⟨z,hz,hzu⟩ := exists_supportPoint R u
  refine le_antisymm (inner_le_supportFn R u hy) ?_
  change supportFn R u ≤ linearFn y u
  rw [← show linearFn z u = supportFn R u from hzu,test,test]
  apply Finset.sum_le_sum
  intro i _
  by_cases hn : c i = 0
  · simp [hn]
  have hf : i.val ∈ facetNormals Q := F.facets ▸ i.property
  obtain ⟨j,hj,hb⟩ := facet_row_of_finite_halfspaces Q U b memQ hs.2.1 hf
  have tight : linearFn x j.val = b j := by rw [hj,hb]; exact active i hn
  have hh : linearFn y i.val = supportFn R i.val := hj ▸ compatible j tight
  exact mul_le_mul_of_nonneg_left ((inner_le_supportFn R i.val hz).trans_eq hh.symm) (hc i)

end AFStability
