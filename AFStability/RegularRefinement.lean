import AFStability.RefinementInput
import AFStability.PolytopeGeometrySimple
import AFStability.QuantitativeApproximation

/-! Regular simplicial refinement by inward, generic facet offsets. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry Set Topology
variable {n : ℕ}

theorem regular_refinements (n : ℕ) : Quantitative.RegularRefinements n := by
  classical
  intro W hp
  obtain ⟨V,hV,h0,hball,href⟩ := bounded_refinement_input W hp
  let H := facetHalfspacesOfFullPolytope V hV (full_of_origin_interior V h0)
  have pos (i : H.rays) : 0 < supportFn V i.val := by
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hunit : ‖(i.val : Space n)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using i.val.property
    have hm : r • (i.val : Space n) ∈ V.carrier := by
      apply hsub
      simp [Metric.mem_closedBall,norm_smul,hunit,abs_of_pos hr]
    have hh := inner_le_supportFn V i.val hm
    exact hr.trans_le (by simpa [linearFn,real_inner_smul_left,real_inner_self_eq_norm_sq,hunit] using hh)
  obtain ⟨b,hb,few,old⟩ := perturb_offsets V (fun i : H.rays => i.val)
    (fun i => supportFn V i.val) pos
  let Q := cutBody V H b hb
  have memQ (x : Space n) : x ∈ Q.carrier ↔ ∀ i : H.rays, linearFn x i.val ≤ b i := by
    change (∀ i : H.rays, inner ℝ (i.val : Space n) x ≤ b i) ↔ _
    simp only [linearFn,real_inner_comm x]
  have sub : Q ≤ V := by
    intro x hx
    exact (H.intersects x).2 fun i => ((memQ x).1 hx i).trans (hb i).2.le
  have hz : 0 ∈ interior Q.carrier := cutBody_interior V H b hb
  have hs : simple Q := by
    apply simple_of_finite_halfspaces Q H.rays b memQ (full_of_origin_interior Q hz)
    intro x hx
    have he : {i : H.rays | linearFn x i.val = b i} =
        (↑(Finset.univ.filter fun i : H.rays => inner ℝ (i.val : Space n) x = b i) : Set H.rays) := by
      ext i
      simp [linearFn,real_inner_comm x]
    rw [he,Set.ncard_coe_finset]
    exact few x
  refine ⟨Q,hs,hz,sub.trans hball,refines_trans ?_ href⟩
  apply refines_of_common_active_rows Q V H.rays b memQ hs
  intro x hx
  obtain ⟨y,hy,hh⟩ := old x (sub hx)
  refine ⟨y,hy,fun i hi => ?_⟩
  change inner ℝ y (i.val : Space n) = _
  rw [real_inner_comm]
  exact hh i (by simpa only [linearFn,real_inner_comm x] using hi)

/-- Equality §6, and the zero-exceptional-block starting estimate for a
collection consisting entirely of polytopes. -/
theorem polytopal_stability {k : ℕ} (C : Refs k) (hc : Critical C) (hp : ∀ i, isPoly (C i)) :
    Stable C := by
  obtain ⟨R,hs,_,_,href⟩ := Quantitative.finiteRefinement (regular_refinements _) C hp
  exact stable_of_common_simple_refinement C hc hp R hs href

end AFStability
