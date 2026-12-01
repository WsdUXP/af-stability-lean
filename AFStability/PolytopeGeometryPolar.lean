import AFStability.PolytopeGeometryFinite
import Mathlib.Analysis.Convex.Intrinsic

/-! Finite vertex sets and the extreme points of their polar polyhedra. -/
noncomputable section
namespace AFStability.Polar
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ}

/-- The polar, with origin at an ambient interior point `o`. -/
def polar (R : Body n) (o : Space n) : Set (Space n) :=
  {w | ∀ x ∈ R.carrier, inner ℝ (x-o) w ≤ 1}

/-- Every full-dimensional convex body contains a closed Euclidean ball with
positive radius. This also handles a body originally away from the origin. -/
theorem interior_ball (R : Body n) (full : direction R = ⊤) :
    ∃ (o : Space n) (r : ℝ), 0 < r ∧ Metric.closedBall o r ⊆ R.carrier := by
  have span : affineSpan ℝ R.carrier = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty
      (R.nonempty'.mono (subset_affineSpan ℝ R.carrier))).mp
    rw [direction_affineSpan]
    exact full
  have hi := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr span
  rw [R.convex'.convexHull_eq] at hi
  obtain ⟨o,ho⟩ := hi
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  exact ⟨o,r,hr,hsub⟩

theorem mem_polar_vertices {R : Body n} {V : Finset (Space n)}
    (hV : R.carrier = convexHull ℝ (V : Set (Space n))) (o w : Space n) :
    w ∈ polar R o ↔ ∀ i : ↥V, inner ℝ (i.val-o) w ≤ 1 := by
  constructor
  · intro h i
    exact h i.val (hV ▸ subset_convexHull ℝ _ i.property)
  intro h x hx
  let L := (innerSL ℝ w).toLinearMap
  have hsub : R.carrier ⊆ {y | L y ≤ L o + 1} := by
    rw [hV]
    apply convexHull_min _ (convex_halfSpace_le L.isLinear _)
    intro i hi
    have hb := h ⟨i,hi⟩
    change inner ℝ (i-o) w ≤ 1 at hb
    rw [inner_sub_left, ← real_inner_comm i w, ← real_inner_comm o w] at hb
    change inner ℝ w i ≤ inner ℝ w o + 1
    linarith
  have hh := hsub hx
  change inner ℝ w x ≤ inner ℝ w o + 1 at hh
  rw [inner_sub_left,← real_inner_comm x w,← real_inner_comm o w]
  linarith

theorem compact_polar {R : Body n} {o : Space n} {r : ℝ} (hr : 0 < r)
    (hc : Metric.closedBall o r ⊆ R.carrier) : IsCompact (polar R o) := by
  have hclosed : IsClosed (polar R o) := by
    rw [show polar R o = ⋂ x ∈ R.carrier, {w | inner ℝ (x-o) w ≤ 1} by ext w; simp [polar]]
    exact isClosed_biInter (fun x _ => isClosed_le (continuous_const.inner continuous_id) continuous_const)
  apply (isCompact_closedBall (0 : Space n) r⁻¹).of_isClosed_subset hclosed
  intro w hw
  by_cases hz : w = 0
  · simpa [hz] using (inv_nonneg.mpr hr.le)
  let u := ‖w‖⁻¹ • w
  have hn := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hn.ne']
  have he : o + r • u ∈ Metric.closedBall o r := by
    simp [Metric.mem_closedBall,dist_eq_norm,norm_smul,hu,abs_of_pos hr]
  have h := hw _ (hc he)
  have heval : inner ℝ u w = ‖w‖ := by
    rw [show u = ‖w‖⁻¹ • w from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  simpa [Metric.mem_closedBall] using (le_inv_mul_iff₀ hr).2
    (show r * ‖w‖ ≤ 1 by simpa [real_inner_smul_left,heval] using h)

theorem convex_polar (R : Body n) (o : Space n) : Convex ℝ (polar R o) := by
  intro w hw z hz a b ha hb hab x hx
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left (hw x hx) ha)
    (mul_le_mul_of_nonneg_left (hz x hx) hb)

/-- At an extreme point of a polyhedron the active inequalities span. A vector
annihilating the active inequalities admits two opposite short feasible steps. -/
theorem active_span {R : Body n} {V : Finset (Space n)}
    (hV : R.carrier = convexHull ℝ (V : Set (Space n))) (o : Space n) {w : Space n}
    (hw : w ∈ (polar R o).extremePoints ℝ) :
    Submodule.span ℝ ((fun i : ↥V => i.val-o) '' {i | inner ℝ (i.val-o) w = 1}) = ⊤ :=
  active_span_of_finite_halfspaces (fun i : ↥V => i.val-o) (fun _ => 1)
    (mem_polar_vertices hV o) hw

end AFStability.Polar
