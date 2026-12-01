import AFStability.GraphFiniteWeights

/-! Faces above an unbounded fiber edge are contained in the equatorial
exposed faces at its outgoing direction. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2.Geometry Set
variable {n : ℕ} {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)

/-- An inequality holding all the way to infinity has a nonpositive slope.
Therefore every maximizing vertex along an affine chart ray is also a
maximizing vertex at its outgoing equatorial direction. -/
theorem pattern_at_infinity (W : Submodule ℝ (Space n)) (v x d : Space n)
    (A : ∀ j, Finset (↥(P.nodes j)))
    (ray : ∀ t ≥ (0:ℝ), x+t•d ∈ P.chartFace W v A) :
    ∀ j p, p ∈ A j → p ∈ P.maximumPattern d j := by
  classical
  have feasible (t : ℝ) (ht : 0 ≤ t) := (ray t ht).2
  have loss : rowLoss (chartFaceRows P A) d = 0 := by
    apply rowLoss_zero.mpr
    intro r hr
    by_contra! hpos
    let b := inner ℝ r (v+x)
    let t := (|b|+1) / inner ℝ r d
    have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
    have h := (rowLoss_zero.mp ((mem_chartFaceRows P A _).mpr (feasible t ht))) r hr
    rw [←add_assoc,inner_add_right,real_inner_smul_right] at h
    change b + t * inner ℝ r d ≤ 0 at h
    have he : t * inner ℝ r d = |b|+1 := div_mul_cancel₀ _ hpos.ne'
    linarith only [h,he,neg_le_abs b]
  intro j p hp
  simpa [maximumPattern] using (mem_chartFaceRows P A d).mp loss j p hp

/-- Inclusion of the actual exposed-face bodies at the endpoint of the ray.
Consequently all transverse projections satisfy the same inclusion. -/
theorem ray_exposed_le (W : Submodule ℝ (Space n)) (v x : Space n) (d u : Dir n)
    (ray : ∀ t ≥ (0:ℝ), x+t•d.val ∈ P.chartFace W v (P.maximumPattern u.val)) :
    ∀ j, exposedBody (C j) u ≤ exposedBody (C j) d := by
  classical
  intro j
  change (exposedBody (C j) u).carrier ⊆ (exposedBody (C j) d).carrier
  rw [P.exposed_hull_active j u,P.exposed_hull_active j d]
  apply convexHull_mono
  intro y hy
  have h := Finset.mem_filter.mp (show y ∈ (P.nodes j).filter _ from hy)
  have t := P.pattern_at_infinity W v x d.val (P.maximumPattern u.val) ray j (⟨y,h.1⟩ : ↥(P.nodes j))
  have hy' : (⟨y,h.1⟩ : ↥(P.nodes j)) ∈ P.maximumPattern u.val j := by simpa [maximumPattern] using h.2
  exact Finset.mem_filter.mpr ⟨h.1,by simpa [maximumPattern] using t hy'⟩

end AFStability.Graph.PolytopeVertices
