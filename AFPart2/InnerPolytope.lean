import AFPart2.Geometry
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Interior approximation used in the construction of Section 5. Starting
with any compact convex set containing the origin, a single fixed inner
polytope and all subsequent inner approximations can be taken to have exactly
its direction space, even in the lower-dimensional case. -/

noncomputable section
open Set
open scoped Pointwise
namespace AFPart2.Geometry

theorem direction_mono {n : ℕ} {K L : Body n} (h : K.carrier ⊆ L.carrier) :
    direction K ≤ direction L :=
  Submodule.span_mono (Set.sub_subset_sub h h)

theorem direction_eq_span_of_zero_mem {n : ℕ} (K : Body n) (h0 : 0 ∈ K.carrier) :
    direction K = Submodule.span ℝ K.carrier := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.sub_subset_iff.mpr (fun _ hx _ hy ↦
      Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)))
  · apply Submodule.span_mono
    intro x hx
    simpa using Set.sub_mem_sub hx h0

/-- The nonempty finite convex hull, as a compact convex body. -/
def hullBody {n : ℕ} (v : Finset (Space n)) (hv : v.Nonempty) : Body n where
  carrier := convexHull ℝ (v : Set (Space n))
  convex' := convex_convexHull _ _
  isCompact' := v.finite_toSet.isCompact_convexHull ℝ
  nonempty' := hv.to_set.mono (subset_convexHull _ _)

/-- A common inner polytope for approximations at every precision. Both the
anchor and the approximant preserve the affine dimension and direction of
the original body. Distances use the Hausdorff metric on convex bodies. -/
theorem innerPolytopeApproximation {n : ℕ} (K : Body n) (h0 : 0 ∈ K.carrier) :
    ∃ P : Body n, isPoly P ∧ 0 ∈ P.carrier ∧ P.carrier ⊆ K.carrier ∧
      direction P = direction K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ D : Body n, isPoly D ∧ P.carrier ⊆ D.carrier ∧ D.carrier ⊆ K.carrier ∧
        direction D = direction K ∧ dist D K ≤ ε := by
  classical
  obtain ⟨v, hvK, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ K.carrier
  let w := insert (0 : Space n) v
  have hw : w.Nonempty := Finset.insert_nonempty _ _
  let P := hullBody w hw
  have hwK : (w : Set (Space n)) ⊆ K.carrier := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · exact hvK hx
  have hPK : P.carrier ⊆ K.carrier := convexHull_min hwK K.convex
  have hwP : (w : Set (Space n)) ⊆ P.carrier := subset_convexHull _ _
  have h0P : 0 ∈ P.carrier := hwP (Finset.mem_insert_self _ _)
  have hPKdir : direction P = direction K := by
    apply (direction_mono hPK).antisymm
    rw [direction_eq_span_of_zero_mem P h0P, direction_eq_span_of_zero_mem K h0, ← hspan]
    exact Submodule.span_mono (fun x hx ↦ hwP (Finset.mem_insert_of_mem hx))
  refine ⟨P, ⟨w, rfl⟩, h0P, hPK, hPKdir, ?_⟩
  intro ε hε
  have hcover : K.carrier ⊆ ⋃ x ∈ K.carrier, Metric.ball x ε := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hε⟩
  obtain ⟨net, hnetK, hfinite, hn⟩ := K.isCompact.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := ε)) hcover
  let u := w ∪ hfinite.toFinset
  have hwu : w ⊆ u := Finset.subset_union_left
  have hu : u.Nonempty := hw.mono hwu
  let D := hullBody u hu
  have hPD : P.carrier ⊆ D.carrier := convexHull_mono (SetLike.coe_subset_coe.mpr hwu)
  have hDK : D.carrier ⊆ K.carrier := by
    apply convexHull_min _ K.convex
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hwK hx
    · exact hnetK (hfinite.mem_toFinset.mp hx)
  have hKDdir : direction K ≤ direction D := hPKdir ▸ direction_mono hPD
  refine ⟨D, ⟨u, rfl⟩, hPD, hDK, (direction_mono hDK).antisymm hKDdir, ?_⟩
  rw [← ConvexBody.hausdorffDist_coe]
  apply Metric.hausdorffDist_le_of_mem_dist hε.le
  · intro x hx
    exact ⟨x, hDK hx, by simpa using hε.le⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hn hx)
    have hyu : y ∈ u := Finset.mem_union_right _ (hfinite.mem_toFinset.mpr hy)
    exact ⟨y, subset_convexHull _ _ hyu, Metric.mem_ball.mp hxy |>.le⟩

end AFPart2.Geometry
