import AFStability.GraphSubdivision
import AFStability.GraphEquator
import AFStability.GraphIntegration
import AFPart2.Endgame

/-! Faces of the affine normal subdivision and separation on its straight
edges, including unbounded rays. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

/-- A list of rows defines a closed cone. Its intersection with `v + W`
gives a closed chart cell. The sum vanishes exactly on that cone. -/
def rowLoss (A : Finset (Space n)) (x : Space n) : ℝ :=
  ∑ a ∈ A, max (inner ℝ a x) 0

theorem rowLoss_nonneg (A : Finset (Space n)) (x : Space n) : 0 ≤ rowLoss A x :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem rowLoss_zero {A : Finset (Space n)} {x : Space n} :
    rowLoss A x = 0 ↔ ∀ a ∈ A, inner ℝ a x ≤ 0 := by
  rw [rowLoss,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)]
  simp

theorem rowLoss_continuous (A : Finset (Space n)) : Continuous (rowLoss A) :=
  continuous_finset_sum _ (fun _ _ => (continuous_const.inner continuous_id).max continuous_const)

theorem rowLoss_virtual (A : Finset (Space n)) :
    ∃ f : Virtual n, ∀ x, homogeneousEval f x = rowLoss A x := by
  have point (a x : Space n) : homogeneousEval (atom (pointBody a)) x = inner ℝ a x := by
    simp [homogeneousSupport,pointBody]
  choose pos hpos using fun a : Space n => homogeneous_positive_part (atom (pointBody a))
  refine ⟨∑ a ∈ A, pos a, fun x => ?_⟩
  simp only [map_sum,Finset.sum_apply,rowLoss,hpos,point]

/-- Prescribing vertices that maximize the supporting functional for each
polytope gives every closed face cell in the common normal subdivision.
The row list uses only differences from the original finite vertex sets. -/
def chartFaceRows {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)
    (active : ∀ j, Finset (↥(P.nodes j))) : Finset (Space n) := by
  classical
  exact Finset.univ.biUnion (fun j => (active j).biUnion (fun a => (P.nodes j).image (fun b => b-a.val)))

theorem mem_chartFaceRows {J : Type*} [Fintype J] {C : J → Body n} (P : PolytopeVertices C)
    (active : ∀ j, Finset (↥(P.nodes j))) (y : Space n) :
    rowLoss (chartFaceRows P active) y = 0 ↔
      ∀ j, ∀ a ∈ active j, inner ℝ a.val y = homogeneousSupport (C j) y := by
  classical
  rw [rowLoss_zero]
  constructor
  · intro h j a ha
    obtain ⟨b,hb,hm,hle⟩ := P.maxEq j y
    apply le_antisymm ((hle a.val a.property).trans_eq hm)
    have he := h (b-a.val) (by
      simp only [chartFaceRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
      exact ⟨j,a,ha,b,hb,rfl⟩)
    rw [inner_sub_left,hm] at he
    linarith
  · intro h z hz
    simp only [chartFaceRows,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image] at hz
    obtain ⟨j,a,ha,b,hb,rfl⟩ := hz
    obtain ⟨c,_,hm,hle⟩ := P.maxEq j y
    rw [inner_sub_left,h j a ha,← hm]
    exact sub_nonpos.mpr (hle b hb)

/-- A bounded segment or an outward oriented ray of the chart. -/
inductive StraightPiece (n : ℕ) where
  | segment (x d : Space n) (length : ℝ) (nonneg : 0 ≤ length)
  | ray (x d : Space n)

namespace StraightPiece
def carrier : StraightPiece n → Set (Space n)
  | .segment x d l _ => (fun t : ℝ => x+t•d) '' Icc 0 l
  | .ray x d => (fun t : ℝ => x+t•d) '' Ici 0

private theorem loss_on_ray_has_min (A : Finset (Space n)) (o d : Space n) :
    ∃ t ≥ (0:ℝ), ∀ s ≥ (0:ℝ), rowLoss A (o+t•d) ≤ rowLoss A (o+s•d) := by
  let M := ∑ a ∈ A, |inner ℝ a o / inner ℝ a d|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have monotone (s : ℝ) (hs : M ≤ s) : rowLoss A (o+M•d) ≤ rowLoss A (o+s•d) := by
    apply Finset.sum_le_sum
    intro a ha
    simp only [inner_add_right,real_inner_smul_right]
    by_cases h : 0 ≤ inner ℝ a d
    · exact max_le_max_right _ (add_le_add_right (mul_le_mul_of_nonneg_right hs h) _)
    have hn : inner ℝ a d < 0 := lt_of_not_ge h
    have hb : -(inner ℝ a o / inner ℝ a d) ≤ M :=
      (neg_le_abs _).trans (Finset.single_le_sum (f:=fun a => |inner ℝ a o / inner ℝ a d|)
        (fun _ _ => abs_nonneg _) ha)
    have he := (div_le_iff_of_neg hn).mp (by simpa [neg_div] using hb : (-inner ℝ a o) / inner ℝ a d ≤ M)
    exact (max_eq_right (by linarith only [he])).le.trans (le_max_right _ _)
  have cont : Continuous (fun t : ℝ => rowLoss A (o+t•d)) :=
    (rowLoss_continuous A).comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hM) cont.continuousOn
  refine ⟨t,ht.1,fun s hs => ?_⟩
  rcases le_total s M with h | h
  · exact hm ⟨hs,h⟩
  · exact (hm ⟨hM,le_rfl⟩).trans (monotone s h)

/-- A piece disjoint from a closed chart cell has a positive uniform lower
bound on the defining violation, even when the piece is infinite. -/
theorem positive_loss {A : Finset (Space n)} (v : Space n) (B : StraightPiece n)
    (disj : ∀ x ∈ B.carrier, rowLoss A (v+x) ≠ 0) :
    ∃ δ > 0, ∀ x ∈ B.carrier, δ ≤ rowLoss A (v+x) := by
  have minimum : ∃ y ∈ B.carrier, ∀ x ∈ B.carrier, rowLoss A (v+y) ≤ rowLoss A (v+x) := by
    cases B with
    | segment o d l hl =>
      have cont : Continuous (fun t : ℝ => rowLoss A (v+(o+t•d))) :=
        (rowLoss_continuous A).comp (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)))
      obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl) cont.continuousOn
      exact ⟨_,⟨t,ht,rfl⟩,fun _ ⟨s,hs,e⟩ => e ▸ hm hs⟩
    | ray o d =>
      obtain ⟨t,ht,hm⟩ := loss_on_ray_has_min A (v+o) d
      refine ⟨_,⟨t,ht,rfl⟩,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      simpa only [add_assoc] using hm s hs
  obtain ⟨y,hy,hm⟩ := minimum
  exact ⟨_,lt_of_le_of_ne (rowLoss_nonneg _ _) (Ne.symm (disj _ hy)),hm⟩
end StraightPiece

end AFStability.Graph
