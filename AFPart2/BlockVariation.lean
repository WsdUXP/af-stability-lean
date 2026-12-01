import AFPart2.AtomicReplacement
import AFPart2.ClassicalReduction

/-! Construct the one-block tests from a geometric variation independent of
an equality vector, genuine-body AF, and the usual rank positivity test. -/
noncomputable section
open Set MeasureTheory
namespace AFPart2.Geometry
variable {k : ℕ}

/-- Overwrite precisely the indices in a specified block. -/
def overwriteBlock (T : Refs k) {C : Refs k} (a : MaxBlock C) (A : Body (k+2)) : Refs k :=
  fun i => if i ∈ a.val then A else T i

private theorem overwrite_spaces {C T : Refs k} (hc : Critical C)
    (grow : ∀ i, direction (C i) ≤ direction (T i))
    (fixed : ∀ b : MaxBlock C, blockSpace T b.val = blockSpace C b.val)
    (a : MaxBlock C) (A : Body (k+2)) (hA : direction A = blockSpace C a.val) :
    (∀ i, direction (C i) ≤ direction (overwriteBlock T a A i)) ∧
    (∀ b : MaxBlock C, blockSpace (overwriteBlock T a A) b.val = blockSpace C b.val) := by
  classical
  have newGrow (i) : direction (C i) ≤ direction (overwriteBlock T a A i) := by
    by_cases hi : i ∈ a.val
    · rw [overwriteBlock,if_pos hi,hA]
      exact le_iSup₂_of_le i hi le_rfl
    · simpa [overwriteBlock,hi] using grow i
  refine ⟨newGrow,?_⟩
  intro b
  apply le_antisymm _ (iSup₂_mono fun i _ => newGrow i)
  apply iSup₂_le
  intro i hi
  by_cases ha : i ∈ a.val
  · have hab := maxBlock_eq_of_common_index hc a b ha hi
    subst b
    rw [overwriteBlock,if_pos ha,hA]
    exact le_rfl
  · rw [overwriteBlock,if_neg ha]
    change direction (T i) ≤ blockSpace C b.val
    rw [← fixed]
    exact le_iSup₂_of_le i hi le_rfl

private theorem mixedBall_positive {C T : Refs k} (hc : Critical C)
    (positive : MixedVolumeDimensionCriterion k) (grow : ∀ i, direction (C i) ≤ direction (T i)) :
    0 < mv T (ball _) (ball _) := by
  apply (positive _ _ _).2.mpr
  intro J
  have hcard := Finset.card_le_univ J
  simp only [Fintype.card_fin] at hcard
  rw [direction_ball, sup_top_eq, sup_top_eq, finrank_top, finrank_euclideanSpace_fin]
  have h : J.card ≤ Module.finrank ℝ (blockSpace T J) := by
    by_cases hJ : J.Nonempty
    · exact (Nat.le_succ _).trans ((hc J hJ).trans (Submodule.finrank_mono
        (iSup₂_mono (fun i (_ : i ∈ J) => grow i) : blockSpace C J ≤ blockSpace T J)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]
  exact ⟨h,by omega,by omega,by omega⟩

private theorem primitiveAtBall (T : Refs k)
    (areas : ∀ X : Body (k+2), ∃ μ, IsArea T X μ)
    (hAF : ∀ X Y, mv T X X * mv T Y Y ≤ (mv T X Y)^2)
    (hB : 0 < mv T (ball _) (ball _)) : AFPart2.primitiveNonpos (form T) (atom (ball _)) := by
  apply primitive_of_body_AF _ _ _ _ hAF hB
  · intro X Y Z
    obtain ⟨μ,hμ⟩ := areas Z
    exact mv_add_of_area hμ X Y
  · intro t ht X Z
    obtain ⟨μ,hμ⟩ := areas Z
    exact mv_smul_of_area hμ ht.le X

/-- Part I geometric data for replacing a block, uniform in both virtual
arguments. The restrictions on moments and supports are in the orthonormal
coordinates of that block. The proportionality of the mixed form with one
block-ball argument is the block projection formula. -/
structure BlockVariation (C D : Refs k) (I : Finset (MaxBlock C)) (a : MaxBlock C)
    (T₀ : Refs k) where
  embed : Body (blockDim C a) → Body (k+2)
  direction_embed : ∀ A, direction A = ⊤ → direction (embed A) = blockSpace C a.val
  oldArea : Area (blockDim C a)
  newArea : Area (blockDim C a)
  span : supportSpan oldArea = ⊤
  oldCentered : (∫ u : Dir (blockDim C a), (u : Space (blockDim C a))
    ∂(oldArea : Measure (Dir (blockDim C a)))) = 0
  newCentered : (∫ u : Dir (blockDim C a), (u : Space (blockDim C a))
    ∂(newArea : Measure (Dir (blockDim C a)))) = 0
  admissible : supp newArea ⊆ supp oldArea
  oneBall : ∃ t : ℝ, ∀ z : Virtual (k+2), form (partialReplacement C D I) z (criticalBall C a) =
    t * form T₀ z (criticalBall C a)
  oneBallUnrestricted : ∀ A, direction A = ⊤ → ∃ t : ℝ, ∀ z : Virtual (k+2),
    form (overwriteBlock T₀ a (embed A)) z (criticalBall C a) = t * form T₀ z (criticalBall C a)
  mixedIntegral : ∀ z y : Virtual (k+2), ∃ g : C(Dir (blockDim C a),ℝ),
    form T₀ z y = (∫ u, g u ∂(oldArea : Measure (Dir (blockDim C a)))) ∧
    form (partialReplacement C D I) z y = (∫ u, g u ∂(newArea : Measure (Dir (blockDim C a)))) ∧
    ∀ A (ξ : Area (blockDim C a)), direction A = ⊤ → IsSurfaceArea A ξ →
      form (overwriteBlock T₀ a (embed A)) z y = ∫ u, g u ∂(ξ : Measure (Dir (blockDim C a)))

/-- Proposition sim with equality-free classical inputs. Its only input
depending on a pair of virtual bodies is their common intrinsic-measure
integrand from Lemma critical-measures, for every pair. -/
theorem simultaneousCorrection_of_variations {C : Refs k} (hc : Critical C)
    (positive : MixedVolumeDimensionCriterion k) (factors : BlockFactorInputs C)
    (hAF : ∀ (T : Refs k) X Y, mv T X X * mv T Y Y ≤ (mv T X Y)^2)
    (minkowski : ∀ a : MaxBlock C, SurfaceAreaExistence (blockDim C a))
    (variation : ∀ (D : Refs k), anyReplacement C D → ∀ (I : Finset (MaxBlock C))
      (a : MaxBlock C), a ∈ I →
      Nonempty (BlockVariation C D I a (partialReplacement C D (I.erase a)))) :
    SimultaneousCorrection C := by
  apply simultaneousCorrection_of_classicalBlocks hc positive factors minkowski
  intro D hD I a x ha hx
  let T₀ := partialReplacement C D (I.erase a)
  obtain ⟨V⟩ := variation D hD I a ha
  obtain ⟨g,hg0,hg₁,hgA⟩ := V.mixedIntegral x x
  have ho := partialReplacement_spaces hc hD (I.erase a)
  have hn := partialReplacement_spaces hc hD I
  have hB := mixedBall_positive hc positive hn.1
  have hprim := primitiveAtBall _ (factors.areas _) (hAF _) hB
  refine ⟨⟨g,V.oldArea,V.newArea,V.span,V.oldCentered,V.newCentered,
    hg0.symm.trans (hx x),hg₁,V.admissible,hprim,by simpa using hB,?_,
    fun A => overwriteBlock T₀ a (V.embed A),?_,hgA⟩⟩
  · obtain ⟨t,ht⟩ := V.oneBall
    rw [ht,hx,mul_zero]
  · intro A hA
    let T := overwriteBlock T₀ a (V.embed A)
    have hspaces := overwrite_spaces hc ho.1 ho.2 a _ (V.direction_embed A hA)
    have ht := blockBall_tests_of_spaces hc positive hspaces.1 hspaces.2
    have hp := primitiveAtBall T (factors.areas T) (hAF T) (mixedBall_positive hc positive hspaces.1)
    refine ⟨hp,ht.2.2 a,?_,ht.1 a⟩
    obtain ⟨t,h⟩ := V.oneBallUnrestricted A hA
    rw [h,hx,mul_zero]

end AFPart2.Geometry
