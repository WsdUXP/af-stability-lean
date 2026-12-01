import AFPart2.BlockFactors
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The atomic tests for a block replacement are obtained by applying the
ordinary Minkowski existence theorem to the sum of the original intrinsic
measure and a positive centered finite-atomic measure. -/

noncomputable section
open Set MeasureTheory
namespace AFPart2.Geometry
variable {k d : ℕ}

/-- The classical surface-area measure of one body, in its own Euclidean
space, specified by its integrals against support functions. -/
def IsSurfaceArea (A : Body d) (ξ : Area d) : Prop :=
  ∀ K : Body d, (∫ u, supportFn K u ∂(ξ : Measure (Dir d))) =
    (d : ℝ) * polarization volume (K.carrier :: List.replicate (d-1) A.carrier)

/-- Standard Minkowski existence in the intrinsic dimension of the block. -/
def SurfaceAreaExistence (d : ℕ) : Prop := ∀ ξ : Area d, supportSpan ξ = ⊤ →
  (∫ u : Dir d, (u : Space d) ∂(ξ : Measure (Dir d))) = 0 →
  ∃ A : Body d, direction A = ⊤ ∧ IsSurfaceArea A ξ

private def oneAtom (u : Dir d) : Area d := ⟨Measure.dirac u,inferInstance⟩

def measureOfWeights (w : Dir d →₀ ℝ) : Area d :=
  ∑ i ∈ w.support, (w i).toNNReal • oneAtom i

theorem integral_measureOfWeights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : Dir d →₀ ℝ) (hw : w ∈ AFPart2.Replacement.nonnegativeWeights (Dir d))
    (g : C(Dir d,E)) :
    ∫ u, g u ∂(measureOfWeights w : Measure (Dir d)) = Finsupp.linearCombination ℝ g w := by
  unfold measureOfWeights
  rw [FiniteMeasure.toMeasure_sum, integral_finset_sum_measure]
  · change (∑ i ∈ w.support, _) = ∑ i ∈ w.support, w i • g i
    apply Finset.sum_congr rfl
    intro i _
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    change (w i).toNNReal • (∫ u, g u ∂Measure.dirac i) = _
    rw [integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ (hw i)]
  · intro i _
    exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def normalVec (d : ℕ) : C(Dir d, Space d) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem dual_centered {μ : Area d}
    (hc : (∫ u : Dir d, (u : Space d) ∂(μ : Measure (Dir d))) = 0)
    (L : Space d →ₗ[ℝ] ℝ) : (∫ u : Dir d, L u ∂(μ : Measure (Dir d))) = 0 := by
  let F : Space d →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have hint := (normalVec d).continuous.integrable_of_hasCompactSupport
    (μ := (μ : Measure (Dir d))) (HasCompactSupport.of_compactSpace _)
  change (∫ u : Dir d, F (u : Space d) ∂(μ : Measure (Dir d))) = 0
  have he := F.integral_comp_comm hint
  change (∫ u : Dir d, F (u : Space d) ∂(μ : Measure (Dir d))) =
    F (∫ u : Dir d, (u : Space d) ∂(μ : Measure (Dir d))) at he
  rw [he,hc,map_zero]

/-- The source of the atomic inequality is a family indexed by actual
full-dimensional bodies. Each square is evaluated against its ordinary
surface-area measure by the critical-measures representation. -/
structure SquareFamily (C D : Refs k) (I : Finset (MaxBlock C)) (a : MaxBlock C)
    (x : Virtual (k+2)) where
  g : C(Dir (blockDim C a),ℝ)
  oldArea : Area (blockDim C a)
  newArea : Area (blockDim C a)
  oldSpan : supportSpan oldArea = ⊤
  oldCentered : (∫ u : Dir (blockDim C a), (u : Space (blockDim C a))
    ∂(oldArea : Measure (Dir (blockDim C a)))) = 0
  newCentered : (∫ u : Dir (blockDim C a), (u : Space (blockDim C a))
    ∂(newArea : Measure (Dir (blockDim C a)))) = 0
  oldZero : (∫ u, g u ∂(oldArea : Measure (Dir (blockDim C a)))) = 0
  newValue : form (partialReplacement C D I) x x =
    ∫ u, g u ∂(newArea : Measure (Dir (blockDim C a)))
  admissible : supp newArea ⊆ supp oldArea
  primitive : AFPart2.primitiveNonpos (form (partialReplacement C D I)) (atom (ball _))
  ambientSquare : 0 < form (partialReplacement C D I) (atom (ball _)) (atom (ball _))
  oldCross : form (partialReplacement C D I) x (criticalBall C a) = 0
  refs : Body (blockDim C a) → Refs k
  unrestricted : ∀ A : Body (blockDim C a), direction A = ⊤ →
    AFPart2.primitiveNonpos (form (refs A)) (atom (ball _)) ∧
    0 < form (refs A) (criticalBall C a) (atom (ball _)) ∧
    form (refs A) x (criticalBall C a) = 0 ∧
    form (refs A) (criticalBall C a) (criticalBall C a) = 0
  representation : ∀ (A : Body (blockDim C a)) (ξ : Area (blockDim C a)), direction A = ⊤ →
    IsSurfaceArea A ξ → form (refs A) x x = ∫ u, g u ∂(ξ : Measure (Dir (blockDim C a)))

/-- The added atomic measure may itself be supported on a proper subspace.
Adding the original measure preserves the full span required by Minkowski. -/
def SquareFamily.toBlockSquareData {C D : Refs k} {I : Finset (MaxBlock C)}
    {a : MaxBlock C} {x : Virtual (k+2)} (Z : SquareFamily C D I a x)
    (minkowski : SurfaceAreaExistence (blockDim C a))
    (hB : 0 < form (partialReplacement C D I) (criticalBall C a) (atom (ball _))) :
    BlockSquareData C D I a x := by
  refine ⟨Z.g,Z.oldArea,Z.newArea,dual_centered Z.oldCentered,dual_centered Z.newCentered,
    Z.oldZero,Z.newValue,Z.admissible,Z.primitive,Z.ambientSquare,hB,Z.oldCross,?_⟩
  intro w hw hz
  let η := measureOfWeights w
  let ξ := Z.oldArea + η
  have hspan : supportSpan ξ = ⊤ := by
    apply top_unique
    rw [← Z.oldSpan]
    apply Submodule.span_mono
    apply Set.image_mono
    change (Z.oldArea : Measure (Dir (blockDim C a))).support ⊆
      ((Z.oldArea + η : Area (blockDim C a)) : Measure (Dir (blockDim C a))).support
    rw [FiniteMeasure.toMeasure_add, Measure.support_add]
    exact subset_union_left
  have addIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (φ : C(Dir (blockDim C a),E)) :
      ∫ u, φ u ∂(ξ : Measure (Dir (blockDim C a))) =
      (∫ u, φ u ∂(Z.oldArea : Measure (Dir (blockDim C a)))) + Finsupp.linearCombination ℝ φ w := by
    change (∫ u, φ u ∂((Z.oldArea + η : Area (blockDim C a)) : Measure (Dir (blockDim C a)))) = _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure, integral_measureOfWeights w hw]
    all_goals exact φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcentered : (∫ u : Dir (blockDim C a), (u : Space (blockDim C a))
      ∂(ξ : Measure (Dir (blockDim C a)))) = 0 := by
    have h := addIntegral (normalVec (blockDim C a))
    change _ = (∫ u : Dir (blockDim C a), (u : Space (blockDim C a))
      ∂(Z.oldArea : Measure (Dir (blockDim C a)))) +
      Finsupp.linearCombination ℝ (fun u : Dir (blockDim C a) => (u : Space (blockDim C a))) w at h
    rwa [Z.oldCentered,hz,add_zero] at h
  obtain ⟨A,hA,hsurf⟩ := minkowski ξ hspan hcentered
  obtain ⟨hpr,hp,hx,hd⟩ := Z.unrestricted A hA
  refine ⟨Z.refs A,hpr,hp,hx,hd,?_⟩
  rw [Z.representation A ξ hA hsurf,addIntegral Z.g,Z.oldZero,zero_add]

theorem simultaneousCorrection_of_classicalBlocks {C : Refs k} (hc : Critical C)
    (positive : MixedVolumeDimensionCriterion k) (factors : BlockFactorInputs C)
    (minkowski : ∀ a : MaxBlock C, SurfaceAreaExistence (blockDim C a))
    (families : ∀ D, anyReplacement C D → ∀ (I : Finset (MaxBlock C)) (a : MaxBlock C) x, a ∈ I →
      AFPart2.inRadical (form (partialReplacement C D (I.erase a))) x →
      Nonempty (SquareFamily C D I a x)) : SimultaneousCorrection C := by
  apply simultaneousCorrection_of_blockGeometry (localCorrection_of_factors hc positive factors)
  intro D hD I a x ha hx
  obtain ⟨Z⟩ := families D hD I a x ha hx
  exact ⟨Z.toBlockSquareData (minkowski a) ((blockBall_tests hc hD positive I).2.2 a)⟩

end AFPart2.Geometry
