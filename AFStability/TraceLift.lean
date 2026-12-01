import AFStability.NormalizationAlgebra
import AFStability.Gluing
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Uniform lifting of the finite trace in Lemma 1.8. The trace space is the
image of the common primitive space, so no extension assumption is needed. -/
noncomputable section
open Set MeasureTheory Topology
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFPart2.Stability
variable {n : ℕ} {ι : Type*}

def restriction {U : Type*} (u : U → Dir n) : Virtual n →ₗ[ℝ] (U → ℝ) where
  toFun f i := eval f (u i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Two applications of uniform boundedness bound the norms of the restricted
bilinear forms using only boundedness for each pair of fixed test functions. -/
private theorem uniform_quadratic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (B : ι → Form F)
    (test : ∀ x y, ∃ M : ℝ, ∀ i, |B i x y| ≤ M) :
    ∃ M ≥ (0 : ℝ), ∀ i x, |B i x x| ≤ M * ‖x‖^2 := by
  let L (i : ι) : F →L[ℝ] (F →L[ℝ] ℝ) :=
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ)).toLinearMap.comp (B i)).toContinuousLinearMap
  have bound (x : F) : ∃ C : ℝ, ∀ i, ‖L i x‖ ≤ C := by
    apply banach_steinhaus (g := fun i => L i x)
    intro y
    simpa [L,Real.norm_eq_abs] using test x y
  obtain ⟨C,hC⟩ := banach_steinhaus bound
  refine ⟨max C 0,le_max_right _ _,fun i x => ?_⟩
  have h1 := (L i x).le_opNorm x
  have h2 := (L i).le_opNorm x
  change ‖L i x x‖ ≤ _
  calc
    _ ≤ ‖L i x‖*‖x‖ := h1
    _ ≤ (‖L i‖*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ (max C 0 * ‖x‖)*‖x‖ := by gcongr; exact (hC i).trans (le_max_left _ _)
    _ = _ := by ring

/-- Equations (27) and (28) for *all* replacement forms at once. -/
theorem uniformTraceLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (P : Submodule ℝ (Virtual n)) (R : Virtual n →ₗ[ℝ] F)
    (Q : ι → Form (Virtual n)) (test : ∀ x y, ∃ M : ℝ, ∀ i, |Q i x y| ≤ M) :
    ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ g ∈ P, ∃ h ∈ P,
      R h = R g ∧ ‖virtualTrace n h‖ ≤ A * ‖R g‖ ∧
        ∀ i, |Q i h h| ≤ B * ‖R g‖^2 := by
  let T := R.domRestrict P
  have sur : T.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨b,t,ht⟩
    exact ⟨t,Subtype.ext ht⟩
  obtain ⟨S,hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective sur
  let L := P.subtype.comp S
  let N := ((virtualTrace n).comp L).toContinuousLinearMap
  obtain ⟨B,hB,hQ⟩ := uniform_quadratic (fun i => (Q i).compl₁₂ L L)
    (fun x y => test (L x) (L y))
  refine ⟨‖N‖,norm_nonneg N,B,hB,fun g hg => ?_⟩
  let b := T.rangeRestrict ⟨g,hg⟩
  refine ⟨L b,(S b).property,?_,N.le_opNorm b,fun i => hQ i b⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hS b)

def traceDistance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : Virtual n →ₗ[ℝ] F) (W : Submodule ℝ (Virtual n)) (g : Virtual n) : ℝ :=
  Metric.infDist (R g) (W.map R : Set F)

/-- The infimum in the trace-coercivity estimate is attained. -/
theorem traceDistance_attained {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (R : Virtual n →ₗ[ℝ] F) (W : Submodule ℝ (Virtual n)) (g : Virtual n) :
    ∃ w ∈ W, traceDistance R W g = ‖R (g-w)‖ := by
  obtain ⟨y,⟨w,hw,hy⟩,he⟩ := (W.map R).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(W.map R).zero_mem⟩ (R g)
  exact ⟨w,hw,by simpa [traceDistance,dist_eq_norm,← hy] using he⟩

end AFStability.OneBlock
