import AFPart2.FanLifting
import AFPart2.ApproximateOriginal

/-! The current-stage mass and pairing are consequences of the finite support
of the genuine mixed area measure and the simple-fan interpolation map. -/
noncomputable section
open MeasureTheory Set
namespace AFPart2.Geometry.Stages
open Geometry
variable {k n : ℕ}

/-- Interpolation of arbitrary finite data already forces all listed
directions to be distinct. -/
theorem Fan.injective (F : Fan k) (j : ℕ) : Function.Injective (F.u j) := by
  intro i i' heq
  by_contra h
  let v : Fin (F.N j) → ℝ := Pi.single i 1
  have hi := F.interpolates j v i
  have hi' := F.interpolates j v i'
  rw [heq,hi'] at hi
  have he : i' = i := by simpa [v,Pi.single_apply] using hi
  exact h he.symm

/-- Exact quadrature of a finite measure supported by distinct indexed
points. In particular zero-mass facets cause no exception. -/
theorem integral_finite_normals {ι : Type*} [Fintype ι] (u : ι → Dir n)
    (hu : Function.Injective u) (μ : Area n) (hs : supp μ ⊆ Set.range u) (f : Dir n → ℝ) :
    ∫ v, f v ∂(μ : Measure (Dir n)) = ∑ i, (μ : Measure (Dir n)).real {u i} * f (u i) := by
  classical
  let ρ := (μ : Measure (Dir n))
  let g := fun i => ({u i} : Set (Dir n)).indicator (fun _ => f (u i))
  have eq (v : Dir n) (hv : v ∈ supp μ) : f v = ∑ i, g i v := by
    obtain ⟨i,rfl⟩ := hs hv
    rw [Finset.sum_eq_single i]
    · simp [g]
    · intro a _ ha
      exact Set.indicator_of_notMem (by simpa using (hu.ne ha.symm)) _
    · simp
  have hi (i : ι) : Integrable (g i) ρ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  calc
    _ = ∫ v, ∑ i, g i v ∂ρ := integral_congr_ae ((ae_mem_supp μ).mono eq)
    _ = ∑ i, ∫ v, g i v ∂ρ := integral_finset_sum _ (fun i _ => hi i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator_const _ (measurableSet_singleton _)

/-- Current-stage fields of RawFacetGeometry, with weights equal to actual
singleton masses. The support input is the usual facet support of the
polytopal mixed area measure. -/
theorem stage_weights {F : Fan k} (j : ℕ) (D : Refs k)
    (G : NormalConeGenerators (F.R j)) (pl : ∀ y, PL (F.R j) (eval (F.L j y)))
    (μ : Body (k+2) → Area (k+2)) (ha : ∀ X, IsArea D X (μ X))
    (hs : supp (μ (F.R j)) ⊆ Set.range (F.u j)) :
    let w := fun i => (μ (F.R j) : Measure (Dir (k+2))).real {F.u j i}
    (∀ i, 0 ≤ w i) ∧ (∀ x, Q D x (atom (F.R j)) = ∑ i, w i * F.ev j x i) ∧
    (∀ x y, Q D x (F.L j y) = Q D (F.L j (F.ev j x)) (F.L j y)) := by
  refine ⟨fun _ => measureReal_nonneg,?_,?_⟩
  · intro x
    exact (virtual_area_representation D _ _ (ha _) x).symm.trans
      (integral_finite_normals (F.u j) (F.injective j) (μ (F.R j)) hs (eval x))
  · intro x y
    have hdiff : form D (x - F.L j (F.ev j x)) (F.L j y) = 0 := by
      apply facet_pairing_from_generated_fan D G μ ha
        (fun z hz => zeroEval_radical_of_areas D (fun X => ⟨μ X,ha X⟩) z hz) _ (pl y)
      intro u hu
      obtain ⟨i,rfl⟩ := hs hu
      simp only [map_sub,Pi.sub_apply,F.interpolates]
      exact sub_self _
    have he : form D x (F.L j y) = form D (F.L j (F.ev j x)) (F.L j y) :=
      sub_eq_zero.mp (by simpa using hdiff)
    exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) he

end AFPart2.Geometry.Stages
