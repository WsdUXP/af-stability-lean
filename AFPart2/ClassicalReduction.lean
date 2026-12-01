import AFPart2.Endgame
import AFPart2.BodyAF
import AFPart2.SupportOperations

/-! Reducing the background for Theorem B to ordinary AF and the classical
mixed-area and projection facts from Part I. -/

open MeasureTheory
noncomputable section

namespace AFPart2.Geometry

variable {k : ℕ}

private theorem integrable_support {n : ℕ} (X : Body n) (ν : Area n) :
    Integrable (supportFn X) (ν : Measure (Dir n)) := by
  simpa using integrable_eval (atom X) ν

theorem mv_add_of_area {C : Refs k} {Z : Body (k+2)} {ν : Area (k+2)}
    (hν : IsArea C Z ν) (X Y : Body (k+2)) :
    mv C (X+Y) Z = mv C X Z + mv C Y Z := by
  have h := hν (X+Y)
  rw [supportFn_add] at h
  change (∫ u, supportFn X u + supportFn Y u ∂(ν : Measure (Dir (k+2)))) = _ at h
  rw [integral_add (integrable_support X ν) (integrable_support Y ν), hν X, hν Y] at h
  have hn : ((k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_right_inj' hn).mp (by simpa [mul_add] using h.symm)

theorem mv_smul_of_area {C : Refs k} {Z : Body (k+2)} {ν : Area (k+2)}
    (hν : IsArea C Z ν) {t : ℝ} (ht : 0 ≤ t) (X : Body (k+2)) :
    mv C (t•X) Z = t * mv C X Z := by
  have h := hν (t•X)
  rw [supportFn_pos_smul ht] at h
  change (∫ u, t * supportFn X u ∂(ν : Measure (Dir (k+2)))) = _ at h
  rw [integral_const_mul, hν X] at h
  have hn : ((k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_right_inj' hn).mp (by simpa [mul_left_comm] using h.symm)

/-- Integrate one supporting linear functional as a pointwise minorant.
This also handles genuine convex bodies lying outside the origin. -/
theorem mv_nonneg_of_centered_area {C : Refs k} {Z : Body (k+2)} {ν : Area (k+2)}
    (hν : IsArea C Z ν)
    (hcent : ∀ v : Space (k+2), (∫ u, linearFn v u ∂(ν : Measure (Dir (k+2)))) = 0)
    (X : Body (k+2)) : 0 ≤ mv C X Z := by
  obtain ⟨v,hv⟩ := X.nonempty'
  have hlin : Integrable (linearFn v) (ν : Measure (Dir (k+2))) := by
    simpa using integrable_support (pointBody v) ν
  have h := integral_mono hlin (integrable_support X ν) (fun u => inner_le_supportFn X u hv)
  rw [hcent v, hν X] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- Genuine-body AF, centered mixed-area representation, block projection
and spanning support imply the entire geometric background used at the final
assembly. The polarity and virtual-body steps are proved in this project. -/
theorem classicalFacts_of_bodyFacts {C : Refs k} {μ : Area (k+2)}
    (hAF : ∀ X Y, mv C X X * mv C Y Y ≤ (mv C X Y)^2)
    (areas : ∀ X, ∃ ν : Area (k+2), IsArea C X ν ∧ supp ν ⊆ supp μ ∧
      ∀ s : Space (k+2), (∫ u, linearFn s u ∂(ν : Measure (Dir (k+2)))) = 0)
    (projection : ∀ (a : MaxBlock C) (X : Body (k+2)), ∃ c : ℝ,
      ∀ M : Body (k+2), M.carrier ⊆ (blockSpace C a.val : Set _) →
        mv C M X = c * intrinsic C a M)
    (spanning : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤) : ClassicalFacts C μ := by
  refine ⟨?_, ?_, form_symm C, areas, projection, spanning⟩
  · intro L
    obtain ⟨ν,hν,_,hc⟩ := areas L
    exact mv_nonneg_of_centered_area hν hc L
  · intro T hT
    apply primitive_of_body_AF C T _ _ hAF hT
    · intro X Y Z
      obtain ⟨ν,hν,_,_⟩ := areas Z
      exact mv_add_of_area hν X Y
    · intro t ht X Z
      obtain ⟨ν,hν,_,_⟩ := areas Z
      exact mv_smul_of_area hν ht.le X

end AFPart2.Geometry
