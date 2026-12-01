import AFPart2.Recentering

/-! Every mixed area measure characterized by support-function testing is
centered. Test it on a singleton and use translation invariance of the
finite-difference polarization. -/

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace AFPart2.Geometry

theorem area_centered_point {k : ℕ} (C : Refs k) (X : Body (k+2))
    (ν : Area (k+2)) (hν : IsArea C X ν) (s : Space (k+2)) :
    (∫ u, linearFn s u ∂(ν : Measure (Dir (k+2)))) = 0 := by
  have hs : mv C (0 : Body (k+2)) X = mv C (pointBody s) X := by
    apply polarization_of_translated
    apply List.Forall₂.cons (show Translated ({0} : Set (Space (k+2))) {s} from ⟨s,by simp⟩)
    apply List.forall₂_of_length_eq_of_get rfl
    intro i h₁ h₂
    exact ⟨0,by simp⟩
  rw [← supportFn_pointBody s, hν (pointBody s), ← hs]
  simpa using (hν (0 : Body (k+2))).symm

end AFPart2.Geometry
