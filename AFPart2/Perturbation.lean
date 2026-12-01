import AFPart2.Radical
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel

/-! # Extension of AF from bodies to virtual directions

The argument is purely algebraic apart from the continuity of a scalar
polynomial at zero. In particular, there is no topology on the space of
virtual bodies in the hypotheses. -/

namespace AFPart2

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An ordinary AF inequality on a cone containing `T,K,L` gives AF for
the virtual direction `K-L`. -/
theorem af_virtual_difference (A : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, A x y = A y x) (C : Set V)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ x ∈ C, t • x ∈ C)
    (hAF : ∀ x ∈ C, ∀ y ∈ C, A x x * A y y ≤ (A x y)^2)
    {T K L : V} (hT : T ∈ C) (hK : K ∈ C) (hL : L ∈ C) :
    A (K-L) (K-L) * A T T ≤ (A (K-L) T)^2 := by
  let g := K-L
  let F : ℝ → ℝ := fun t =>
    (A g (T+t•L))^2 - A g g * A (T+t•L) (T+t•L)
  have hc : Continuous F := by
    dsimp only [F]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have hF (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : t ∈ {r | 0 ≤ F r} := by
    let B := T+t•L
    have hB : B ∈ C := hadd _ hT _ (hsmul _ ht _ hL)
    have hA : B+t•g ∈ C := by
      have hvec : B+t•g = T+t•K := by simp [B, g, smul_sub]
      rw [hvec]
      exact hadd _ hT _ (hsmul _ ht _ hK)
    have hdet := sub_nonneg.mpr (hAF _ hA _ hB)
    have hid : t^2 * F t = (A (B+t•g) B)^2 - A (B+t•g) (B+t•g)*A B B := by
      change t^2*((A g B)^2 - A g g * A B B) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs B g]
      ring
    rw [← hid] at hdet
    exact nonneg_of_mul_nonneg_right hdet (sq_pos_of_pos ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have hz := (closure_minimal hF (isClosed_le continuous_const hc)) hzero
  simpa [F, g] using (sub_nonneg.mp (show 0 ≤ F 0 from hz))

/-- Nonpositivity on a primitive hyperplane follows from the ordinary AF
inequality if every virtual body is a difference of two elements of the cone. -/
theorem primitiveNonpos_of_cone_af (A : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, A x y = A y x) (C : Set V)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ x ∈ C, t • x ∈ C)
    (hAF : ∀ x ∈ C, ∀ y ∈ C, A x x * A y y ≤ (A x y)^2)
    (hgen : ∀ g : V, ∃ K ∈ C, ∃ L ∈ C, g = K-L)
    {T : V} (hT : T ∈ C) (hTT : 0 < A T T) : primitiveNonpos A T := by
  intro g hprim
  obtain ⟨K,hK,L,hL,rfl⟩ := hgen g
  have h := af_virtual_difference A hs C hadd hsmul hAF hT hK hL
  rw [hprim, zero_pow (by decide : 2 ≠ 0)] at h
  exact nonpos_of_mul_nonpos_left h hTT

end AFPart2
