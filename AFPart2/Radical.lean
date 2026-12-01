import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The primitive space and the equality case of Alexandrov–Fenchel

The form is the mixed volume with its last slots fixed. These lemmas use no
finite-dimensionality hypothesis on the vector space of virtual bodies. -/

namespace AFPart2

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The left radical of the mixed-volume pairing. -/
def inRadical (Q : LinearMap.BilinForm ℝ V) (f : V) : Prop := ∀ g, Q f g = 0

/-- Nonpositivity of the form on the primitive hyperplane for `T`. -/
def primitiveNonpos (Q : LinearMap.BilinForm ℝ V) (T : V) : Prop :=
  ∀ g, Q g T = 0 → Q g g ≤ 0

/-- An isotropic vector in the primitive hyperplane annihilates that hyperplane.
The test vector below is chosen to have positive square if `Q f p ≠ 0`. -/
theorem primitive_isotropic_orthogonal (Q : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, Q x y = Q y x) {T f p : V} (hP : primitiveNonpos Q T)
    (hf : Q f T = 0) (hf0 : Q f f = 0) (hp : Q p T = 0) : Q f p = 0 := by
  by_contra h
  let t := (1 - Q p p) / (2 * Q f p)
  have ht : t * (2 * Q f p) = 1 - Q p p := by
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  have hz : Q (p + t • f) T = 0 := by simp [hp, hf]
  have hsq := hP _ hz
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hf0, mul_zero, add_zero, hs p f] at hsq
  linarith only [hsq, ht]

/-- Kernel condition (equation `kernel-condition`), for a symmetric pairing.
In mixed-volume applications the mixed-area representation identifies its
radical with the kernel of the signed mixed-area measure. -/
theorem inRadical_iff (Q : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, Q x y = Q y x) {T f : V} (hT : 0 < Q T T)
    (hP : primitiveNonpos Q T) : inRadical Q f ↔ Q f T = 0 ∧ Q f f = 0 := by
  constructor
  · intro h
    exact ⟨h T, h f⟩
  rintro ⟨hT0, hf0⟩ x
  let a := Q x T / Q T T
  have ha : a * Q T T = Q x T := div_mul_cancel₀ _ hT.ne'
  have hp : Q (x - a • T) T = 0 := by
    simp [ha]
  have hz := primitive_isotropic_orthogonal Q hs hP hT0 hf0 hp
  simpa [hT0] using hz

/-- A radical difference determines its coefficient uniquely when the mixed
pairing is positive. This also covers the a priori possibility `Q L L = 0`. -/
theorem ratio_of_inRadical (Q : LinearMap.BilinForm ℝ V) {K L : V} {a : ℝ}
    (hKL : 0 < Q K L) (hf : inRadical Q (K - a • L)) : a = Q K L / Q L L := by
  have h := hf L
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have hLL : Q L L ≠ 0 := by
    intro he
    rw [he, mul_zero, sub_zero] at h
    exact hKL.ne' h
  exact (eq_div_iff hLL).2 (sub_eq_zero.mp h).symm

/-- The AF equality with positive mixed pairing is equivalent to positive
proportionality modulo the radical. The nonnegative self-pairing of `L` may
vanish in the hypotheses. Its positivity follows at equality. -/
theorem af_eq_iff_exists_radical (Q : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, Q x y = Q y x) {K L : V} (hKL : 0 < Q K L)
    (hLL : 0 ≤ Q L L) (hP : 0 < Q L L → primitiveNonpos Q L) :
    (Q K L) ^ 2 = Q K K * Q L L ↔ ∃ a : ℝ, 0 < a ∧ inRadical Q (K - a • L) := by
  constructor
  · intro he
    have hLne : Q L L ≠ 0 := by
      intro h
      rw [h, mul_zero] at he
      exact (sq_pos_of_pos hKL).ne' he
    have hL := lt_of_le_of_ne hLL hLne.symm
    let a := Q K L / Q L L
    have ha : a * Q L L = Q K L := div_mul_cancel₀ _ hLne
    have hKK : Q K K = a * Q K L := by
      apply (mul_left_inj' hLne).mp
      calc
        Q K K * Q L L = (Q K L) ^ 2 := he.symm
        _ = (a * Q L L) * Q K L := by rw [ha]; ring
        _ = (a * Q K L) * Q L L := by ring
    refine ⟨a, div_pos hKL hL, (inRadical_iff Q hs hL (hP hL)).2 ⟨?_, ?_⟩⟩
    · simp [ha]
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hs L K, ha, hKK]
      ring
  · rintro ⟨a, _, hf⟩
    have h1 := hf K
    have h2 := hf L
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hs L K] at h1 h2
    calc
      (Q K L) ^ 2 = (a * Q L L) * Q K L := by rw [← sub_eq_zero.mp h2]; ring
      _ = Q K K * Q L L := by rw [sub_eq_zero.mp h1]; ring

end AFPart2
