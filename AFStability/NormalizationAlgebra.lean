import AFPart2.BlockFactors
import AFPart2.Symmetry
import AFPart2.Stability

/-! The two normalizations of a primitive virtual body in §1.2 and §2.1. -/
noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry AFPart2.Stability

def virtualTrace (n : ℕ) : Virtual n →ₗ[ℝ] C(Dir n, ℝ) where
  toFun f := ⟨eval f, continuous_eval f⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def oneProjection (Q : Form V) (B b f : V) : V :=
  f - (Q f b / Q B b) • (B - (Q B B / Q B b) • b)

def twoProjection (Q : Form V) (a b f : V) : V :=
  f - (Q f b / Q a b) • a - (Q f a / Q a b) • b

theorem oneProjection_pair (Q : Form V) (B b f : V) (sym : ∀ x y, Q x y = Q y x)
    (hBb : Q B b ≠ 0) (hbb : Q b b = 0) (hf : Q f B = 0) :
    Q (oneProjection Q B b f) B = 0 ∧ Q (oneProjection Q B b f) b = 0 := by
  constructor <;> simp [oneProjection, hf, hbb, sym b B] <;> field_simp <;> simp

theorem oneProjection_square (Q : Form V) (B b f : V) (sym : ∀ x y, Q x y = Q y x)
    (hBb : Q B b ≠ 0) (hbb : Q b b = 0) (hf : Q f B = 0) :
    -Q (oneProjection Q B b f) (oneProjection Q B b f) =
      -Q f f - Q B B * (Q f b)^2 / (Q B b)^2 := by
  simp [oneProjection, hf, sym B f, sym b f, sym b B, hbb]
  field_simp
  ring

theorem twoProjection_pair (Q : Form V) (a b f : V) (sym : ∀ x y, Q x y = Q y x)
    (hab : Q a b ≠ 0) (haa : Q a a = 0) (hbb : Q b b = 0) :
    Q (twoProjection Q a b f) a = 0 ∧ Q (twoProjection Q a b f) b = 0 := by
  constructor <;> simp [twoProjection, haa, hbb, sym b a] <;> field_simp <;> ring

theorem twoProjection_square (Q : Form V) (a b f : V) (sym : ∀ x y, Q x y = Q y x)
    (hab : Q a b ≠ 0) (haa : Q a a = 0) (hbb : Q b b = 0) :
    -Q (twoProjection Q a b f) (twoProjection Q a b f) =
      -Q f f + 2 * Q f a * Q f b / Q a b := by
  simp [twoProjection, sym a f, sym b f, sym b a, haa, hbb]
  field_simp
  ring

/-- Subtracting a correction in the radical preserves the quadratic mixed volume. -/
theorem sub_radical_square (Q : Form V) (sym : ∀ x y, Q x y = Q y x)
    (f r : V) (hr : inRadical Q r) : Q (f-r) (f-r) = Q f f := by
  simp [hr f, hr r, sym f r]

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Equations (4) and (5), with a single constant valid for all primitive inputs. -/
theorem oneProjection_bounds (Q : Form V) (B b : V) (e : V →ₗ[ℝ] U)
    (sym : ∀ x y, Q x y = Q y x) (hBB : 0 < Q B B) (hBb : 0 < Q B b)
    (hbb : Q b b = 0) (haf : PrimitiveAF Q B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f, Q f B = 0 →
      ‖e (f - oneProjection Q B b f)‖ ≤ K * Real.sqrt (-Q f f) ∧
      0 ≤ -Q (oneProjection Q B b f) (oneProjection Q B b f) ∧
      -Q (oneProjection Q B b f) (oneProjection Q B b f) ≤ -Q f f := by
  let d := Q B b
  let t := Q B B / d
  let v := B - t • b
  let A := 2 * Q B b / min 1 (Q B B)
  have hp : 0 ≤ A := div_nonneg (by positivity) (le_min zero_le_one hBB.le)
  refine ⟨A / d * ‖e v‖, mul_nonneg (div_nonneg hp hBb.le) (norm_nonneg _), ?_⟩
  intro f hf
  have hc : |Q f b| ≤ A * Real.sqrt (-Q f f) := by
    simpa [A, sym b B] using af_estimate_primitive Q B b f sym hBB haf
      (show 0 ≤ Q b B by rw [sym]; exact hBb.le) hbb.ge hf
  obtain ⟨hz,_⟩ := oneProjection_pair Q B b f sym hBb.ne' hbb hf
  refine ⟨?_, neg_nonneg.mpr (haf _ hz), ?_⟩
  · have he : f - oneProjection Q B b f = (Q f b / d) • v := by
      simp [oneProjection, v, t, d]
    rw [he, map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hBb]
    calc
      _ ≤ (A * Real.sqrt (-Q f f) / d) * ‖e v‖ := by gcongr
      _ = _ := by ring
  · rw [oneProjection_square Q B b f sym hBb.ne' hbb hf]
    exact sub_le_self _ (div_nonneg (mul_nonneg hBB.le (sq_nonneg _)) (sq_nonneg _))

/-- All positive directions in a form of positive index one have
negative semidefinite orthogonal complements. -/
theorem primitiveAF_of_positive (Q : Form V) (B T : V) (sym : ∀ x y, Q x y = Q y x)
    (haf : PrimitiveAF Q B) (hT : 0 < Q T T) : PrimitiveAF Q T := by
  intro y hy
  have hn : Q T B ≠ 0 := fun h => hT.not_ge (haf T h)
  let z := Q T B • y - Q y B • T
  have h0 : Q z B = 0 := by simp [z,mul_comm]
  have h := haf z h0
  simp [z,hy,sym T y] at h
  by_contra! hpos
  nlinarith [mul_pos (sq_pos_of_ne_zero hn) hpos,
    mul_nonneg (sq_nonneg (Q y B)) hT.le]

/-- Uniform inequalities (10) and (11). The positive test for the normalized
energy is the sum of the two isotropic directions. -/
theorem twoProjection_bounds (Q : Form V) (B a b : V) (e : V →ₗ[ℝ] U)
    (sym : ∀ x y, Q x y = Q y x) (hBB : 0 < Q B B) (hab : 0 < Q a b)
    (haB : 0 ≤ Q a B) (hbB : 0 ≤ Q b B) (haa : Q a a = 0) (hbb : Q b b = 0)
    (haf : PrimitiveAF Q B) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ f, Q f B = 0 →
      ‖e (f - twoProjection Q a b f)‖ ≤ K * Real.sqrt (-Q f f) ∧
      0 ≤ -Q (twoProjection Q a b f) (twoProjection Q a b f) ∧
      -Q (twoProjection Q a b f) (twoProjection Q a b f) ≤ L * (-Q f f) := by
  have haf' := primitiveAF_of_positive Q B (a+b) sym haf (by
    simp [haa,hbb,sym b a]; linarith)
  let A := 2 * Q a B / min 1 (Q B B)
  let D := 2 * Q b B / min 1 (Q B B)
  let c := Q a b
  have ha : 0 ≤ A := div_nonneg (by positivity) (le_min zero_le_one hBB.le)
  have hb : 0 ≤ D := div_nonneg (by positivity) (le_min zero_le_one hBB.le)
  refine ⟨D / c * ‖e a‖ + A / c * ‖e b‖, 1 + 2 * A * D / c, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (div_nonneg hb hab.le) (norm_nonneg _))
      (mul_nonneg (div_nonneg ha hab.le) (norm_nonneg _))
  · exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) hab.le)
  intro f hf
  let s := Real.sqrt (-Q f f)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = -Q f f := Real.sq_sqrt (neg_nonneg.mpr (haf _ hf))
  have hfa : |Q f a| ≤ A * s := af_estimate_primitive Q B a f sym hBB haf haB haa.ge hf
  have hfb : |Q f b| ≤ D * s := af_estimate_primitive Q B b f sym hBB haf hbB hbb.ge hf
  obtain ⟨ha0,hb0⟩ := twoProjection_pair Q a b f sym hab.ne' haa hbb
  have h0 : Q (twoProjection Q a b f) (a+b) = 0 := by rw [map_add, ha0, hb0, zero_add]
  refine ⟨?_, neg_nonneg.mpr (haf' _ h0), ?_⟩
  · have he : f - twoProjection Q a b f = (Q f b / c) • a + (Q f a / c) • b := by
      dsimp [twoProjection,c]; abel
    rw [he, map_add, map_smul, map_smul]
    calc
      _ ≤ ‖(Q f b / c) • e a‖ + ‖(Q f a / c) • e b‖ := norm_add_le _ _
      _ = |Q f b| / c * ‖e a‖ + |Q f a| / c * ‖e b‖ := by
        simp [norm_smul, abs_of_pos hab, c]
      _ ≤ D * s / c * ‖e a‖ + A * s / c * ‖e b‖ := by gcongr
      _ = _ := by dsimp [s]; ring
  · have hprod : Q f a * Q f b ≤ A * D * (-Q f f) := calc
      _ ≤ |Q f a * Q f b| := le_abs_self _
      _ = |Q f a| * |Q f b| := abs_mul _ _
      _ ≤ (A * s) * (D * s) := mul_le_mul hfa hfb (abs_nonneg _) (mul_nonneg ha hs)
      _ = _ := by rw [← hs2]; ring
    rw [twoProjection_square Q a b f sym hab.ne' haa hbb]
    calc
      _ ≤ -Q f f + (2 * (A * D * (-Q f f))) / c := by
        rw [mul_assoc]; gcongr
      _ = _ := by ring

end AFStability
