import AFPart2.SpectralGap
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Part II, Section 4: primitive mixed-volume estimates

`A` is the symmetric bilinear form obtained by fixing the reference bodies.
The only signature input to `af_estimate` is nonpositivity on the primitive
hyperplane. The statement applies to any real vector space, including the
space of differences of support functions. -/

namespace AFPart2.Stability

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def PrimitiveAF (A : Form V) (T : V) : Prop := ∀ y, A y T = 0 → A y y ≤ 0

/-- The primitive-hyperplane formulation gives the extended AF inequality
with one arbitrary virtual argument. -/
theorem primitive_af_sq (A : Form V) (T : V) (hs : ∀ u v, A u v = A v u)
    (hT : 0 < A T T) (haf : PrimitiveAF A T) (y : V) :
    A T T * A y y ≤ (A y T)^2 := by
  let z := (A T T) • y - (A y T) • T
  have hz : A z T = 0 := by simp [z, mul_comm]
  have h := haf z hz
  simp [z, mul_sub, hs T y] at h
  exact le_of_not_gt fun hh => by nlinarith [mul_pos hT (sub_pos.mpr hh)]

/-- Elementary discriminant argument, including zero leading coefficient. -/
private theorem quadratic_discriminant {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2*t*b + t^2*c) : b^2 ≤ a*c := by
  rcases hc.eq_or_lt with hc | hc
  · subst c
    by_cases hb : b = 0
    · simp [hb]
    · have h' := h (-(a+1)/(2*b))
      have hcancel : 2 * (-(a+1)/(2*b)) * b = -(a+1) := by field_simp
      rw [hcancel, mul_zero, add_zero] at h'
      linarith
  · have h' := mul_nonneg (h (-b/c)) (sq_nonneg c)
    field_simp [hc.ne'] at h'
    nlinarith

/-- Cauchy--Schwarz for the negative of the primitive form, written
without denominators. -/
theorem primitive_cs (A : Form V) (T : V) (hs : ∀ u v, A u v = A v u)
    (hT : 0 < A T T) (haf : PrimitiveAF A T) (g X : V) :
    (A g T * A X T - A T T * A g X)^2 ≤
      ((A g T)^2 - A T T * A g g) * ((A X T)^2 - A T T * A X X) := by
  apply quadratic_discriminant (sub_nonneg.mpr (primitive_af_sq A T hs hT haf X))
  intro t
  have h := primitive_af_sq A T hs hT haf (g + t • X)
  simp [hs X g] at h
  nlinarith

/-- Numerical consequence of the primitive Cauchy--Schwarz inequality. -/
private theorem scalar_estimate {d x b q e c : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (hq : 0 ≤ b^2 - d*q)
    (hcs : (b*x-d*e)^2 ≤ (b^2-d*q)*(x^2-d*c)) :
    |e| ≤ 2*x/min 1 d * (|b| + Real.sqrt |q|) := by
  let D := max 1 d
  let v := Real.sqrt |q|
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv' : v^2 = |q| := Real.sq_sqrt (abs_nonneg _)
  have hD : 1 ≤ D := le_max_left _ _
  have hdD : d ≤ D := le_max_right _ _
  have hdD2 : d ≤ D^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ D by linarith)]
  have hqD : -d*q ≤ (D*v)^2 := calc
    -d*q = d*(-q) := by ring
    _ ≤ d*|q| := mul_le_mul_of_nonneg_left (neg_le_abs q) hd.le
    _ ≤ D^2*|q| := mul_le_mul_of_nonneg_right hdD2 (abs_nonneg q)
    _ = (D*v)^2 := by rw [← hv']; ring
  have hcross : 0 ≤ |b| * (D*v) := by positivity
  have hab : |b|^2 = b^2 := sq_abs _
  have hbnd : b^2-d*q ≤ (|b|+D*v)^2 := by nlinarith
  have hstep : (b*x-d*e)^2 ≤ (x*(|b|+D*v))^2 := calc
    _ ≤ (b^2-d*q)*(x^2-d*c) := hcs
    _ ≤ (b^2-d*q)*x^2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hd.le hc]) hq
    _ ≤ (|b|+D*v)^2*x^2 := mul_le_mul_of_nonneg_right hbnd (sq_nonneg _)
    _ = _ := by ring
  have habs : |b*x-d*e| ≤ x*(|b|+D*v) := by
    have hp : 0 ≤ x*(|b|+D*v) := by positivity
    nlinarith [sq_abs (b*x-d*e), abs_nonneg (b*x-d*e), sq_nonneg (|b*x-d*e| - x*(|b|+D*v))]
  have hvbound : d*|e| ≤ x*(2*|b|+D*v) := calc
    _ = |b*x - (b*x-d*e)| := by rw [sub_sub_cancel, abs_mul, abs_of_pos hd]
    _ ≤ |b*x| + |b*x-d*e| := abs_sub _ _
    _ ≤ |b| *x + x*(|b|+D*v) := by rw [abs_mul, abs_of_nonneg hx]; gcongr
    _ = _ := by ring
  have hbD : |b| ≤ D*|b| := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (abs_nonneg b)]
  have hscaled : d*|e| ≤ 2*x*D*(|b|+v) := calc
    _ ≤ x*(2*|b|+D*v) := hvbound
    _ ≤ x*(2*(D*|b|)+2*(D*v)) := mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ D*v by positivity]) hx
    _ = _ := by ring
  rcases le_total d 1 with hh | hh
  · rw [min_eq_right hh, div_mul_eq_mul_div, le_div_iff₀ hd]
    simpa [D, max_eq_left hh, v, mul_comm, mul_left_comm, mul_assoc] using hscaled
  · rw [min_eq_left hh, div_one]
    have he : d*|e| ≤ d*(2*x*(|b|+v)) := by
      simpa [D, max_eq_right hh, mul_comm, mul_left_comm, mul_assoc] using hscaled
    exact (le_of_mul_le_mul_left he hd)

/-- Lemma `lem:af-estimate`, with the manuscript's explicit constant and
absolute value on the left. The hypotheses on the two body pairings are
mixed-volume nonnegativity. -/
theorem af_estimate (A : Form V) (T X g : V) (hs : ∀ u v, A u v = A v u)
    (hT : 0 < A T T) (haf : PrimitiveAF A T) (hXT : 0 ≤ A X T) (hXX : 0 ≤ A X X) :
    |A g X| ≤ 2*(A X T)/min 1 (A T T) * (|A g T| + Real.sqrt |A g g|) :=
  scalar_estimate hT hXT hXX (sub_nonneg.mpr (primitive_af_sq A T hs hT haf g))
    (primitive_cs A T hs hT haf g X)

/-- Primitive specialization of Lemma 4.1, used for equations (32) and (31). -/
theorem af_estimate_primitive (A : Form V) (T X g : V) (hs : ∀ u v, A u v = A v u)
    (hT : 0 < A T T) (haf : PrimitiveAF A T) (hXT : 0 ≤ A X T) (hXX : 0 ≤ A X X)
    (hg : A g T = 0) :
    |A g X| ≤ (2*(A X T)/min 1 (A T T)) * Real.sqrt (-A g g) := by
  simpa [hg, abs_of_nonpos (haf g hg)] using af_estimate A T X g hs hT haf hXT hXX

/-- The two nonnegative energies in the polytopal interpolation argument.
The two orthogonality hypotheses follow from interpolation at facet normals. -/
theorem interpolation_split (A : Form V) (R f p : V) (hs : ∀ u v, A u v = A v u)
    (hR : 0 < A R R) (haf : PrimitiveAF A R)
    (heR : A (f-p) R = 0) (hep : A (f-p) p = 0) :
    let a := A f R / A R R
    A (p - a • R) R = 0 ∧ 0 ≤ -A (f-p) (f-p) ∧ 0 ≤ -A (p-a • R) (p-a • R) ∧
    -A (f-p) (f-p) + -A (p-a • R) (p-a • R) = (A f R)^2 / A R R - A f f := by
  dsimp only
  let a := A f R / A R R
  have ha : a * A R R = A f R := div_mul_cancel₀ _ hR.ne'
  have heR' : A f R = A p R := by simpa using sub_eq_zero.mp (show A f R - A p R = 0 by simpa using heR)
  have hep' : A f p = A p p := sub_eq_zero.mp (by simpa using hep)
  have hpR : A (p - a • R) R = 0 := by simp [ha, heR']
  refine ⟨hpR, neg_nonneg.mpr (haf _ heR), neg_nonneg.mpr (haf _ hpR), ?_⟩
  change -A (f - p) (f - p) + -A (p - a • R) (p - a • R) = _
  have hsq : (A f R)^2 / A R R = a * A f R := by dsimp [a]; ring
  rw [hsq]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hs p f, hs R p, ← heR', hep', ha]
  ring

/-- If a nonnegative energy splits in two, controlling the scalar correction
controls each square-root error with the same constant. -/
theorem interpolation_energy_bounds {d E E₁ E₂ t c : ℝ} (hd : 0 < d)
    (hE : 0 ≤ E) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂)
    (ht : |t| ≤ c*Real.sqrt E) (hsplit : E₁+E₂ = t^2/d+E) :
    Real.sqrt E₁ ≤ Real.sqrt (1+c^2/d)*Real.sqrt E ∧
    Real.sqrt E₂ ≤ Real.sqrt (1+c^2/d)*Real.sqrt E := by
  have hcs : t^2 ≤ c^2*E := calc
    _ = |t|^2 := (sq_abs _).symm
    _ ≤ (c*Real.sqrt E)^2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt hE]
  have htot : E₁ + E₂ ≤ (1+c^2/d)*E := calc
    _ = t^2/d+E := hsplit
    _ ≤ (c^2*E)/d+E := by gcongr
    _ = _ := by ring
  have hpos : 0 ≤ 1+c^2/d := by positivity
  rw [← Real.sqrt_mul hpos]
  exact ⟨Real.sqrt_le_sqrt (by linarith only [htot,h₂]),
    Real.sqrt_le_sqrt (by linarith only [htot,h₁])⟩

/-- Data used in the polytopal argument. `test i` ranges over convex bodies in
 the ball. `err v i` is the integral of the absolute support function of `v`
 against the mixed area measure indexed by `test i`. `Rep w` means agreement
 on the maximal support with a translation plus one degenerate term per block.

 The interpolant is characterized here by its two moment identities.
 `gap` is the finite-dimensional spectral-gap estimate in the PL space.
 `classify` is the polytopal equality theorem. -/
structure PolytopalData (V I : Type*) [AddCommGroup V] [Module ℝ V]
    (A : Form V) (B R : V) (test : I → V) (err : V → I → ℝ) (Rep : V → Prop) where
  symm : ∀ u v, A u v = A v u
  BB : 0 < A B B
  RR : 0 < A R R
  RB : 0 ≤ A R B
  afB : PrimitiveAF A B
  afR : PrimitiveAF A R
  XX : ∀ i, 0 ≤ A (test i) (test i)
  XR : ∀ i, 0 ≤ A (test i) R
  monotone_R : ∀ i, A (test i) R ≤ A B R
  dimension : ℝ
  dimension_nonneg : 0 ≤ dimension
  PL : Submodule ℝ V
  R_mem : R ∈ PL
  matchesNormals : V → V → Prop
  interpolate : ∀ f, ∃ p ∈ PL, matchesNormals f p ∧ A (f-p) R = 0 ∧ A (f-p) p = 0
  /-- For functions vanishing at the interpolation normals, taking the pointwise
  absolute value preserves self energy, orthogonality, and gives the L¹ integral. -/
  abs_interpolant : ∀ f p, p ∈ PL → matchesNormals f p →
    ∃ v, A v R = 0 ∧ A v v = A (f-p) (f-p) ∧ ∀ i, err (f-p) i = dimension * A v (test i)
  err_triangle : ∀ v w i, err (v+w) i ≤ err v i + err w i
  bound_R : ℝ
  bound_R_nonneg : 0 ≤ bound_R
  err_scale_R : ∀ a i, err (a • R) i ≤ |a| *bound_R
  gap_constant : ℝ
  gap_nonneg : 0 ≤ gap_constant
  gap : ∀ v ∈ PL, A v R = 0 → ∃ w, A w R = 0 ∧ A w w = 0 ∧
    ∀ i, err (v-w) i ≤ gap_constant * Real.sqrt (-A v v)
  classify : ∀ w, A w R = 0 → A w w = 0 → Rep w

/-- Proposition `prop:polytopal-stability` in its analytic form. The one
constant and the one representing vector both work for all test bodies.
The hypotheses isolate the normal-fan, measure and finite-dimensional inputs. -/
theorem polytopal_stability {I : Type*} (A : Form V) (B R : V) (test : I → V)
    (err : V → I → ℝ) (Rep : V → Prop) (D : PolytopalData V I A B R test err Rep) :
    ∃ C ≥ (0 : ℝ), ∀ f, A f B = 0 → ∃ w, Rep w ∧
      ∀ i, err (f-w) i ≤ C * Real.sqrt (-A f f) := by
  let c := 2 * A R B / min 1 (A B B)
  let b := 2 * A B R / min 1 (A R R)
  let H := Real.sqrt (1 + c^2 / A R R)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) D.RB) (le_min (by norm_num) D.BB.le)
  have hbR : 0 ≤ A B R := D.symm B R ▸ D.RB
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by norm_num) hbR) (le_min (by norm_num) D.RR.le)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hdim := D.dimension_nonneg
  have hbd := D.bound_R_nonneg
  have hgap := D.gap_nonneg
  have hRR := D.RR
  refine ⟨D.dimension*b*H + c/A R R*D.bound_R + D.gap_constant*H, by positivity, ?_⟩
  intro f hf
  obtain ⟨p, hp, hnormals, heR, hep⟩ := D.interpolate f
  let a := A f R / A R R
  let v := p - a • R
  obtain ⟨hvR, h₁, h₂, hsplit⟩ := interpolation_split A R f p D.symm D.RR D.afR heR hep
  have hE := neg_nonneg.mpr (D.afB _ hf)
  have ht := af_estimate_primitive A B R f D.symm D.BB D.afB D.RB D.RR.le hf
  change |A f R| ≤ c * Real.sqrt (-A f f) at ht
  obtain ⟨h₁',h₂'⟩ := interpolation_energy_bounds D.RR hE h₁ h₂ ht hsplit
  change Real.sqrt (-A v v) ≤ H * Real.sqrt (-A f f) at h₂'
  obtain ⟨w, hwR, hww, hw⟩ := D.gap v (D.PL.sub_mem hp (D.PL.smul_mem a D.R_mem)) hvR
  refine ⟨w, D.classify w hwR hww, ?_⟩
  intro i
  obtain ⟨u, huR, huu, hu⟩ := D.abs_interpolant f p hp hnormals
  have h0 := af_estimate_primitive A R (test i) u D.symm D.RR D.afR (D.XR i) (D.XX i) huR
  rw [huu] at h0
  have hcoef : 2 * A (test i) R / min 1 (A R R) ≤ b := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (D.monotone_R i) (by norm_num))
      (le_min (by norm_num) D.RR.le)
  have herror : err (f-p) i ≤ D.dimension * b * H * Real.sqrt (-A f f) := calc
    _ = D.dimension * A u (test i) := hu i
    _ ≤ D.dimension * |A u (test i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hdim
    _ ≤ D.dimension * (b * (H * Real.sqrt (-A f f))) := by
      apply mul_le_mul_of_nonneg_left _ hdim
      exact h0.trans (mul_le_mul hcoef h₁' (Real.sqrt_nonneg _) hb)
    _ = _ := by ring
  have hscale : |a| ≤ c / A R R * Real.sqrt (-A f f) := calc
    _ = |A f R| / A R R := by simp [a, abs_div, abs_of_pos D.RR]
    _ ≤ (c*Real.sqrt (-A f f)) / A R R := div_le_div_of_nonneg_right ht D.RR.le
    _ = _ := by ring
  have hmid := (D.err_scale_R a i).trans (mul_le_mul_of_nonneg_right hscale hbd)
  have hend := (hw i).trans (mul_le_mul_of_nonneg_left h₂' hgap)
  have hid : f - w = (f-p) + (a • R + (v-w)) := by dsimp [v]; abel
  rw [hid]
  have hsum := D.err_triangle (f-p) (a • R + (v-w)) i
  have hsum' := D.err_triangle (a • R) (v-w) i
  linarith only [hsum, hsum', herror, hmid, hend]

/-- Supplies `PolytopalData.gap` from an actual finite-dimensional normed
model of the primitive PL functions. Only the elementary embedding estimate
from the chosen norm into the test measures' L¹ seminorms is required. -/
theorem gap_of_finite_primitive_model {P I : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (A : Form V) (R : V)
    (PL : Submodule ℝ V) (j : P →ₗ[ℝ] V) (err : V → I → ℝ)
    (hs : ∀ u v, A u v = A v u) (haf : PrimitiveAF A R)
    (primitive : ∀ p, A (j p) R = 0)
    (covers : ∀ v ∈ PL, A v R = 0 → ∃ p, j p = v)
    (m : ℝ) (hm : 0 ≤ m) (L1_bound : ∀ p i, err (j p) i ≤ m*‖p‖) :
    ∃ G ≥ (0:ℝ), ∀ v ∈ PL, A v R = 0 → ∃ w, A w R = 0 ∧ A w w = 0 ∧
      ∀ i, err (v-w) i ≤ G * Real.sqrt (-A v v) := by
  let F := -(A.compl₁₂ j j)
  have heval (p q : P) : F p q = -A (j p) (j q) := rfl
  have hsym (p q : P) : F p q = F q p := by rw [heval, heval, hs]
  have hpos (p : P) : 0 ≤ F p p := by rw [heval]; exact neg_nonneg.mpr (haf _ (primitive p))
  obtain ⟨C, hC, hgap⟩ := bilinear_kernel_correction F hsym hpos
  refine ⟨m * Real.sqrt C, by positivity, ?_⟩
  intro v hpl hp
  obtain ⟨p, rfl⟩ := covers v hpl hp
  obtain ⟨w, hw, hnorm⟩ := hgap p
  have hw0 : A (j w) (j w) = 0 := by simpa [heval] using hw w
  refine ⟨j w, primitive w, hw0, fun i => ?_⟩
  have sqbound := Real.le_sqrt_of_sq_le hnorm
  rw [Real.sqrt_mul hC.le, heval] at sqbound
  rw [← j.map_sub]
  calc
    _ ≤ m*‖p-w‖ := L1_bound _ _
    _ ≤ m*(Real.sqrt C * Real.sqrt (-A (j p) (j p))) :=
      mul_le_mul_of_nonneg_left sqbound hm
    _ = _ := by ring

end AFPart2.Stability
