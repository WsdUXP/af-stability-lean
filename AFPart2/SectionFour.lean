import AFPart2.Geometry
import AFPart2.Stability

/-! # Section 4 on Euclidean convex bodies

The integral estimates use finite Borel measures on the Euclidean unit sphere.
`IsArea` is characterized on genuine bodies. We extend its identity to every
finite linear combination of support functions. -/

noncomputable section
namespace AFPart2.Geometry
open MeasureTheory Filter
open scoped BigOperators

/-- The joint continuity of the Euclidean inner product and compactness give
continuity of the support function, even for a lower-dimensional body. -/
theorem continuous_supportFn {n : ℕ} (K : Body n) : Continuous (supportFn K) := by
  apply K.isCompact'.continuous_sSup (f := fun u : Dir n => fun x : Space n => inner ℝ x (u : Space n))
  exact continuous_snd.inner (continuous_subtype_val.comp continuous_fst)

/-- All virtual support functions in the concrete model are continuous. -/
theorem continuous_eval {n : ℕ} (f : Virtual n) : Continuous (eval f) := by
  induction f using Finsupp.induction_linear with
  | zero => simpa using (continuous_const : Continuous (fun _ : Dir n => (0:ℝ)))
  | add f g hf hg => simpa using hf.add hg
  | single K a =>
    simpa [eval] using (continuous_const.mul (continuous_supportFn K) :
      Continuous (fun u => a*supportFn K u))

/-- Compactness supplies all integrability used to extend the mixed-area identity. -/
theorem integrable_eval {n : ℕ} (f : Virtual n) (μ : Area n) :
    Integrable (eval f) (μ : Measure (Dir n)) := by
  exact integrableOn_univ.mp ((continuous_eval f).continuousOn.integrableOn_compact isCompact_univ)

theorem virtual_area_representation {k : ℕ} (C : Refs k) (X : Body (k+2))
    (μ : Area (k+2)) (hμ : IsArea C X μ) (f : Virtual (k+2)) :
    ∫ u, eval f u ∂(μ : Measure (Dir (k+2))) = (k+2 : ℕ) * form C f (atom X) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, LinearMap.add_apply,
      integral_add (integrable_eval f μ) (integrable_eval g μ), hf, hg, mul_add]
  | single K a =>
    have hsingle : Finsupp.single K a = a • atom K := by simp [atom]
    rw [hsingle]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, eval_atom,
      form_atom, integral_const_mul, hμ K]
    ring

/-- Restricting a representation to this support gives equality almost everywhere. -/
theorem ae_mem_supp {n : ℕ} (μ : Area n) : ∀ᵐ u ∂(μ : Measure (Dir n)), u ∈ supp μ := by
  exact Measure.support_mem_ae

/-- Lemma `lem:af-estimate` for the concrete mixed-volume polarization. -/
theorem af_estimate_mixedVolume {k : ℕ} (C : Refs k) (T X : Body (k+2)) (g : Virtual (k+2))
    (hs : ∀ u v, form C u v = form C v u) (hT : 0 < mv C T T)
    (haf : Stability.PrimitiveAF (form C) (atom T))
    (hXT : 0 ≤ mv C X T) (hXX : 0 ≤ mv C X X) :
    |form C g (atom X)| ≤ 2 * mv C X T / min 1 (mv C T T) *
      (|form C g (atom T)| + Real.sqrt |form C g g|) := by
  simpa using Stability.af_estimate (form C) (atom T) (atom X) g hs
    (by simpa using hT) haf (by simpa using hXT) (by simpa using hXX)

/-- The body parameter in the stability proposition includes all compact convex
subsets of the closed unit ball. -/
abbrev TestBody (n : ℕ) := {X : Body n // X.carrier ⊆ (ball n).carrier}

def areaError {n : ℕ} (μ : TestBody n → Area n) (f : Virtual n) (X : TestBody n) :=
  ∫ u, |eval f u| ∂((μ X) : Measure (Dir n))

theorem areaError_triangle {n : ℕ} (μ : TestBody n → Area n) (v w : Virtual n) (i : TestBody n) :
    areaError μ (v+w) i ≤ areaError μ v i + areaError μ w i := by
  rw [areaError, areaError, areaError, ← integral_add (integrable_eval v (μ i)).abs (integrable_eval w (μ i)).abs]
  apply integral_mono (integrable_eval (v+w) (μ i)).abs ((integrable_eval v (μ i)).abs.add (integrable_eval w (μ i)).abs)
  intro u
  simpa using abs_add_le (eval v u) (eval w u)

/-- Concrete translation and degenerate functions from polytopal stability.
`D` packages the Section 4 geometric inputs (interpolation and its absolute
value identity, estimates in the primitive PL space, and polytopal equality).
`maximal` is the usual maximal-support inclusion. -/
theorem polytopal_stability_mixedVolume {k : ℕ} (C : Refs k) (R : Body (k+2))
    (μB : Area (k+2)) (μ : TestBody (k+2) → Area (k+2))
    (maximal : ∀ X, supp (μ X) ⊆ supp μB)
    (D : Stability.PolytopalData (Virtual (k+2)) (TestBody (k+2)) (form C)
      (atom (ball _)) (atom R) (fun X => atom X.val) (areaError μ) (fun w => represented C μB (eval w))) :
    ∃ c ≥ (0 : ℝ), ∀ f, form C f (atom (ball _)) = 0 →
      ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ), (∀ a, Degenerate C a (χ a)) ∧
      ∀ X, (∫ u, |eval f u - linearFn s u - ∑ a, χ a u| ∂((μ X) : Measure (Dir (k+2)))) ≤
        c * Real.sqrt (-form C f f) := by
  obtain ⟨c, hc, approx⟩ := Stability.polytopal_stability _ _ _ _ _ _ D
  refine ⟨c, hc, ?_⟩
  intro f hf
  obtain ⟨w, ⟨s, χ, hdeg, hw⟩, hbound⟩ := approx f hf
  refine ⟨s, χ, hdeg, fun X => ?_⟩
  apply le_trans _ (hbound X)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_mem_supp (μ X)] with u hu
  simp only [map_sub, Pi.sub_apply, hw u (maximal X hu)]
  congr 1
  ring

/-- The unit ball has constant support function on the direction sphere. -/
@[simp] theorem supportFn_ball {n : ℕ} (u : Dir n) : supportFn (ball n) u = 1 := by
  have hu : ‖(u : Space n)‖ = 1 := by simp
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(u : Space n), ?_, ?_⟩
    · change (u : Space n) ∈ Metric.closedBall 0 1
      simp [Metric.mem_closedBall]
    · simp [hu]
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa [ball, Metric.mem_closedBall] using hx
    simpa [hu] using (real_inner_le_norm x (u : Space n)).trans (by simpa [hu] using hx')

/-- Exact total mass in terms of mixed volume. -/
theorem area_mass {k : ℕ} {C : Refs k} {X : Body (k+2)} {μ : Area (k+2)} (hμ : IsArea C X μ) :
    (μ : Measure (Dir (k+2))).real Set.univ = (k+2 : ℕ) * mv C (ball _) X := by
  simpa [integral_const] using hμ (ball _)

/-- L¹ is bounded by the mass times a uniform bound. -/
theorem areaError_le_sup_bound {n : ℕ} (μ : TestBody n → Area n) (v : Virtual n)
    (X : TestBody n) (a : ℝ) (h : ∀ u, |eval v u| ≤ a) :
    areaError μ v X ≤ ((μ X) : Measure (Dir n)).real Set.univ * a := by
  calc
    _ ≤ ∫ _ : Dir n, a ∂((μ X) : Measure (Dir n)) :=
      integral_mono (integrable_eval v (μ X)).abs (integrable_const _) h
    _ = _ := by simp

/-- The bounded-mass test family controls every scalar multiple of the fixed
reference polytope, through ordinary continuity on the compact direction sphere. -/
theorem areaError_scale_bound {n : ℕ} (μ : TestBody n → Area n) (R : Body n) {M : ℝ}
    (hM : 0 ≤ M) (hm : ∀ X, ((μ X) : Measure (Dir n)).real Set.univ ≤ M) :
    ∃ b ≥ (0:ℝ), ∀ a X, areaError μ (a • atom R) X ≤ |a| * b := by
  obtain ⟨r, hr⟩ := isCompact_univ.bddAbove_image (continuous_supportFn R).abs.continuousOn
  let r' := max 0 r
  have hr' : 0 ≤ r' := le_max_left _ _
  have hu (u : Dir n) : |supportFn R u| ≤ r' :=
    (hr ⟨u, Set.mem_univ _, rfl⟩).trans (le_max_right _ _)
  refine ⟨M*r', mul_nonneg hM hr', ?_⟩
  intro a X
  have hab := abs_nonneg a
  calc
    _ ≤ ((μ X) : Measure (Dir n)).real Set.univ * (|a| *r') := by
      apply areaError_le_sup_bound
      intro u
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hu u) hab
    _ ≤ M*(|a| *r') := mul_le_mul_of_nonneg_right (hm X) (mul_nonneg hab hr')
    _ = _ := by ring

/-- The maximal-support part of the converse direction of Theorem B: a
virtual function vanishing on that support is in the radical. -/
theorem inRadical_of_zero_on_maximal_support {k : ℕ} (C : Refs k)
    (μB : Area (k+2)) (μ : Body (k+2) → Area (k+2))
    (harea : ∀ X, IsArea C X (μ X)) (maximal : ∀ X, supp (μ X) ⊆ supp μB)
    (v : Virtual (k+2)) (hv : ∀ u ∈ supp μB, eval v u = 0) : AFPart2.inRadical (form C) v := by
  have hatom (X : Body (k+2)) : form C v (atom X) = 0 := by
    have hi := virtual_area_representation C X (μ X) (harea X) v
    have hzero : (∫ u, eval v u ∂((μ X) : Measure (Dir (k+2)))) = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [ae_mem_supp (μ X)] with u hu using hv u (maximal X hu))
    rw [hzero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (by positivity)
  intro w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w g hw hg => simp [hw, hg]
  | single X a =>
    have hsingle : Finsupp.single X a = a • atom X := by simp [atom]
    simp [hsingle, hatom X]

end AFPart2.Geometry
