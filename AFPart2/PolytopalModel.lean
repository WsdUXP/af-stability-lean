import AFPart2.VirtualLattice
import AFPart2.BodyAF
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Geometric inputs for the Section 4 stability proposition

In the normal fan of a simple common refinement `R`, primitive PL functions
form a finite-dimensional real vector space. `FanPresentation` records that
construction. No stability, norm coercivity, or error estimate is assumed.
The proof chooses coordinates on its primitive hyperplane and bounds the
supremum norm by the operator norm of its evaluation map. -/

noncomputable section
namespace AFPart2.Geometry
open MeasureTheory Filter Set

structure FanPresentation {k : ℕ} (C : Refs k) (R : Body (k+2)) (ν : Area (k+2)) where
  PL : Submodule ℝ (Virtual (k+2))
  finite : FiniteDimensional ℝ PL
  contains : atom R ∈ PL
  interpolate : ∀ f, ∃ p ∈ PL, EqOn (eval f) (eval p) (supp ν)
  /-- In a common normal fan, signed area pairings for PL functions are supported
  on the facet directions of the refining polytope carrying `ν`. -/
  facet_pairing : ∀ p ∈ PL, ∀ v, (∀ u ∈ supp ν, eval v u = 0) → form C v p = 0

private def continuousEvalMap {n : ℕ} : Virtual n →ₗ[ℝ] C(Dir n, ℝ) where
  toFun f := ⟨eval f, continuous_eval f⟩
  map_add' f g := by ext; simp
  map_smul' t f := by ext; simp

/-- Uniform test-measure gap from finite dimensionality alone. The model uses
coordinates on the primitive hyperplane, so no norm or topology on the free
space of virtual bodies is needed. -/
theorem fan_gap {k : ℕ} (C : Refs k) (R : Body (k+2)) (ν : Area (k+2))
    (fan : FanPresentation C R ν) (μ : TestBody (k+2) → Area (k+2))
    (prim : Stability.PrimitiveAF (form C) (atom R)) (M : ℝ) (hM : 0 ≤ M)
    (hmass : ∀ X, ((μ X) : Measure (Dir (k+2))).real univ ≤ M) :
    ∃ G ≥ (0 : ℝ), ∀ v ∈ fan.PL, form C v (atom R) = 0 → ∃ w,
      form C w (atom R) = 0 ∧ form C w w = 0 ∧
      ∀ X, areaError μ (v-w) X ≤ G * Real.sqrt (-form C v v) := by
  letI := fan.finite
  let W := fan.PL ⊓ ((form C).flip (atom R)).ker
  letI : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le (show W ≤ fan.PL from inf_le_left)
  let P := Fin (Module.finrank ℝ W) → ℝ
  letI : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  let e : W ≃ₗ[ℝ] P := (Module.finBasis ℝ W).equivFun
  let j : P →ₗ[ℝ] Virtual (k+2) := W.subtype.comp e.symm.toLinearMap
  let L : P →L[ℝ] C(Dir (k+2), ℝ) := LinearMap.toContinuousLinearMap (continuousEvalMap.comp j)
  have primitive (p : P) : form C (j p) (atom R) = 0 := (e.symm p).property.2
  have covers (v : Virtual (k+2)) (hp : v ∈ fan.PL) (hv : form C v (atom R) = 0) : ∃ p, j p = v := by
    let w : W := ⟨v,hp,hv⟩
    exact ⟨e w, congrArg Subtype.val (e.symm_apply_apply w)⟩
  have hsup (p : P) (u : Dir (k+2)) : |eval (j p) u| ≤ ‖L‖ * ‖p‖ :=
    ((L p).norm_coe_le_norm u).trans (L.le_opNorm p)
  apply Stability.gap_of_finite_primitive_model (form C) (atom R) fan.PL j (areaError μ)
    (form_symm C) prim primitive covers (M*‖L‖) (mul_nonneg hM L.opNorm_nonneg)
  intro p X
  calc
    _ ≤ ((μ X) : Measure (Dir (k+2))).real univ * (‖L‖ * ‖p‖) := areaError_le_sup_bound μ _ X _ (hsup p)
    _ ≤ M*(‖L‖ * ‖p‖) := mul_le_mul_of_nonneg_right (hmass X) (mul_nonneg L.opNorm_nonneg (norm_nonneg p))
    _ = _ := by ring

/-- The Section 4 implication using only the normal-fan representation,
classical mixed-volume facts, and Shenfeld--van Handel's polytopal equality
characterization. It constructs all of the analytic data for the abstract
stability estimate. All measures appearing in the result are identified by
their integral characterization. -/
theorem polytopal_stability_from_fan {k : ℕ} (C : Refs k) (R : Body (k+2))
    (μ : Body (k+2) → Area (k+2)) (harea : ∀ X, IsArea C X (μ X))
    (maximal : ∀ X, supp (μ X) ⊆ supp (μ (ball _)))
    (hadd : ∀ X Y Z, mv C (X+Y) Z = mv C X Z + mv C Y Z)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ X Z, mv C (t • X) Z = t * mv C X Z)
    (hAF : ∀ X Y, mv C X X * mv C Y Y ≤ (mv C X Y)^2)
    (hn : ∀ X Y, 0 ≤ mv C X Y)
    (mono : ∀ T (X : TestBody (k+2)), mv C X.val T ≤ mv C (ball _) T)
    (hB : 0 < mv C (ball _) (ball _)) (hR : 0 < mv C R R)
    (locality : DisjointLocality C)
    (fan : FanPresentation C R (μ R))
    (svh : ∀ w : Virtual (k+2), AFPart2.inRadical (form C) w → represented C (μ (ball _)) (eval w)) :
    ∃ c ≥ (0 : ℝ), ∀ f, form C f (atom (ball _)) = 0 →
      ∃ (s : Space (k+2)) (χ : MaxBlock C → Dir (k+2) → ℝ), (∀ a, Degenerate C a (χ a)) ∧
      ∀ X : TestBody (k+2), (∫ u, |eval f u - linearFn s u - ∑ a, χ a u|
        ∂((μ X.val) : Measure (Dir (k+2)))) ≤ c * Real.sqrt (-form C f f) := by
  let ν : TestBody (k+2) → Area (k+2) := fun X => μ X.val
  let M : ℝ := ((k+2:ℕ):ℝ) * mv C (ball _) (ball _)
  have hM : 0 ≤ M := mul_nonneg (by positivity) hB.le
  have hmass (X : TestBody (k+2)) : ((ν X) : Measure (Dir (k+2))).real univ ≤ M := by
    rw [show ν X = μ X.val from rfl, area_mass (harea X.val)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mv_symm C (ball _) X.val]
    exact mono _ X
  have prim (T : Body (k+2)) (h : 0 < mv C T T) := primitive_of_body_AF C T hadd hsmul hAF h
  obtain ⟨G,hG,hgap⟩ := fan_gap C R (μ R) fan ν (prim R hR) M hM hmass
  obtain ⟨b,hb,hscale⟩ := areaError_scale_bound ν R hM hmass
  have descent (z : Virtual (k+2)) (hz : eval z = 0) : AFPart2.inRadical (form C) z :=
    inRadical_of_zero_on_maximal_support C _ μ harea maximal z (fun u _ => by simp [hz])
  have evdiff {f p : Virtual (k+2)} (h : EqOn (eval f) (eval p) (supp (μ R))) :
      ∀ u ∈ supp (μ R), eval (f-p) u = 0 := fun u hu => by simp [h hu]
  apply polytopal_stability_mixedVolume C R _ ν (fun X => maximal X.val)
  exact {
    symm := form_symm C
    BB := by simpa using hB
    RR := by simpa using hR
    RB := by simpa using hn R (ball _)
    afB := prim _ hB
    afR := prim _ hR
    XX := fun X => by simpa using hn X.val X.val
    XR := fun X => by simpa using hn X.val R
    monotone_R := fun X => by simpa using mono R X
    dimension := (k+2:ℕ)
    dimension_nonneg := by positivity
    PL := fan.PL
    R_mem := fan.contains
    matchesNormals := fun f p => EqOn (eval f) (eval p) (supp (μ R))
    interpolate := fun f => by
      obtain ⟨p,hp,h⟩ := fan.interpolate f
      exact ⟨p,hp,h,fan.facet_pairing _ fan.contains _ (evdiff h),fan.facet_pairing p hp _ (evdiff h)⟩
    abs_interpolant := fun f p _ h => abs_interpolation_from_locality C R (μ R) ν (harea R)
      (fun X => harea X.val) locality descent (f-p) (evdiff h)
    err_triangle := areaError_triangle ν
    bound_R := b
    bound_R_nonneg := hb
    err_scale_R := hscale
    gap_constant := G
    gap_nonneg := hG
    gap := hgap
    classify := fun w hw hw0 => svh w ((AFPart2.inRadical_iff (form C) (form_symm C)
      (by simpa using hR) (prim R hR)).2 ⟨hw,hw0⟩)
  }

end AFPart2.Geometry
