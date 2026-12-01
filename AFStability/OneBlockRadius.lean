import AFPart2.AtomicReplacement
import AFStability.ReferenceTranslations
import AFStability.GluingCoordinate
import AFStability.IsoperimetricBound
import AFStability.CovarianceRadius

/-! Uniform diameter of all replacements with prescribed surface-area mass,
centroid and positive covariance. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Quadrature Set MeasureTheory
variable {k : ℕ}

theorem uniform_replacement_diameter (ξ : Area (k+2))
    (span : supportSpan ξ = ⊤) (center : (∫ u : Dir (k+2), u.val ∂(ξ : Measure _)) = 0) :
    ∃ R ≥ (0 : ℝ), ∀ (ν : Area (k+2)) (A : Body (k+2)), ν.mass = ξ.mass →
      (∫ u, sphereMoments (k+2) u ∂(ν : Measure _)) = (∫ u, sphereMoments (k+2) u ∂(ξ : Measure _)) →
      direction A = ⊤ → IsSurfaceArea A ν →
      ∀ x ∈ A.carrier, ∀ y ∈ A.carrier, ‖x-y‖ ≤ R := by
  let d : ℝ := ((k+2 : ℕ) : ℝ)
  let B := ball (k+2)
  let s : ℝ := (ξ.mass : ℝ)/d
  let V := mv (fun _ : Fin k => B) B B
  have hd : 0 < d := by dsimp [d];positivity
  letI : Nonempty (Dir (k+2)) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space (k+2))) (r := 1)).mpr zero_le_one
    exact ⟨⟨x,hx⟩⟩
  obtain ⟨c,hc,floor⟩ := covariance_floor ξ span
  have hs : 0 ≤ s := div_nonneg (by positivity) hd.le
  let R := 2*d*max s (s^2/V)/c
  have hR : 0 ≤ R := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd.le) (hs.trans (le_max_left _ _))) hc.le
  refine ⟨R,hR,?_⟩
  intro ν A hmass hm full surf x hx y hy
  let C := fun _ : Fin k => A
  have hsurf (Y : Body (k+2)) : (∫ u, supportFn Y u ∂(ν : Measure _)) = d*mv C Y A := by
    have h := surf Y
    simpa [C,mv,d,List.replicate_succ] using h
  have first : mv C B A = s := by
    have h := hsurf B
    have hm' : (ν : Measure (Dir (k+2))).real univ = (ξ.mass : ℝ) :=
      congrArg NNReal.toReal hmass
    simp only [B,supportFn_ball,integral_const,smul_eq_mul,mul_one] at h
    apply (eq_div_iff hd.ne').mpr
    simpa [mul_comm,hm'] using h.symm
  have vol := repeated_volume_bound A B full (direction_ball _)
  change mv C A A ≤ max (mv C B A) ((mv C B A)^2/V) at vol
  rw [first] at vol
  have hcov (a : Dir (k+2)) := (floor a).trans_eq (squareMoment_eq_of_sphereMoments_eq ν ξ a.val hm).symm
  have hlen := diameter_by_support ν ((firstMoment_eq_of_sphereMoments_eq ν ξ hm).trans center) hc hcov A hx hy
  rw [hsurf A] at hlen
  apply (le_div_iff₀ hc).mpr
  calc
    ‖x-y‖*c = c*‖x-y‖ := mul_comm _ _
    _ ≤ 2*(d*mv C A A) := hlen
    _ ≤ 2*d*max s (s^2/V) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left vol (by positivity)

theorem surface_recentered {d : ℕ} (A : Body d) {ν : Area d} (hs : IsSurfaceArea A ν) :
    IsSurfaceArea (recenteredBody A) ν := by
  intro K
  rw [hs K]
  congr 1
  apply polarization_of_translated
  apply List.Forall₂.cons (show Translated K.carrier K.carrier from ⟨0,by simp⟩)
  have tr : Translated A.carrier (recenteredBody A).carrier := by
    refine ⟨-A.nonempty'.choose,?_⟩
    rw [recentered_carrier,Set.singleton_add]
    simp [sub_eq_add_neg,add_comm]
  have rep (m : ℕ) : List.Forall₂ Translated (List.replicate m A.carrier) (List.replicate m (recenteredBody A).carrier) := by
    induction m with
    | zero => exact .nil
    | succ m ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons tr ih
  exact rep _

theorem bounded_minkowski_realization {d : ℕ} (hd : 2 ≤ d) (ξ : Area d)
    (span : supportSpan ξ = ⊤) (center : (∫ u : Dir d, u.val ∂(ξ : Measure _)) = 0) :
    ∃ R ≥ (0 : ℝ), ∀ (ν : Area d), ν.mass = ξ.mass →
      (∫ u, sphereMoments d u ∂(ν : Measure _)) = (∫ u, sphereMoments d u ∂(ξ : Measure _)) →
      (supp ν).Finite → ∃ A : Body d, direction A = ⊤ ∧ IsSurfaceArea A ν ∧ isPoly A ∧
        (0 : Space d) ∈ A.carrier ∧ ∀ x ∈ A.carrier, ‖x‖ ≤ R := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  obtain ⟨R,hR,diam⟩ := uniform_replacement_diameter ξ span center
  refine ⟨R,hR,fun ν hmass hm hf => ?_⟩
  obtain ⟨A,hA,hν⟩ := PartI.minkowski_intrinsic _ hd ν (spanning_of_sphereMoments_eq ξ ν span hm.symm)
    ((firstMoment_eq_of_sphereMoments_eq ν ξ hm).trans center)
  refine ⟨recenteredBody A,(direction_recentered A).trans hA,surface_recentered A hν,
    (poly_recentered A).mp (PartI.finite_surface_polytope hd A ν hA hν hf),zero_mem_recentered A,?_⟩
  intro x hx
  rw [recentered_carrier] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact diam ν A hmass hm hA hν y hy _ A.nonempty'.choose_spec

end AFStability.OneBlock
