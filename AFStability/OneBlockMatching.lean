import AFStability.OneBlockFloor
import AFStability.FiniteTraceControl

/-! Equations (1.34) and (1.35) together, with a finite collection of
continuous tests on the intrinsic sphere. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k d : ℕ}

theorem matching_moments (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ)
    (g : Virtual (k+2)) (W : Submodule ℝ (Virtual (k+2)))
    [FiniteDimensional ℝ (W.map (virtualTrace (k+2)))] :
    ∃ (m : ℕ) (f : Fin m → C(Dir d,ℝ)), ∀ (T : Refs k) (ν : Area d),
      (∀ i ∉ a.val, T i = C i) → PartI.HasBlockMeasure C a e T ν →
      (∀ i, moment ν (f i) = moment ξ (f i)) →
      form T g g = form C g g ∧ ∀ w ∈ W,
        absIntegral (PartI.area C (ball _)) (virtualTrace _ w) ≤
          2*absIntegral (PartI.area T (ball _)) (virtualTrace _ w) := by
  classical
  let B := ball (k+2)
  let μ (D : Refs k) := PartI.area D B
  let n : ℝ := ((k+2 : ℕ) : ℝ)
  have old : PartI.HasBlockMeasure C a e C ξ := .unchanged (fun _ _ => rfl) source
  obtain ⟨E,hE⟩ := Gluing.critical_pair_density hc a e g g
  obtain ⟨M,hM⟩ := PartI.critical_volume_density_4_1 hc a e B B
  obtain ⟨S,control⟩ := finite_absIntegral_tests_image W (virtualTrace (k+2)) (μ C)
  have exactabs (w : W) : ∃ r : Virtual d, ∀ (D : Refs k) (ν : Area d),
      (∀ i ∉ a.val, D i = C i) → PartI.HasBlockMeasure C a e D ν →
      absIntegral (μ D) (virtualTrace _ w.val) = n*moment ν (virtualTrace d r) := by
    obtain ⟨z,hz⟩ := unrestricted_abs_virtual w.val
    obtain ⟨r,hr⟩ := PartI.critical_virtual_density hc a e z B
    refine ⟨r,fun D ν fixed hν => ?_⟩
    change (∫ u, |eval w.val u| ∂(μ D : Measure _)) = _
    simp_rw [←hz]
    rw [virtual_area_representation D B _ (PartI.area_spec D B),hr D fixed ν hν]
  choose r hr using exactabs
  let N := Fintype.card ↥S
  let j := Fintype.equivFin ↥S
  let tail (i : Fin N) := virtualTrace d (r (j.symm i).val)
  let f : Fin (N+2) → C(Dir d,ℝ) := Fin.cons (virtualTrace d E) (Fin.cons (virtualTrace d M) tail)
  refine ⟨N+2,f,?_⟩
  intro T ν fixed hν matched
  have em : moment ν (virtualTrace d E) = moment ξ (virtualTrace d E) := by simpa [f] using matched 0
  have mm : moment ν (virtualTrace d M) = moment ξ (virtualTrace d M) := by simpa [f] using matched (0 : Fin (N+1)).succ
  have eqB := (hM T fixed ν hν).trans (mm.trans (hM C (fun _ _ => rfl) ξ old).symm)
  have hm : (μ T).mass = (μ C).mass := NNReal.eq <| by
    change (μ T : Measure (Dir (k+2))).real univ = (μ C : Measure (Dir (k+2))).real univ
    rw [area_mass (PartI.area_spec T B),area_mass (PartI.area_spec C B)]
    simpa [B,n] using congrArg (fun x : ℝ => n*x) eqB
  refine ⟨(hE T fixed ν hν).trans (em.trans (hE C (fun _ _ => rfl) ξ old).symm),fun w hw => ?_⟩
  apply control (μ T) hm _ ⟨w,hw⟩
  intro z hz
  let i := j ⟨z,hz⟩
  have hi : moment ν (virtualTrace d (r z)) = moment ξ (virtualTrace d (r z)) := by
    simpa [f,tail,i] using matched i.succ.succ
  rw [hr z T ν fixed hν,hr z C ξ (fun _ _ => rfl) old,hi]

end AFStability.OneBlock
