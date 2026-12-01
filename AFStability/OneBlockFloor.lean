import AFStability.GluingCoordinate
import AFStability.FixedBlocks

/-! The finite list of intrinsic moments that keeps every denominator of
Proposition 1.9 fixed under a one-block quadrature replacement. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages AFStability.Quantitative
variable {k d : ℕ}

theorem floor_moments (C : Refs k) (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ) :
    ∃ (δ : ℝ) (tests : Fin (k+1) → C(Dir d,ℝ)), 0 < δ ∧
      ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν →
        (∀ j, moment ν (tests j) = moment ξ (tests j)) →
        LowerFloor (intrinsicReplacement C a e A) δ := by
  let X : Fin (k+1) → Body (k+2) := Fin.cons (ball _) C
  choose r hr using fun j => PartI.critical_volume_density_4_1 hc a e (X j) (X j)
  obtain ⟨δ,hδ,base⟩ := lowerFloor_exists C hc
  refine ⟨δ,fun j => virtualTrace d (r j),hδ,?_⟩
  intro A ν full surface matched
  let T := intrinsicReplacement C a e A
  have out (i) (hi : i ∉ a.val) : T i = C i := by simp [T,intrinsicReplacement,hi]
  have area : PartI.HasBlockMeasure C a e T ν :=
    .repeated A full (fun i hi => by simp [T,intrinsicReplacement,hi]) surface
  have old : PartI.HasBlockMeasure C a e C ξ := .unchanged (fun _ _ => rfl) source
  have eqvol (j) : mv T (X j) (X j) = mv C (X j) (X j) :=
    (hr j T out ν area).trans ((matched j).trans (hr j C (fun _ _ => rfl) ξ old).symm)
  have he (j) : Q T (atom (X j)) (atom (X j)) = Q C (atom (X j)) (atom (X j)) := by
    change ((k+2 : ℕ) : ℝ) * form T _ _ = _
    simp only [Q,LinearMap.smul_apply,form_atom,smul_eq_mul,eqvol j]
  have geom := overwrite_geometry hc (D := C) (fun _ => le_rfl) (fun _ => rfl) a
    (Gluing.embeddedBody_full e A full)
  have survives (b : MaxBlock C) : ∃ t : MaxBlock T, t.val = b.val :=
    maximalBlock_survives hc (fun s => Submodule.finrank_mono (iSup₂_mono fun i _ => geom.1 i))
      b (congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (geom.2 b))
  constructor
  · have hh := he 0
    simpa [X] using hh.ge.trans' base.1
  · intro i hi
    have oldout (b : MaxBlock C) : i ∉ b.val := by
      obtain ⟨t,ht⟩ := survives b
      exact ht ▸ hi t
    change δ ≤ Q T (atom (T i)) (atom (T i))
    rw [out i (oldout a)]
    simpa [X] using (base.2 i oldout).trans (he i.succ).ge

end AFStability.OneBlock
