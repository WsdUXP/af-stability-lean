import AFStability.GluingCoordinate
import AFStability.QuadratureFinite

/-! The random law on a compact space of exact intrinsic moment rules. -/
noncomputable section
open AFPart2 AFPart2.Geometry AFStability.Quadrature MeasureTheory Set Topology
namespace AFStability.Gluing
variable {k d : ℕ}

abbrev SampleSpace (ξ : Area d) [Nonempty (Dir d)] :=
  MomentRule (sphereMoments d) (∫ u, sphereMoments d u ∂(ξ.normalize : Measure _))

/-- Actual area and body maps in the fixed intrinsic chart. Only the sampled
area measures are required to depend continuously on the rule. -/
structure CoordinateLaw (C : Refs k) (a : MaxBlock C) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω] where
  actual : PolytopalLaw C a Ω
  ξ : Area d
  source : PartI.IsCoordinateArea C a e ξ
  sampled : Ω → Area d
  intrinsicBody : Ω → Body d
  full : ∀ x, direction (intrinsicBody x) = ⊤
  surface : ∀ x, IsSurfaceArea (intrinsicBody x) (sampled x)
  bodyEq : ∀ x, (actual.body x).val = embeddedBody e (intrinsicBody x)
  sourceEq : actual.original = ambientMeasure e ξ
  sampledEq : ∀ x, actual.sampled x = ambientMeasure e (sampled x)
  continuous : ∀ f : Fn d, Continuous fun x => AFStability.moment (sampled x) f

theorem measure_map_mass {n : ℕ} (E : Submodule ℝ (Space n)) (e : Space d ≃ₗᵢ[ℝ] E)
    (ξ : Area d) : (ambientMeasure e ξ).mass = ξ.mass := by
  apply NNReal.eq
  change (((ambientMeasure e ξ : Measure (Dir n))) univ).toReal = ((ξ : Measure (Dir d)) univ).toReal
  congr 1
  rw [ambientMeasure,FiniteMeasure.toMeasure_map,Measure.map_apply (embeddedDirection e).continuous.measurable MeasurableSet.univ]
  rfl

theorem exists_coordinateLaw {C : Refs k} (a : MaxBlock C) (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    (ξ : Area d) [Nonempty (Dir d)] (hc : Critical C) (hd : 2 ≤ d) (hi : PartI.IsCoordinateArea C a e ξ) :
    Nonempty (CoordinateLaw C a e (SampleSpace ξ)) := by
  classical
  obtain ⟨P,data,bary⟩ := sphereBarycentricQuadrature ξ (PartI.intrinsic_area_centered hc a e hi) (PartI.intrinsic_area_spanning hc a e hi)
  let ρ (r : SampleSpace ξ) := ruleMeasure ξ.mass r.val
  have exist (r : SampleSpace ξ) : ∃ J : Body d, direction J = ⊤ ∧ IsSurfaceArea J (ρ r) :=
    PartI.minkowski_intrinsic d hd (ρ r) (data r).2.2.2.1 (data r).2.2.1
  choose J full surface using exist
  let body (r : SampleSpace ξ) : LocalBody C a :=
    ⟨embeddedBody e (J r),embeddedBody_inside e _,embeddedBody_full e _ (full r)⟩
  let law : PolytopalLaw C a (SampleSpace ξ) := {
    law := P
    body := body
    poly := fun r => embeddedBody_poly e _ (PartI.finite_surface_polytope hd (J r) (ρ r) (full r) (surface r) (data r).2.1)
    original := ambientMeasure e ξ
    sampled := fun r => ambientMeasure e (ρ r)
    sampledMass := fun r => by
      rw [measure_map_mass,measure_map_mass]
      apply NNReal.eq
      exact (congrArg ENNReal.toReal (mass_ruleMeasure ξ.mass r.val)).trans (ENNReal.coe_toReal _)
    originalArea := ambient_original a hi
    sampledArea := fun r => ambient_repeated a (J r) (surface r) (fun i h => by simp [overwriteBlock,body,h])
    barycenter := fun f => by
      simp only [moment_ambient]
      exact bary (f.comp (embeddedDirection e)) }
  refine ⟨⟨law,ξ,hi,ρ,J,full,surface,fun _ => rfl,rfl,fun _ => rfl,?_⟩⟩
  intro f
  change Continuous fun r : SampleSpace ξ => ∫ u, f u ∂(ruleMeasure ξ.mass r.val : Measure (Dir d))
  simp_rw [integral_ruleMeasure]
  exact continuous_const.smul ((Rule.continuous_eval f).comp continuous_subtype_val)

end AFStability.Gluing
