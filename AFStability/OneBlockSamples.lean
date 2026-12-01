import AFStability.OneBlockCharts
import AFStability.TracePolytopal

/-! Classical polytopal inputs for the sample moments in Lemmas 1.6 and 1.8. -/
noncomputable section
open Set MeasureTheory Topology
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Quadrature
variable {k d : ℕ} {U : Type*} [Fintype U]

/-- A random atomized intrinsic measure, realized as an actual polytopal
reference tuple. Only its area, geometric trace support, moment formula and
unchanged block expressions are specified. -/
structure PolytopalTraceSample (u : U → Dir (k+2)) (ν : Area d)
    (P W : Submodule ℝ (Virtual (k+2))) (D : P → C(Dir d,ℝ)) where
  tuple : Refs k
  critical : Critical tuple
  poly : ∀ i, isPoly (tuple i)
  block : MaxBlock tuple
  blockBall : TestBody (k+2)
  area : Area (k+2)
  trace_area : IsArea tuple blockBall.val area
  trace_support : (area : Measure (Dir (k+2))).support = range u
  orthogonal : ∀ i, (u i).val ∈ (blockSpace tuple block.val)ᗮ
  unchanged : unchangedVirtuals tuple block ≤ W
  primitive : ∀ z : P, form tuple z.val (atom (ball _)) = 0
  density : ∀ z : P, (∫ x, D z x ∂(ν : Measure (Dir d))) = -form tuple z.val z.val

/-- Supplies *both* sample hypotheses of criticalPolytopes_of_measuredCharts
using the previously proved polytopal stability theorem. -/
theorem criticalTraceSampleInputs [Nonempty (Dir d)] (ξ : Area d) (u : U → Dir (k+2))
    (P W : Submodule ℝ (Virtual (k+2))) (D : P → C(Dir d,ℝ))
    (H : ∀ r : MomentRule (sphereMoments d) (∫ x, sphereMoments d x ∂(ξ.normalize : Measure _)),
      Nonempty (PolytopalTraceSample u (ruleMeasure ξ.mass r.val) P W D)) :
    (∀ (r : MomentRule (sphereMoments d) (∫ x, sphereMoments d x ∂(ξ.normalize : Measure _))) (z : P),
      0 ≤ ∫ x, D z x ∂(ruleMeasure ξ.mass r.val : Measure (Dir d))) ∧
    (∀ r : MomentRule (sphereMoments d) (∫ x, sphereMoments d x ∂(ξ.normalize : Measure _)),
      ∃ l : ℕ, ∀ z : P, (traceDistance (restriction u) W z.val)^2 ≤
        l * ∫ x, D z x ∂(ruleMeasure ξ.mass r.val : Measure (Dir d))) := by
  constructor
  · intro r z
    obtain ⟨h⟩ := H r
    rw [h.density]
    exact neg_nonneg.mpr (PartI.primitive _ (PartI.ball_positive _ h.critical) z.val (h.primitive z))
  · intro r
    obtain ⟨h⟩ := H r
    obtain ⟨l,hl⟩ := sampleTrace_of_polytopal u h.tuple h.critical h.poly h.block h.blockBall
      h.area h.trace_area h.trace_support h.orthogonal W h.unchanged
    exact ⟨l,fun z => h.density z ▸ hl z.val (h.primitive z)⟩

/-- Equation (25): transfer the estimate from B-primitive to Bα-primitive
inputs through an actual null correction with vanishing trace on U. -/
theorem trace_bound_on_null_orthogonal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : Refs k) (B b : Virtual (k+2)) (R : Virtual (k+2) →ₗ[ℝ] F)
    (W : Submodule ℝ (Virtual (k+2))) (A : ℝ)
    (hb : form C b B ≠ 0) (hbb : form C b b = 0) (hR : R b = 0)
    (h : ∀ z, form C z B = 0 → (traceDistance R W z)^2 ≤ A * -form C z z) :
    ∀ z, form C z b = 0 → (traceDistance R W z)^2 ≤ A * -form C z z := by
  intro z hz
  let t := form C z B / form C b B
  let z' := z - t • b
  have hp : form C z' B = 0 := by
    simp [z',t]; field_simp; ring
  have ht : traceDistance R W z' = traceDistance R W z := by simp [z',traceDistance,hR]
  have hQ : form C z' z' = form C z z := by simp [z',form_symm C b z,hz,hbb]
  simpa only [ht,hQ] using h z' hp

end AFStability.OneBlock
