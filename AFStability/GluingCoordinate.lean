import AFStability.GluingFamily
import AFStability.IntrinsicPartI
import AFStability.IsometryVolume
import AFStability.QuadratureSphere

/-! Single-block sampling in intrinsic coordinates. A Minkowski solution is
chosen at each rule separately. Its area-measure moments are continuous
functions of the rule, without any continuity of the choice of solution. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set Topology
open scoped RealInnerProductSpace Pointwise
namespace AFStability

/-- Equality §4: an intrinsic Minkowski solution with a finite surface-area
support is a polytope. -/
axiom PartI.finite_surface_polytope {d : ℕ} (hd : 2 ≤ d) (A : Body d) (ξ : Area d)
    (hA : direction A = ⊤) (hξ : IsSurfaceArea A ξ) (hfin : (supp ξ).Finite) : isPoly A

namespace Gluing
variable {k n d : ℕ}

theorem critical_pair_density {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (z y : Virtual (k+2)) :
    ∃ r : Virtual d, ∀ T : Refs k, (∀ i ∉ a.val, T i = C i) → ∀ ξ : Area d,
      PartI.HasBlockMeasure C a e T ξ → form T z y = AFStability.moment ξ (virtualTrace d r) := by
  let m (ξ : Area d) := (momentLinear ξ).comp (virtualTrace d)
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0,fun _ _ ξ _ => by change _ = m ξ 0; simp⟩
  | add u v hu hv =>
    obtain ⟨r,hr⟩ := hu
    obtain ⟨t,ht⟩ := hv
    refine ⟨r+t,fun T hT ξ hξ => ?_⟩
    change _ = m ξ (r+t)
    simp only [map_add,hr T hT ξ hξ,ht T hT ξ hξ]; rfl
  | single X c =>
    obtain ⟨r,hr⟩ := PartI.critical_virtual_density hc a e z X
    refine ⟨c • r,fun T hT ξ hξ => ?_⟩
    rw [show Finsupp.single X c = c • atom X by simp [atom]]
    change _ = m ξ (c • r)
    simp only [map_smul,hr T hT ξ hξ]; rfl

theorem embeddedBody_full {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (K : Body d) (full : direction K = ⊤) : direction (embeddedBody e K) = E := by
  let L := E.subtype.comp e.toLinearEquiv.toLinearMap
  have he : (embeddedBody e K).carrier = L '' K.carrier := rfl
  rw [direction,he,← Set.image_sub L,← Submodule.map_span, show Submodule.span ℝ (K.carrier-K.carrier) = ⊤ from full,
    Submodule.map_top]
  change LinearMap.range (E.subtype.comp e.toLinearEquiv.toLinearMap) = E
  rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  exact Submodule.range_subtype E

theorem embeddedBody_poly {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (K : Body d) (h : isPoly K) : isPoly (embeddedBody e K) := by
  classical
  obtain ⟨s,hs⟩ := h
  let L := E.subtype.comp e.toLinearEquiv.toLinearMap
  refine ⟨s.image L,?_⟩
  change L '' K.carrier = _
  rw [hs,Finset.coe_image,LinearMap.image_convexHull]

def ambientMeasure {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) (ξ : Area d) : Area n :=
  ξ.map (embeddedDirection e)

theorem moment_ambient {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) (ξ : Area d) (f : Fn n) :
    AFStability.moment (ambientMeasure e ξ) f = AFStability.moment ξ (f.comp (embeddedDirection e)) := by
  unfold AFStability.moment ambientMeasure
  rw [FiniteMeasure.toMeasure_map,integral_map (embeddedDirection e).continuous.aemeasurable f.continuous.aestronglyMeasurable]
  rfl

theorem ambient_supported {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) (ξ : Area d) :
    ∀ x ∈ supp (ambientMeasure e ξ), (x : Space n) ∈ E := by
  let j := embeddedDirection e
  have hclosed : IsClosed (range j) := (isCompact_range j.continuous).isClosed
  have h : range j ∈ ae (ambientMeasure e ξ : Measure (Dir n)) := by
    rw [ambientMeasure,FiniteMeasure.toMeasure_map]
    apply (ae_map_iff j.continuous.aemeasurable hclosed.measurableSet).mpr
    exact Filter.Eventually.of_forall (fun u => mem_range_self u)
  intro x hx
  obtain ⟨u,rfl⟩ := Measure.support_subset_of_isClosed hclosed h hx
  exact (e (u : Space d)).property

theorem ambient_original {C : Refs k} (a : MaxBlock C) {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
    {ξ : Area d} (hi : PartI.IsCoordinateArea C a e ξ) :
    IsIntrinsicArea C a.val (blockSpace C a.val) (ambientMeasure e ξ) := by
  refine ⟨ambient_supported e ξ,fun K hK => ?_⟩
  have fd : d = Module.finrank ℝ (blockSpace C a.val) := by simpa using e.toLinearEquiv.finrank_eq
  rw [← eval_atom K]
  change AFStability.moment (ambientMeasure e ξ) (virtualTrace _ (atom K)) = _
  rw [moment_ambient]
  simpa only [fd] using hi K hK

theorem ambient_repeated {C T : Refs k} (a : MaxBlock C) {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val}
    (A : Body d) {ν : Area d} (hA : IsSurfaceArea A ν) (onBlock : ∀ i ∈ a.val, T i = embeddedBody e A) :
    IsIntrinsicArea T a.val (blockSpace C a.val) (ambientMeasure e ν) := by
  refine ⟨ambient_supported e ν,fun K hK => ?_⟩
  obtain ⟨J,rfl⟩ := preimage_local_body e K hK
  have fd : d = Module.finrank ℝ (blockSpace C a.val) := by simpa using e.toLinearEquiv.finrank_eq
  have rep := repeated_intrinsic_volume (T:=T) a e A J onBlock
  have hd : d-1 = a.val.card := by rw [fd,a.property.1.2];omega
  rw [← eval_atom (embeddedBody e J)]
  change AFStability.moment (ambientMeasure e ν) (virtualTrace _ (atom (embeddedBody e J))) = _
  rw [moment_ambient,rep]
  have hi := hA J
  have hfd : (d : ℝ) = (Module.finrank ℝ (blockSpace C a.val) : ℝ) := congrArg Nat.cast fd
  rw [hd,hfd] at hi
  convert hi using 1
  apply integral_congr_ae
  filter_upwards with u
  change eval (atom (embeddedBody e J)) (embeddedDirection e u) = _
  rw [eval_atom,supportFn_embeddedBody]

/-- Every intrinsic virtual density is the restriction of an actual
continuous ambient test, by embedding its generating convex bodies. -/
theorem extend_virtual_density {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) (z : Virtual d) :
    ∃ f : Fn n, f.comp (embeddedDirection e) = virtualTrace _ z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add z y hz hy =>
    obtain ⟨f,hf⟩ := hz
    obtain ⟨g,hg⟩ := hy
    refine ⟨f+g,?_⟩
    rw [map_add]
    ext x
    exact congrArg₂ (·+·) (congrArg (fun h : Fn d => h x) hf) (congrArg (fun h : Fn d => h x) hg)
  | single K c =>
    refine ⟨c • virtualTrace _ (atom (embeddedBody e K)),?_⟩
    rw [show Finsupp.single K c = c • atom K by simp [atom]]
    ext x
    change c * eval (atom (embeddedBody e K)) (embeddedDirection e x) = _
    simp [virtualTrace,supportFn_embeddedBody]

end Gluing
end AFStability
