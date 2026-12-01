import AFStability.GraphArcRestriction
import AFStability.GraphArcSupport

/-! After cuts at the equator, a positive open spherical arc has a single
intrinsic atom. Its midpoint selects that atom from the exact intrinsic area
support. No angular ordering or choice of labels is used. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2.Geometry Set MeasureTheory
variable {k n : ℕ} {ι : Type*} [Fintype ι]

private def fiberDirection (E : Submodule ℝ (Space n)) (u : Dir n) : Space n :=
  ‖E.starProjection u.val‖⁻¹ • E.starProjection u.val

private theorem tag_iff (E : Submodule ℝ (Space n)) {u v : Dir n} (hu : u.val ∉ Eᗮ) :
    u ∈ sphericalFiber E v ↔ fiberDirection E u = v.val := by
  have p : E.starProjection u.val ≠ 0 := fun h => hu (E.starProjection_apply_eq_zero_iff.mp h)
  have t := norm_ne_zero_iff.mpr p
  constructor
  · intro h
    change ‖E.starProjection u.val‖⁻¹ • E.starProjection u.val = _
    conv_lhs => rhs; rw [h.2]
    rw [smul_smul,inv_mul_cancel₀ t,one_smul]
  · intro h
    refine ⟨p,?_⟩
    calc
      _ = ‖E.starProjection u.val‖ • fiberDirection E u := by simp [fiberDirection,smul_smul,t]
      _ = _ := congrArg (‖E.starProjection u.val‖ • ·) h

/-- The selected indices are determined by the actual midpoint directions. -/
def fiberIndices (A : Directions n ι) (E : Submodule ℝ (Space n)) (v : Dir n) : Finset ι := by
  classical
  exact Finset.univ.filter fun e => A.unitArc e (A.len e/2) ∈ sphericalFiber E v

/-- A positive arc on which the projection never vanishes has a constant
normalized projection, with its value in the finite support of ξ. -/
theorem same_atom_on_open_arc (A : Directions (k+2) ι) {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (finite : (supp ξ).Finite)
    (X : Body (k+2)) (density : (PartI.area C X : Measure (Dir (k+2))) = A.arcMeasure)
    (e : ι) (positive : 0 < A.weight e)
    (away : ∀ s ∈ Ioo 0 (A.len e), (A.unitArc e s).val ∉ (blockSpace C a.val)ᗮ) :
    ∃ v ∈ supp ξ, ∀ s ∈ Ioo 0 (A.len e), A.unitArc e s ∈ sphericalFiber (blockSpace C a.val) v := by
  classical
  let E := blockSpace C a.val
  let I := Ioo 0 (A.len e)
  let U := Subtype.val '' supp ξ
  let tag (s : ℝ) := fiberDirection E (A.unitArc e s)
  let p (s : ℝ) := E.starProjection (A.unitArc e s).val
  have pc : Continuous p := E.starProjection.continuous.comp (continuous_subtype_val.comp (A.continuous_unitArc e))
  have pn (s) (hs : s ∈ I) : ‖p s‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => away s hs (E.starProjection_apply_eq_zero_iff.mp h)
  have continuous : ContinuousOn tag I := pc.norm.continuousOn.inv₀ pn |>.smul pc.continuousOn
  have maps : MapsTo tag I U := by
    intro s hs
    have su := A.positive_arc_supported e positive s (Ioo_subset_Icc_self hs)
    rw [←density] at su
    rcases finite_intrinsic_fiber_cover a hi finite.toFinset (fun v hv => hi.1 v (finite.mem_toFinset.mp hv))
      (fun v hv => finite.mem_toFinset.mpr hv) X (A.unitArc e s) su with h | ⟨v,hv,t,ht,x,hx,he⟩
    · exact (away s hs h).elim
    · have htag := (tag_iff E (away s hs)).mp (project_chart_ray E (hi.1 v (finite.mem_toFinset.mp hv)) ht hx he).1
      exact ⟨v,finite.mem_toFinset.mp hv,htag.symm⟩
  have mid : A.len e/2 ∈ I := by constructor <;> linarith [A.lengthPos e]
  obtain ⟨p0,⟨v,hv,rfl⟩,constant⟩ := isPreconnected_Ioo.eqOn_const_of_mapsTo (finite.image _).isDiscrete continuous maps ⟨_,maps mid⟩
  exact ⟨v,hv,fun s hs => (tag_iff E (away s hs)).mpr (constant hs)⟩

/-- Cutting wherever the arc crosses the equator makes midpoint classification
valid throughout each open arc and almost everywhere for spherical arclength. -/
theorem classify_fiber_arcs (A : Directions (k+2) ι) {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (finite : (supp ξ).Finite)
    (X : Body (k+2)) (density : (PartI.area C X : Measure (Dir (k+2))) = A.arcMeasure)
    (cut : ∀ e, 0 < A.weight e → (∀ s ∈ Ioo 0 (A.len e), (A.unitArc e s).val ∈ (blockSpace C a.val)ᗮ) ∨
      (∀ s ∈ Ioo 0 (A.len e), (A.unitArc e s).val ∉ (blockSpace C a.val)ᗮ)) (v : Dir (k+2)) :
    ∀ e, 0 < A.weight e → ∀ᵐ s ∂volume.restrict (Ioc 0 (A.len e)),
      A.unitArc e s ∈ sphericalFiber (blockSpace C a.val) v ↔ e ∈ A.fiberIndices (blockSpace C a.val) v := by
  classical
  intro e hp
  let E := blockSpace C a.val
  have mid : A.len e / 2 ∈ Ioo 0 (A.len e) := by constructor <;> linarith [A.lengthPos e]
  have open_ae : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (A.len e)), t ∈ Ioo 0 (A.len e) := by
    rw [←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=A.len e))]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [open_ae] with s hs
  simp only [fiberIndices,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases cut e hp with eqt | away
  · have off (t) (h : t ∈ Ioo 0 (A.len e)) := Set.disjoint_left.mp (equator_disjoint_fiber E v)
      (show A.unitArc e t ∈ sphericalEquator E from eqt t h)
    exact iff_of_false (off s hs) (off _ mid)
  · obtain ⟨w,_,hw⟩ := A.same_atom_on_open_arc a hi finite X density e hp away
    by_cases h : w = v
    · subst v; exact iff_of_true (hw s hs) (hw _ mid)
    · have off t (ht : t ∈ Ioo 0 (A.len e)) := Set.disjoint_left.mp (sphericalFiber_disjoint E h) (hw t ht)
      exact iff_of_false (off s hs) (off _ mid)

theorem measured_fiber_arcs (A : Directions (k+2) ι) {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (finite : (supp ξ).Finite)
    (X : Body (k+2)) (density : (PartI.area C X : Measure (Dir (k+2))) = A.arcMeasure)
    (positive : ∀ e, 0 ≤ A.weight e)
    (cut : ∀ e, 0 < A.weight e → (∀ s ∈ Ioo 0 (A.len e), (A.unitArc e s).val ∈ (blockSpace C a.val)ᗮ) ∨
      (∀ s ∈ Ioo 0 (A.len e), (A.unitArc e s).val ∉ (blockSpace C a.val)ᗮ)) (v : Dir (k+2)) :
    let E := blockSpace C a.val
    ((PartI.area C X).restrict (sphericalFiber E v) : Measure (Dir (k+2))) = (A.keepArcs (A.fiberIndices E v)).arcMeasure :=
  A.restrict_to_fiber _ (blockSpace C a.val) v _ density positive (A.classify_fiber_arcs a hi finite X density cut v)

end AFStability.Graph.Directions
