import AFStability.GraphChartWeight
import AFStability.GraphChartReindex

/-! The limiting case in which the transverse space is a line and
the complement of the critical index block has no entries. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
open scoped Pointwise
variable {k d : ℕ}

theorem empty_fiber_weight {n : ℕ} (W : Submodule ℝ (Space n)) (a : Space n)
    (rank : Module.finrank ℝ W = 1) (ha : a ∈ W) (hne : a ≠ 0) (F : Fin 0 → Body n) :
    fiberEdgeWeight W a F = 1 := by
  let H := W ⊓ (ℝ ∙ a)ᗮ
  have dim := Submodule.finrank_add_inf_finrank_orthogonal ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
  rw [finrank_span_singleton hne,rank,inf_comm] at dim
  have dimH : Module.finrank ℝ H = 0 := by dsimp [H]; omega
  letI : Subsingleton H := (Module.finrank_zero_iff.mp dimH)
  have he : polarization (volume : Measure H) [] = 1 := by
    let b := stdOrthonormalBasis ℝ H
    have hz : (0 : H) ∈ parallelepiped b := (mem_parallelepiped_iff b 0).mpr ⟨0,by simp,by simp⟩
    have hs : parallelepiped b = ({0} : Set H) := by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      simpa only [hx,Set.mem_singleton_iff,iff_true] using hz
    have hh := b.volume_parallelepiped
    rw [hs] at hh
    have hh' : volume (0 : Set H) = 1 := hh
    simp [polarization]
    exact (congrArg ENNReal.toReal hh').trans (by simp)
  simpa [fiberEdgeWeight,H] using he

/-- All the local slots coincide with one polytope. There is one whole-line
cell, the perpendicular chart offset is zero and its transverse mixed volume is one. -/
theorem chart_weight_all_local (dimension : d = k+1) (hd : 2 ≤ d)
    (L : Submodule ℝ (Space (k+2))) (e : Space d ≃ₗᵢ[ℝ] L) (A : Body d)
    (poly : isPoly A) (ξ : Area d) (area : IsSurfaceArea A ξ) (v : Dir d)
    (a : Space (k+2)) (axis : a ∈ Lᗮ) (unit : ‖a‖ = 1) (x₀ : ↥(Lᗮ ⊓ (ℝ ∙ a)ᗮ))
    (u : Dir (k+2)) (t c : ℝ) (hc : 0 < c)
    (chart : u.val = c • ((e v.val : Space (k+2)) + (x₀ : Space (k+2)) + t • a)) :
    let M := lineFacePlane ((e v.val : Space (k+2)) + (x₀ : Space (k+2))) a
    x₀ = 0 ∧ fiberEdgeWeight Lᗮ a (fun i : Fin 0 => i.elim0) = 1 ∧
      projectedEdgeVolume Mᗮ (fun _ : Fin k => exposedBody (embeddedBody e A) u) /
        (k+1 : ℝ) = (ξ : Measure (Dir d)).real {v} / (k+1 : ℝ) := by
  intro M
  let V : Space (k+2) := e v.val
  let E := blockFacetPlane L V
  have hv : V ∈ L := (e v.val).property
  have vu : ‖V‖ = 1 := by change ‖e v.val‖ = 1; simp
  have hw := L.finrank_add_finrank_orthogonal
  rw [←e.toLinearEquiv.finrank_eq,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at hw
  have wrank : Module.finrank ℝ Lᗮ = 1 := by omega
  have ha : a ≠ 0 := by intro h; simp [h] at unit
  have dim := Submodule.finrank_add_inf_finrank_orthogonal ((Submodule.span_singleton_le_iff_mem _ _).mpr axis)
  rw [finrank_span_singleton ha,wrank,inf_comm] at dim
  have dz : Module.finrank ℝ ↥(Lᗮ ⊓ (ℝ ∙ a)ᗮ) = 0 := by omega
  letI : Subsingleton ↥(Lᗮ ⊓ (ℝ ∙ a)ᗮ) := Module.finrank_zero_iff.mp dz
  have hz : x₀ = 0 := Subsingleton.elim _ _
  refine ⟨hz,empty_fiber_weight _ _ wrank axis ha _,?_⟩
  have Vnz : V ≠ 0 := by intro h; simp [h] at vu
  have rankE := finrank_facet e v
  have rankM := lineFacePlane_rank V a Vnz ha ((Submodule.mem_orthogonal L _).mp axis _ hv)
  have hM : M = E := by
    have split := (chart_face_plane L V a hv vu axis x₀).1
    have le : E ≤ M := by change E ≤ lineFacePlane (V+(x₀ : Space (k+2))) a; rw [split]; exact le_sup_left
    apply (Submodule.eq_of_le_of_finrank_le le ?_).symm
    change Module.finrank ℝ (lineFacePlane (V+(x₀ : Space (k+2))) a) ≤ Module.finrank ℝ (blockFacetPlane L _) 
    have hz0 : (x₀ : Space (k+2)) = 0 := congrArg Subtype.val hz
    rw [hz0,add_zero]
    change Module.finrank ℝ (blockFacetPlane L V) = d-1 at rankE
    omega
  let D := localFacet e A v
  let Y := exposedBody (embeddedBody e A) u
  have hy : Y = embeddedBody e (exposedBody A v) := by
    apply exposed_embedded_on_chart L e A v u ((x₀ : Space (k+2)) + t•a)
      (Lᗮ.add_mem x₀.property.1 (Lᗮ.smul_mem t axis)) c hc
    simpa [add_assoc] using chart
  have tr : Translated (E.orthogonalProjection '' Y.carrier) (E.orthogonalProjection '' D.carrier) := by
    rw [hy]; exact translated_projection E (localFacet_translate e A v)
  have he : E.orthogonalProjection '' D.carrier = (Subtype.val ⁻¹' D.carrier : Set E) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h := E.orthogonalProjection_mem_subspace_eq_self (⟨x,localFacet_inside e A v hx⟩ : E)
      change (E.orthogonalProjection x).val ∈ D.carrier
      rw [show (E.orthogonalProjection x).val = x from congrArg Subtype.val h]; exact hx
    · intro hz'
      exact ⟨z.val,hz',E.orthogonalProjection_mem_subspace_eq_self z⟩
  have rep (m : ℕ) : List.Forall₂ Translated (List.replicate m (E.orthogonalProjection '' Y.carrier))
      (List.replicate m (E.orthogonalProjection '' D.carrier)) := by
    induction m with
    | zero => exact .nil
    | succ m ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons tr ih
  apply congrArg (· / (k+1 : ℝ))
  rw [projectedEdgeVolume_perp]
  refine (congrArg (fun S => edgeVolumeIn S (fun _ : Fin k => Y)) hM).trans ?_
  rw [edgeVolumeIn,List.ofFn_const]
  change polarization volume (List.replicate k (E.orthogonalProjection '' Y.carrier)) = _
  rw [polarization_of_translated volume (rep k),he]
  exact (congrArg (fun m => polarization volume (List.replicate m (Subtype.val ⁻¹' D.carrier : Set E)))
    (show k = d-1 by omega)).trans (localFacet_volume_atom e A v hd poly ξ area)

end AFStability.Graph
