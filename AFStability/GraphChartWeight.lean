import AFStability.GraphChartFacet
import AFStability.GraphTiltFaces
import AFStability.GraphOrthogonalSplit

/-! Factorization of the off-equatorial spherical mixed area density. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
open scoped Pointwise
variable {n d k : ℕ}

theorem lineFacePlane_rank (z a : Space n) (hz : z ≠ 0) (ha : a ≠ 0) (ort : inner ℝ z a = 0) :
    Module.finrank ℝ (lineFacePlane z a) + 2 = n := by
  have sub : ℝ ∙ a ≤ (ℝ ∙ z)ᗮ := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ort)
  have f := (ℝ ∙ z).finrank_add_finrank_orthogonal
  have g := Submodule.finrank_add_inf_finrank_orthogonal sub
  rw [finrank_span_singleton hz,finrank_euclideanSpace_fin] at f
  rw [finrank_span_singleton ha,inf_comm] at g
  unfold lineFacePlane
  omega

theorem affine_chart_face_flat (K : Body n) (v x₀ a : Space n) (u : Dir n) (t c : ℝ)
    (hc : 0 < c) (chart : u.val = c • (v+x₀+t•a))
    (parallel : ∀ x ∈ (exposedBody K u).carrier, ∀ y ∈ (exposedBody K u).carrier, inner ℝ (x-y) a = 0) :
    ∀ x ∈ (exposedBody K u).carrier, ∀ y ∈ (exposedBody K u).carrier, inner ℝ (x-y) (v+x₀) = 0 := by
  intro x hx y hy
  have h : inner ℝ (x-y) u.val = 0 := by
    rw [inner_sub_left,sub_eq_zero]; exact hx.2.trans hy.2.symm
  rw [chart,real_inner_smul_right,inner_add_right,real_inner_smul_right,parallel _ hx _ hy,
    mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hc.ne'

theorem translated_projection (M : Submodule ℝ (Space n)) {X Y : Set (Space n)} (h : Translated X Y) :
    Translated (M.orthogonalProjection '' X) (M.orthogonalProjection '' Y) := by
  obtain ⟨p,rfl⟩ := h
  refine ⟨M.orthogonalProjection p,?_⟩
  change M.orthogonalProjection.toLinearMap '' ({p} + X) = _
  rw [Set.image_add M.orthogonalProjection.toLinearMap,Set.image_singleton]
  rfl

/-- Order with one local slot and one outside slot displayed. All other
slot indices may be interleaved. The complement enumeration in the
chart weight is the actual list of outside exposed bodies. -/
theorem chart_weight_with_outside (degrees : n = k+4)
    (L : Submodule ℝ (Space n)) (e : Space d ≃ₗᵢ[ℝ] L) (A : Body d) (poly : isPoly A)
    (ξ : Area d) (area : IsSurfaceArea A ξ) (v : Dir d)
    (s : Finset (Fin k)) (dimensions : d = s.card+2)
    (a : Space n) (axis : a ∈ Lᗮ) (unit : ‖a‖ = 1) (x₀ : ↥(Lᗮ ⊓ (ℝ ∙ a)ᗮ))
    (u : Dir n) (t c : ℝ) (hc : 0 < c)
    (chart : u.val = c • ((e v.val : Space n) + (x₀ : Space n) + t • a))
    (Z : Body n) (F : Fin k → Body n)
    (parZ : ∀ x ∈ (exposedBody Z u).carrier, ∀ y ∈ (exposedBody Z u).carrier, inner ℝ (x-y) a = 0)
    (parF : ∀ i ∉ s, ∀ x ∈ (exposedBody (F i) u).carrier, ∀ y ∈ (exposedBody (F i) u).carrier,
        inner ℝ (x-y) a = 0) :
    let M := lineFacePlane ((e v.val : Space n) + (x₀ : Space n)) a
    let B := embeddedBody e A
    let all := exposedBody B u :: exposedBody Z u ::
      List.ofFn (fun i => exposedBody (if i ∈ s then B else F i) u)
    let outside := exposedBody Z u :: ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => exposedBody (F i) u)
    polarization volume (all.map fun K => M.orthogonalProjection '' K.carrier) / ((n:ℝ)-1) =
      (ξ : Measure (Dir d)).real {v} * fiberEdgeWeight Lᗮ a outside.get * Real.sqrt (1 + ‖x₀‖^2) /
        (((n:ℝ)-1) * (Nat.choose (n-2) (d-1) : ℝ)) := by
  classical
  intro M B all outside
  let V : Space n := e v.val
  let H := Lᗮ ⊓ (ℝ ∙ a)ᗮ
  let T := (tiltLift H x₀ V).range
  let E := blockFacetPlane L V
  have hV : V ∈ L := (e v.val).property
  have hunit : ‖V‖ = 1 := by change ‖e v.val‖ = 1; simp
  have xperp := (Submodule.mem_orthogonal L _).mp x₀.property.1 V hV
  have Vperp : V ∈ Hᗮ := (Submodule.mem_orthogonal H V).mpr (fun y hy =>
    (real_inner_comm _ _).trans ((Submodule.mem_orthogonal L _).mp hy.1 V hV))
  have pz : V+(x₀:Space n) ≠ 0 := by
    intro hz
    have hh := congrArg (inner ℝ V) hz
    simp [inner_add_right,xperp,real_inner_self_eq_norm_sq,hunit] at hh
  have ha : a ≠ 0 := by intro h; simp [h] at unit
  have pa : inner ℝ (V+(x₀:Space n)) a = 0 := by
    rw [inner_add_left,(Submodule.mem_orthogonal L _).mp axis _ hV,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp x₀.property.2,zero_add]
  have mr : Module.finrank ℝ M = k+2 := by
    have H' := lineFacePlane_rank _ _ pz ha pa
    change Module.finrank ℝ M + 2 = n at H'; omega
  have er : Module.finrank ℝ E = s.card+1 := by
    have h := finrank_facet e v; change Module.finrank ℝ E = d-1 at h; omega
  have split := chart_face_plane L V a hV hunit axis x₀
  let Y := exposedBody B u
  let D := localFacet e A v
  let G (i : Fin k) := if i ∈ s then D else exposedBody (F i) u
  have hy : Y = embeddedBody e (exposedBody A v) := by
    apply exposed_embedded_on_chart L e A v u ((x₀ : Space n) + t•a) (Lᗮ.add_mem x₀.property.1 (Lᗮ.smul_mem t axis)) c hc
    simpa [add_assoc] using chart
  have tr : Translated (M.orthogonalProjection '' Y.carrier) (M.orthogonalProjection '' D.carrier) := by
    rw [hy]; exact translated_projection M (localFacet_translate e A v)
  have same (K : Body n) : Translated (M.orthogonalProjection '' K.carrier) (M.orthogonalProjection '' K.carrier) :=
    ⟨0,by simp⟩
  have switch : polarization volume (all.map fun K => M.orthogonalProjection '' K.carrier) =
      polarization volume ((M.orthogonalProjection '' D.carrier) :: (M.orthogonalProjection '' (exposedBody Z u).carrier) ::
      List.ofFn fun i => M.orthogonalProjection '' (G i).carrier) := by
    apply polarization_of_translated
    simp only [all,List.map_cons,List.map_ofFn,Function.comp_def]
    apply List.Forall₂.cons tr
    apply List.Forall₂.cons (same _)
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi _
    let j : Fin k := ⟨i,by simpa using hi⟩
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    change Translated (M.orthogonalProjection '' (exposedBody (if j ∈ s then B else F j) u).carrier)
      (M.orthogonalProjection '' (G j).carrier)
    by_cases hj : j ∈ s
    · simpa only [G,if_pos hj] using tr
    · simpa only [G,if_neg hj] using same (exposedBody (F j) u)
  have factor := repeated_saturated_split M E T split.1 split.2 mr s er D (exposedBody Z u)
    (localFacet_inside e A v) G (fun i hi => by simp [G,hi])
  have atom := localFacet_volume_atom e A v (by omega) poly ξ area
  have deg : s.card+1 = d-1 := by omega
  have localmass : polarization volume (List.replicate (s.card+1) (Subtype.val ⁻¹' D.carrier : Set E)) =
      (ξ : Measure (Dir d)).real {v} := deg ▸ atom
  have flat (i : Fin outside.length) : ∀ x ∈ (outside.get i).carrier, ∀ y ∈ (outside.get i).carrier,
      inner ℝ (x-y) (V+(x₀ : Space n)) = 0 := by
    have hm := List.get_mem outside i
    simp only [outside,List.mem_cons,List.mem_map] at hm
    rcases hm with he | ⟨j,hj,he⟩
    · rw [he]; exact affine_chart_face_flat Z V _ a u t c hc chart parZ
    · rw [←he]; exact affine_chart_face_flat (F j) V _ a u t c hc chart (parF j (by simpa using hj))
  have comp := tilted_complement_eq_fiberEdgeWeight Lᗮ a x₀ V hunit Vperp outside.get flat
  have ordered : (T.orthogonalProjection '' (exposedBody Z u).carrier) ::
      ((Finset.univ \ s).sort (· ≤ ·)).map (fun i => T.orthogonalProjection '' (G i).carrier) =
      List.ofFn (fun i : Fin outside.length => T.orthogonalProjection '' (outside.get i).carrier) := by
    rw [show (fun i : Fin outside.length => T.orthogonalProjection '' (outside.get i).carrier) =
      (fun K : Body n => T.orthogonalProjection '' K.carrier) ∘ outside.get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [outside,List.map_cons,List.map_map,Function.comp_def]
    congr 1
    exact List.map_congr_left (fun i hi => by simp [G,show i ∉ s by simpa using hi])
  rw [switch,factor,localmass,ordered,comp]
  rw [show n-2=k+2 by omega,←deg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end AFStability.Graph
