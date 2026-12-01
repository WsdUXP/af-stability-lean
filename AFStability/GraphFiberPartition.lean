import AFStability.GraphFiberCover

/-! Measurable transverse fibers, their disjoint partition of the ambient
mixed area, and the normalization of affine coordinates on each chart. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k n : ℕ}

def sphericalFiber (E : Submodule ℝ (Space n)) (v : Dir n) : Set (Dir n) :=
  {u | E.starProjection u.val ≠ 0 ∧ E.starProjection u.val = ‖E.starProjection u.val‖ • v.val}

def sphericalEquator (E : Submodule ℝ (Space n)) : Set (Dir n) := {u | u.val ∈ Eᗮ}

theorem measurable_sphericalFiber (E : Submodule ℝ (Space n)) (v : Dir n) : MeasurableSet (sphericalFiber E v) := by
  have p := E.starProjection.continuous.comp (continuous_subtype_val (p:=fun x : Space n => x ∈ Metric.sphere 0 1))
  exact (isClosed_eq p continuous_const).isOpen_compl.measurableSet.inter (isClosed_eq p (p.norm.smul continuous_const)).measurableSet

theorem measurable_sphericalEquator (E : Submodule ℝ (Space n)) : MeasurableSet (sphericalEquator E) := by
  have he : sphericalEquator E = {u : Dir n | E.starProjection u.val = 0} :=
    Set.ext (fun u => (E.starProjection_apply_eq_zero_iff).symm)
  rw [he]
  exact (isClosed_eq (E.starProjection.continuous.comp continuous_subtype_val) continuous_const).measurableSet

theorem sphericalFiber_disjoint (E : Submodule ℝ (Space n)) {v w : Dir n} (hne : v ≠ w) :
    Disjoint (sphericalFiber E v) (sphericalFiber E w) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact hne (Subtype.ext ((smul_right_injective (Space n) (norm_ne_zero_iff.mpr hu.1)) (hu.2.symm.trans hv.2)))

theorem equator_disjoint_fiber (E : Submodule ℝ (Space n)) (v : Dir n) :
    Disjoint (sphericalEquator E) (sphericalFiber E v) :=
  Set.disjoint_left.mpr (fun _ hu hf => hf.1 (E.starProjection_apply_eq_zero_iff.mpr hu))

theorem project_chart_ray (E : Submodule ℝ (Space n)) {v u : Dir n} (hv : v.val ∈ E)
    {t : ℝ} (ht : 0 < t) {x : Space n} (hx : x ∈ Eᗮ) (he : u.val = t • (v.val+x)) :
    u ∈ sphericalFiber E v ∧ ‖E.starProjection u.val‖ = t := by
  have hp : E.starProjection u.val = t • v.val := by
    rw [he,map_smul,map_add,Submodule.starProjection_eq_self_iff.mpr hv,E.starProjection_apply_eq_zero_iff.mpr hx,add_zero]
  have normv : ‖v.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using v.property
  have hn : ‖E.starProjection u.val‖ = t := by simp [hp,norm_smul,abs_of_pos ht,normv]
  exact ⟨⟨norm_ne_zero_iff.mp (hn.trans_ne ht.ne'),hp.trans (by rw [hn])⟩,hn⟩

/-- The factor multiplying a spherical point in its affine chart is exactly
sqrt(1+‖x‖²), by orthogonality of v and x. -/
theorem sphericalFiber_coordinates (E : Submodule ℝ (Space n)) {v u : Dir n}
    (hv : v.val ∈ E) (hu : u ∈ sphericalFiber E v) : ∃ x ∈ Eᗮ,
    Real.sqrt (1+‖x‖^2) • u.val = v.val+x := by
  let p := E.starProjection u.val
  let r := ‖p‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hu.1
  let x := r⁻¹ • (u.val-p)
  have hx : x ∈ Eᗮ := Eᗮ.smul_mem _ (E.sub_starProjection_mem_orthogonal _)
  have sum : r⁻¹ • u.val = v.val+x := by
    calc
      _ = r⁻¹ • (p+(u.val-p)) := by abel_nf
      _ = v.val+x := by rw [smul_add,show r⁻¹ • p = v.val from by rw [show p = r • v.val from hu.2,smul_smul,inv_mul_cancel₀ hr,one_smul]]
  have nv : ‖v.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using v.property
  have nu : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
  have pyth : ‖v.val+x‖^2 = 1+‖x‖^2 := by
    rw [norm_add_sq_real,(Submodule.mem_orthogonal _ _).mp hx _ hv,nv];ring
  have normsum := congrArg norm sum
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),nu,mul_one] at normsum
  refine ⟨x,hx,?_⟩
  rw [←pyth,Real.sqrt_sq (norm_nonneg _),←normsum,sum]

/-- Equator and fibers are actual restrictions, even when some sectors
have zero measure or the index set is empty. -/
theorem fiber_partition {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (atoms : Finset (Dir (k+2)))
    (inside : ∀ v ∈ atoms, v.val ∈ blockSpace C a.val) (covers : ∀ v ∈ supp ξ, v ∈ atoms)
    (X : Body (k+2)) :
    let μ := PartI.area C X
    let E := blockSpace C a.val
    μ = μ.restrict (sphericalEquator E) + ∑ v : atoms, μ.restrict (sphericalFiber E v.val) := by
  classical
  let μ := PartI.area C X
  let E := blockSpace C a.val
  let S : Option (↥atoms) → Set (Dir (k+2)) := fun i => i.elim (sphericalEquator E) (fun v => sphericalFiber E v.val)
  have meas (i) : MeasurableSet (S i) := by cases i with
    | none => exact measurable_sphericalEquator E
    | some v => exact measurable_sphericalFiber E v
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro i j h
    cases i with
    | none => cases j with
              | none => exact (h rfl).elim
              | some j => exact equator_disjoint_fiber E _
    | some i => cases j with
                | none => exact (equator_disjoint_fiber E _).symm
                | some j => exact sphericalFiber_disjoint E (fun e => h (congrArg some (Subtype.ext e)))
  have all : ∀ᵐ u : Dir (k+2) ∂(μ : Measure _), u ∈ ⋃ i, S i := by
    filter_upwards [ae_mem_supp μ] with u hu
    rcases finite_intrinsic_fiber_cover a hi atoms inside covers X u hu with he | ⟨v,hv,t,ht,x,hx,he⟩
    · exact mem_iUnion.mpr ⟨none,he⟩
    · exact mem_iUnion.mpr ⟨some ⟨v,hv⟩,(project_chart_ray E (inside v hv) ht hx he).1⟩
  change μ = μ.restrict (S none) + ∑ v, μ.restrict (S (some v))
  rw [←Fintype.sum_option (fun i => μ.restrict (S i))]
  have full : μ.restrict (⋃ i, S i) = μ := FiniteMeasure.toMeasure_injective (Measure.restrict_eq_self_of_ae_mem all)
  apply full.symm.trans
  simpa using FiniteMeasure.restrict_biUnion_finset (μ:=μ) (T:=Finset.univ) (s:=S)
    (fun _ _ _ _ hij => dis hij) meas

theorem ae_fiber_location (E : Submodule ℝ (Space n)) (μ : Area n) (v : Dir n) (hv : v.val ∈ E) :
    ∀ᵐ u : Dir n ∂(μ.restrict (sphericalFiber E v) : Measure _),
      ∃ x ∈ Eᗮ, Real.sqrt (1+‖x‖^2) • u.val = v.val+x := by
  rw [FiniteMeasure.restrict_measure_eq]
  exact (ae_restrict_mem (μ:=(μ : Measure (Dir n))) (measurable_sphericalFiber E v)).mono (fun _ h => sphericalFiber_coordinates E hv h)

theorem ae_equator_location (E : Submodule ℝ (Space n)) (μ : Area n) :
    ∀ᵐ u : Dir n ∂(μ.restrict (sphericalEquator E) : Measure _), u.val ∈ Eᗮ := by
  rw [FiniteMeasure.restrict_measure_eq]
  exact ae_restrict_mem (μ:=(μ : Measure (Dir n))) (measurable_sphericalEquator E)

/-- The projection formula after testing the Kronecker interpolation at
one intrinsic atom. The density is the length of the orthogonal projection
of the unit ambient direction. The same coefficient works for every atom. -/
theorem projected_fiber_mass {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (atoms : Finset (Dir (k+2)))
    (inside : ∀ v ∈ atoms, v.val ∈ blockSpace C a.val) (covers : ∀ v ∈ supp ξ, v ∈ atoms)
    (X : Body (k+2)) :
    let μ := PartI.area C X
    let E := blockSpace C a.val
    ∃ c : ℝ, (∀ z ∈ blockVirtual E, form C z (atom X) = c * blockIntegral ξ z) ∧
      ∀ v ∈ atoms, (∫ u : Dir (k+2), ‖E.starProjection u.val‖ ∂(μ.restrict (sphericalFiber E v) : Measure _)) =
        ((k+2 : ℕ) : ℝ) * c * (ξ : Measure _).real {v} := by
  classical
  let E := blockSpace C a.val
  let μ := PartI.area C X
  obtain ⟨c,hc⟩ := Gluing.frozen_original_projection a hi X
  refine ⟨c,hc,fun v _ => ?_⟩
  let value (w : Dir (k+2)) : ℝ := if w = v then 1 else 0
  obtain ⟨z,hz,hval,hE⟩ := intrinsic_chart_interpolation E atoms inside value
  have hz' := mem_blockVirtual_of_support z (fun K hK => (hz K hK).2)
  have intrinsic : blockIntegral ξ z = (ξ : Measure _).real {v} := by
    change (∫ u, eval z u ∂(ξ : Measure _)) = _
    calc
      _ = ∫ u, ({v} : Set _).indicator (fun _ => (1:ℝ)) u ∂(ξ : Measure _) := by
        apply integral_congr_ae
        filter_upwards [ae_mem_supp ξ] with u hu
        have hv := hval u (covers u hu) 0 Eᗮ.zero_mem
        simpa [homogeneousEval_dir,Set.indicator,value] using hv
      _ = _ := integral_indicator_one (μ:=(ξ : Measure (Dir (k+2)))) (measurableSet_singleton v)
  have ambient : ∀ᵐ u : Dir (k+2) ∂(μ : Measure _), eval z u =
      (sphericalFiber E v).indicator (fun q : Dir (k+2) => ‖E.starProjection q.val‖) u := by
    filter_upwards [ae_mem_supp μ] with u hu
    rcases finite_intrinsic_fiber_cover a hi atoms inside covers X u hu with he | ⟨w,hw,t,ht,x,hx,coord⟩
    · have hnot := Set.disjoint_left.mp (equator_disjoint_fiber E v) (show u ∈ sphericalEquator E from he)
      rw [Set.indicator_of_notMem hnot,←homogeneousEval_dir,hE _ he]
    · obtain ⟨hf,hn⟩ := project_chart_ray E (inside w hw) ht hx coord
      rw [←homogeneousEval_dir,coord,homogeneousEval_smul _ _ ht.le,hval w hw x hx]
      by_cases h : w = v
      · subst w; simp [value,hf,hn]
      · have hv := Set.disjoint_left.mp (sphericalFiber_disjoint E h) hf
        simp [value,h,hv]
  change (∫ u : Dir (k+2) in sphericalFiber E v, ‖E.starProjection u.val‖ ∂(μ : Measure _)) = _
  rw [←integral_indicator (measurable_sphericalFiber E v),←integral_congr_ae ambient,
    virtual_area_representation C X μ (PartI.area_spec _ _) z,hc z hz',intrinsic,mul_assoc]

/-- Eliminate the projection coefficient by testing the intrinsic unit ball.
This expresses the projected mass using only the two actual area measures
and the mixed volume of the block ball. -/
theorem projected_fiber_mass_normalized {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (atoms : Finset (Dir (k+2)))
    (inside : ∀ v ∈ atoms, v.val ∈ blockSpace C a.val) (covers : ∀ v ∈ supp ξ, v ∈ atoms)
    (X : Body (k+2)) (v : Dir (k+2)) (hv : v ∈ atoms) :
    let μ := PartI.area C X
    let E := blockSpace C a.val
    (ξ.mass:ℝ) * (∫ u : Dir (k+2), ‖E.starProjection u.val‖ ∂(μ.restrict (sphericalFiber E v) : Measure _)) =
      ((k+2 : ℕ) : ℝ) * mv C (subspaceBall E) X * (ξ : Measure _).real {v} := by
  let E := blockSpace C a.val
  let B := subspaceBall E
  obtain ⟨c,hc,mass⟩ := projected_fiber_mass a hi atoms inside covers X
  have sub : B.carrier ⊆ E := fun _ h => h.2
  have bi : blockIntegral ξ (atom B) = (ξ.mass:ℝ) := by
    change (∫ u, eval (atom B) u ∂(ξ : Measure _)) = _
    rw [eval_atom,hi.2 B sub, intrinsic_ball_mass hi]
  have factor := hc (atom B) (atom_mem_blockVirtual sub)
  rw [form_atom,bi] at factor
  dsimp only
  rw [mass v hv,show mv C (subspaceBall (blockSpace C a.val)) X = c*(ξ.mass:ℝ) from factor]
  ring

end AFStability.Graph
