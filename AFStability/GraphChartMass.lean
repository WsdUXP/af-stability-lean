import AFStability.GraphFiberPartition
import AFStability.GraphMeasuredArcs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Control of unweighted spherical chart mass from the projected mass.
The arclength density on each constituent arc may have any nonnegative value. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k n : ℕ}

private theorem sin_endpoint_factor {l : ℝ} (hl : 0 < l) (hshort : l < Real.pi) :
    l * Real.sin l ≤ 2*(1-Real.cos l) := by
  let r := l/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hs : r < Real.pi/2 := by dsimp [r]; linarith
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hs⟩
  have sn := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.pi_pos])
  have tr := Real.le_tan hr.le hs
  rw [Real.tan_eq_sin_div_cos] at tr
  have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mp tr) (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) sn.le)
  rw [show l = 2*r from by dsimp [r];ring,Real.sin_two_mul,Real.cos_two_mul']
  nlinarith only [h,Real.sin_sq_add_cos_sq r]

/-- The endpoint trapezoid underestimates the integral of a scalar
coordinate of a shorter great-circle arc whenever its endpoint sum is nonnegative. -/
theorem spherical_trapezoid {l : ℝ} (hl : 0 < l) (hshort : l < Real.pi) (a b : ℝ)
    (hn : 0 ≤ a + (a*Real.cos l+b*Real.sin l)) :
    l*(a+(a*Real.cos l+b*Real.sin l)) ≤ 2*(∫ t in (0:ℝ)..l, a*Real.cos t+b*Real.sin t) := by
  have hi : (∫ t in (0:ℝ)..l, a*Real.cos t+b*Real.sin t) = a*Real.sin l+b*(1-Real.cos l) := by
    rw [intervalIntegral.integral_add (f:=fun t => a*Real.cos t) (g:=fun t => b*Real.sin t) ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_cos,integral_sin]
    simp
  have iden : (a*Real.sin l+b*(1-Real.cos l))*Real.sin l =
      (1-Real.cos l)*(a+(a*Real.cos l+b*Real.sin l)) := by
    linear_combination a * (Real.sin_sq_add_cos_sq l)
  have h := mul_le_mul_of_nonneg_right (sin_endpoint_factor hl hshort) hn
  rw [hi]
  apply (mul_le_mul_iff_left₀ (Real.sin_pos_of_pos_of_lt_pi hl hshort)).mp
  linarith only [h,iden]

/-- A finite point of an affine chart supplies the required positive
spherical projection at that endpoint. -/
theorem bounded_endpoint_projection (E : Submodule ℝ (Space n)) (v : Dir n) (hv : v.val ∈ E)
    {p x : Space n} {R : ℝ} (hx : x ∈ Eᗮ) (hR : ‖x‖ ≤ R)
    (hcoord : Real.sqrt (1+‖x‖^2) • p = v.val+x) :
    1 ≤ Real.sqrt (1+R^2) * inner ℝ v.val p := by
  have ee := congrArg (fun y : Space n => inner ℝ v.val y) hcoord
  have normv : ‖v.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using v.property
  have one : Real.sqrt (1+‖x‖^2)*inner ℝ v.val p = 1 := by
    simpa [inner_add_right,real_inner_smul_right,(Submodule.mem_orthogonal _ _).mp hx _ hv,real_inner_self_eq_norm_sq,normv] using ee
  have hp : 0 < inner ℝ v.val p := pos_of_mul_pos_right (one.trans_gt zero_lt_one) (Real.sqrt_nonneg _)
  exact one.ge.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by gcongr)) hp.le)

/-- The endpoint sum suffices for an individual arc. The opposite endpoint
may lie on the equator. -/
theorem arc_projected_integral {n : ℕ} (E : Submodule ℝ (Space n)) (v : Dir n) (hv : v.val ∈ E)
    (p t : Space n) {l B : ℝ} (hl : 0 < l) (hshort : l < Real.pi) (hB : 0 < B)
    (anchor : 1 ≤ B*(inner ℝ v.val p + inner ℝ v.val (circle p t l))) :
    l ≤ 2*B*(∫ s in (0:ℝ)..l, ‖E.starProjection (circle p t s)‖) := by
  let a := inner ℝ v.val p
  let b := inner ℝ v.val t
  have scalar (s : ℝ) : inner ℝ v.val (circle p t s) = a*Real.cos s + b*Real.sin s := by
    simp [circle,a,b,inner_add_right,real_inner_smul_right,mul_comm]
  rw [scalar] at anchor
  have hn : 0 ≤ a+(a*Real.cos l+b*Real.sin l) := by
    exact (pos_of_mul_pos_right (zero_lt_one.trans_le anchor) hB.le).le
  have cmp : (∫ s in (0:ℝ)..l, a*Real.cos s+b*Real.sin s) ≤
      ∫ s in (0:ℝ)..l, ‖E.starProjection (circle p t s)‖ := by
    apply intervalIntegral.integral_mono_on hl.le
    · exact ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable; unfold circle; fun_prop
    · intro s _
      rw [←scalar,←E.inner_orthogonalProjection_eq_of_mem_left ⟨v.val,hv⟩]
      simpa using real_inner_le_norm (⟨v.val,hv⟩ : E) (E.orthogonalProjection (circle p t s))
  have htrap := spherical_trapezoid hl hshort a b hn
  have scaled := mul_le_mul_of_nonneg_left (htrap.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))) hB.le
  have start := mul_le_mul_of_nonneg_left anchor hl.le
  dsimp only [a] at *
  linarith only [start,scaled]

namespace Directions
variable {ι : Type*} [Fintype ι]

/-- Integration against a finite family of constant spherical arc densities. -/
theorem integral_arcMeasure (A : Directions (k+2) ι) (positive : ∀ e, 0 ≤ A.weight e)
    (f : C(Dir (k+2),ℝ)) : (∫ u, f u ∂A.arcMeasure) =
      ∑ e, A.weight e / (k+1:ℝ) * (∫ s in (0:ℝ)..A.len e, f (A.unitArc e s)) := by
  rw [arcMeasure,integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg (positive e) (by positivity : 0 ≤ (k+1:ℝ))),
      smul_eq_mul,integral_map (A.continuous_unitArc e).aemeasurable f.continuous.aestronglyMeasurable,
      intervalIntegral.integral_of_le (A.lengthPos e).le]
  · intro e _
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply ((integrable_map_measure f.continuous.aestronglyMeasurable (A.continuous_unitArc e).aemeasurable)).mpr
    exact (f.continuous.comp (A.continuous_unitArc e)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- A continuous nonnegative test with zero integral vanishes on the *closed*
parameter interval of each positive-weight arc, endpoints included. -/
theorem zero_on_positive_arc (A : Directions (k+2) ι) (positive : ∀ e, 0 ≤ A.weight e)
    (f : C(Dir (k+2),ℝ)) (hf : ∀ u, 0 ≤ f u) (zero : (∫ u, f u ∂A.arcMeasure) = 0)
    (e : ι) (hp : 0 < A.weight e) : ∀ s ∈ Icc 0 (A.len e), f (A.unitArc e s) = 0 := by
  have cont (i : ι) : Continuous (fun t => f (A.unitArc i t)) := f.continuous.comp (A.continuous_unitArc i)
  have nonneg (i : ι) : 0 ≤ ∫ s in (0:ℝ)..A.len i, f (A.unitArc i s) :=
    intervalIntegral.integral_nonneg (A.lengthPos i).le (fun s _ => hf _)
  rw [A.integral_arcMeasure positive] at zero
  have terms := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (fun i _ => mul_nonneg (div_nonneg (positive i) (by positivity : 0 ≤ (k+1:ℝ))) (nonneg i))).mp zero
  have tzero := (mul_eq_zero.mp (terms e (Finset.mem_univ e))).resolve_left (div_pos hp (by positivity)).ne'
  intro s hs
  apply le_antisymm _ (hf _)
  by_contra! h
  exact (intervalIntegral.integral_pos (A.lengthPos e) (cont e).continuousOn (fun t _ => hf _) ⟨s,hs,h⟩).ne' tzero

end Directions

/-- On each positive arc the projected mass controls arclength. The arc
densities cancel in the resulting comparison, so the bound is uniform in
all their values and in the number of arcs. -/
theorem fiber_mass_le_projected {ι : Type*} [Fintype ι] (A : Directions (k+2) ι)
    (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (hv : v.val ∈ E)
    (μ : Area (k+2)) (density : (μ.restrict (sphericalFiber E v) : Measure (Dir (k+2))) = A.arcMeasure)
    (positive : ∀ e, 0 ≤ A.weight e) {B : ℝ} (hB : 0 < B)
    (short : ∀ e, 0 < A.weight e → A.len e < Real.pi)
    (endpoint : ∀ e, 0 < A.weight e → 1 ≤ B*(inner ℝ v.val (A.start e) + inner ℝ v.val (A.arc e (A.len e)))) :
    (μ.restrict (sphericalFiber E v) : Measure (Dir (k+2))).real univ ≤
      2*B*(∫ u : Dir (k+2), ‖E.starProjection u.val‖ ∂(μ.restrict (sphericalFiber E v) : Measure (Dir (k+2)))) := by
  let ν := μ.restrict (sphericalFiber E v)
  let proj : C(Dir (k+2),ℝ) := ⟨fun u => ‖E.starProjection u.val‖,
    (E.starProjection.continuous.comp continuous_subtype_val).norm⟩
  have mass : (ν : Measure (Dir (k+2))).real univ = ∫ u, (1:C(Dir (k+2),ℝ)) u ∂(ν : Measure (Dir (k+2))) := by simp
  change (ν : Measure (Dir (k+2))).real univ ≤ 2*B*(∫ u, proj u ∂(ν : Measure (Dir (k+2))))
  rw [mass,show (ν : Measure (Dir (k+2))) = A.arcMeasure from density,A.integral_arcMeasure positive,A.integral_arcMeasure positive,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases zero : A.weight e = 0
  · simp [zero]
  have hp := lt_of_le_of_ne (positive e) (Ne.symm zero)
  have comp := arc_projected_integral E v hv (A.start e) (A.tangent e) (A.lengthPos e) (short e hp) hB (endpoint e hp)
  have h := mul_le_mul_of_nonneg_left comp (div_nonneg (positive e) (by positivity : 0 ≤ (k+1:ℝ)))
  simpa only [ContinuousMap.one_apply,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
    mul_left_comm (2*B),proj,Directions.unitArc,Directions.arc,ContinuousMap.coe_mk] using h

/-- For the actual mixed area, the atom weight now appears explicitly in
the uniform upper bound for the unweighted chart mass. -/
theorem chart_mass_of_arclength {ι : Type*} [Fintype ι] (A : Directions (k+2) ι)
    {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (hξ : 0 < (ξ.mass : ℝ))
    (atoms : Finset (Dir (k+2))) (inside : ∀ v ∈ atoms, v.val ∈ blockSpace C a.val)
    (covers : ∀ v ∈ supp ξ, v ∈ atoms) (X : Body (k+2)) (v : Dir (k+2)) (hv : v ∈ atoms)
    (density : (((PartI.area C X).restrict (sphericalFiber (blockSpace C a.val) v)) : Measure (Dir (k+2))) = A.arcMeasure)
    (positive : ∀ e, 0 ≤ A.weight e) {B : ℝ} (hB : 0 < B)
    (short : ∀ e, 0 < A.weight e → A.len e < Real.pi)
    (endpoint : ∀ e, 0 < A.weight e → 1 ≤ B*(inner ℝ v.val (A.start e) + inner ℝ v.val (A.arc e (A.len e)))) :
    (((PartI.area C X).restrict (sphericalFiber (blockSpace C a.val) v)) : Measure (Dir (k+2))).real univ ≤
      (2*B*((k+2 : ℕ):ℝ)*mv C (subspaceBall (blockSpace C a.val)) X / (ξ.mass:ℝ))*(ξ : Measure (Dir (k+2))).real {v} := by
  have p := projected_fiber_mass_normalized a hi atoms inside covers X v hv
  dsimp only at p
  have h := fiber_mass_le_projected A (blockSpace C a.val) v (inside v hv) (PartI.area C X) density positive hB short endpoint
  apply (mul_le_mul_iff_right₀ hξ).mp
  calc
    _ ≤ (ξ.mass:ℝ)*(2*B*(∫ u : Dir (k+2), ‖(blockSpace C a.val).starProjection u.val‖
        ∂((PartI.area C X).restrict (sphericalFiber (blockSpace C a.val) v) : Measure (Dir (k+2))))) := mul_le_mul_of_nonneg_left h hξ.le
    _ = _ := by rw [mul_left_comm (ξ.mass:ℝ),p]; field_simp

/-- The nonnegative scalar projection on the open chart persists at both
endpoints of every positive arc, as a consequence of the density identity. -/
theorem arc_endpoints_nonnegative {ι : Type*} [Fintype ι] (A : Directions (k+2) ι)
    (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (hv : v.val ∈ E)
    (μ : Area (k+2)) (density : (μ.restrict (sphericalFiber E v) : Measure (Dir (k+2))) = A.arcMeasure)
    (positive : ∀ e, 0 ≤ A.weight e) (e : ι) (hp : 0 < A.weight e) :
    0 ≤ inner ℝ v.val (A.start e) ∧ 0 ≤ inner ℝ v.val (A.arc e (A.len e)) := by
  let f : C(Dir (k+2),ℝ) := ⟨fun u => max (-(inner ℝ v.val u.val)) 0,by fun_prop⟩
  have zero : (∫ u, f u ∂A.arcMeasure) = 0 := by
    rw [←density,FiniteMeasure.restrict_measure_eq]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=(μ : Measure (Dir (k+2)))) (measurable_sphericalFiber E v)] with u hu
    have he := E.inner_orthogonalProjection_eq_of_mem_left (⟨v.val,hv⟩ : E) u.val
    change inner ℝ v.val (E.starProjection u.val) = _ at he
    rw [hu.2,real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖v.val‖=1 from by simp,one_pow,mul_one] at he
    exact max_eq_right (neg_nonpos.mpr (he ▸ norm_nonneg _))
  have h := A.zero_on_positive_arc positive f (fun u => le_max_right _ _) zero e hp
  have off (s) (hs : s ∈ Icc 0 (A.len e)) : 0 ≤ inner ℝ v.val (A.arc e s) := by
    have ht := h s hs
    change max (-(inner ℝ v.val (A.arc e s))) 0 = 0 at ht
    exact neg_nonpos.mp ((le_max_left _ _).trans_eq ht)
  exact ⟨by simpa [Directions.arc,circle] using off 0 ⟨le_rfl,(A.lengthPos e).le⟩,
    off _ ⟨(A.lengthPos e).le,le_rfl⟩⟩

/-- A bounded affine endpoint on each positive arc is the only numerical
geometric information needed for the unweighted mass estimate. -/
theorem chart_mass_of_bounded_endpoints {ι : Type*} [Fintype ι] (A : Directions (k+2) ι)
    {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) (hξ : 0 < (ξ.mass : ℝ))
    (atoms : Finset (Dir (k+2))) (inside : ∀ v ∈ atoms, v.val ∈ blockSpace C a.val)
    (covers : ∀ v ∈ supp ξ, v ∈ atoms) (X : Body (k+2)) (v : Dir (k+2)) (hv : v ∈ atoms)
    (density : (((PartI.area C X).restrict (sphericalFiber (blockSpace C a.val) v)) : Measure (Dir (k+2))) = A.arcMeasure)
    (positive : ∀ e, 0 ≤ A.weight e) (short : ∀ e, 0 < A.weight e → A.len e < Real.pi)
    (R : ℝ) (bounded : ∀ e, 0 < A.weight e → ∃ x ∈ (blockSpace C a.val)ᗮ, ‖x‖ ≤ R ∧
      (Real.sqrt (1+‖x‖^2) • A.start e = v.val+x ∨ Real.sqrt (1+‖x‖^2) • A.arc e (A.len e) = v.val+x)) :
    (((PartI.area C X).restrict (sphericalFiber (blockSpace C a.val) v)) : Measure (Dir (k+2))).real univ ≤
      (2*Real.sqrt (1+R^2)*((k+2 : ℕ):ℝ)*mv C (subspaceBall (blockSpace C a.val)) X / (ξ.mass:ℝ))*(ξ : Measure (Dir (k+2))).real {v} := by
  let E := blockSpace C a.val
  apply chart_mass_of_arclength A a hi hξ atoms inside covers X v hv density positive (Real.sqrt_pos.mpr (by positivity)) short
  intro e hp
  have hpp := arc_endpoints_nonnegative A E v (inside v hv) (PartI.area C X) density positive e hp
  obtain ⟨x,hx,hR,anchor | anchor⟩ := bounded e hp
  · exact (bounded_endpoint_projection E v (inside v hv) hx hR anchor).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpp.2) (Real.sqrt_nonneg _))
  · exact (bounded_endpoint_projection E v (inside v hv) hx hR anchor).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpp.1) (Real.sqrt_nonneg _))

end AFStability.Graph
