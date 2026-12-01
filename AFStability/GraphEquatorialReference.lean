import AFStability.GraphEquatorialSplit
import AFStability.EquatorialControl

/-! The reference equatorial trace estimate in Lemma 1.7. Construct the
virtual extension on the actual transverse chart segments and rays, then
identify its ambient energy with the equatorial energy. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry AFStability.OneBlock MeasureTheory Set Filter Topology
variable {k n d : ℕ} {J : Type*}

namespace Directions

/-- Transverse angular energy with the ordinary mixed-area normalization. -/
def transverseEnergy [Fintype J] (B : Directions (k+2) J) (z : Virtual (k+2)) : ℝ :=
  (∑ i, B.weight i * (let f := fun t => homogeneousEval z (B.arc i t)
    ∫ t in (0:ℝ)..B.len i, deriv f t^2-f t^2)) / (k+1:ℝ)

/-- The point on a bounded piece has `w = 0`. On an unbounded piece the
base lies in the same fixed ball and the ray direction belongs to U. -/
def ChartFootprints (B : Directions n J) (E : Submodule ℝ (Space n)) (U : Set (Dir n)) (R : ℝ) : Prop :=
  ∀ i, B.weight i ≠ 0 → ∀ s ∈ Ioo 0 (B.len i),
    ∃ (v : Dir n) (x w : Space n) (t r : ℝ), v.val ∈ E ∧ x ∈ Eᗮ ∧ w ∈ Eᗮ ∧ ‖x‖ ≤ R ∧
      (w = 0 ∨ ∃ u ∈ U, u.val = w) ∧ 0 ≤ t ∧ 0 < r ∧ (B.unitArc i s).val = r • (v.val+(x+t•w))

theorem footprints_avoid {B : Directions n J} {E : Submodule ℝ (Space n)} {U R} (h : B.ChartFootprints E U R) :
    ∀ i, B.weight i ≠ 0 → ∀ s ∈ Ioo 0 (B.len i), B.unitArc i s ∉ sphericalEquator E := by
  intro i hi s hs
  obtain ⟨v,x,w,t,r,hv,hx,hw,_,_,_,hr,he⟩ := h i hi s hs
  exact fun h0 => (project_chart_ray E hv hr (Eᗮ.add_mem hx (Eᗮ.smul_mem t hw)) he).1.1
    (E.starProjection_apply_eq_zero_iff.mpr h0)

theorem transverseEnergy_zero [Fintype J] (B : Directions (k+2) J) (z : Virtual (k+2))
    (nz : ∀ i, B.weight i ≠ 0 → ∀ t ∈ Ioo 0 (B.len i), eval z (B.unitArc i t) = 0) :
    B.transverseEnergy z = 0 := by
  unfold transverseEnergy
  rw [Finset.sum_eq_zero]; simp
  intro i _
  by_cases h : B.weight i = 0
  · simp [h]
  let f (t : ℝ) := homogeneousEval z (B.arc i t)
  have he (t : ℝ) (ht : t ∈ Ioo 0 (B.len i)) : f t = 0 :=
    (homogeneousEval_dir z (B.unitArc i t)).trans (nz i h t ht)
  suffices hh : (∫ t in (0:ℝ)..B.len i, deriv f t^2-f t^2) = 0 by exact mul_eq_zero_of_right _ hh
  trans ∫ _ in (0:ℝ)..B.len i, (0:ℝ)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (B.len i)] with t ht
    intro ht'
    rw [Set.uIoc_of_le (B.lengthPos i).le] at ht'
    have inside : t ∈ Ioo 0 (B.len i) := ⟨ht'.1,lt_of_le_of_ne ht'.2 ht⟩
    have same : f =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := Filter.mem_of_superset (isOpen_Ioo.mem_nhds inside) he
    simp [he _ inside,same.deriv_eq]
  · simp

end Directions

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

theorem angularEnergy_congr (A : Body d) (z w : Virtual (k+2))
    (same : ∀ u : Dir (k+2), u.val ∈ (blockSpace C a.val)ᗮ → eval z u = eval w u) :
    H.angularEnergy A z = H.angularEnergy A w := by
  have eq (i : H.Edge) : (fun t => eval z (H.arcp i t)) = fun t => eval w (H.arcp i t) :=
    funext fun t => same _ (H.arc_mem_equator i t)
  unfold angularEnergy
  apply Finset.sum_congr rfl
  intro i _
  simp only [fun t => congrFun (eq i) t]

private theorem nonpos_on_block_trace {T : Refs k} (ht : Critical T) (b : MaxBlock T)
    (z : Virtual (k+2)) (zero : ∀ u ∈ supp (PartI.area T (subspaceBall (blockSpace T b.val))), eval z u = 0) :
    form T z z ≤ 0 := by
  let B := atom (ball (k+2))
  let p := criticalBall T b
  let ν := PartI.area T (subspaceBall (blockSpace T b.val))
  have hz := virtual_area_representation T _ ν (PartI.area_spec _ _) z
  rw [integral_eq_zero_of_ae (by filter_upwards [ae_mem_supp ν] with u hu using zero u hu)] at hz
  have z0 : form T z p = 0 := (mul_eq_zero.mp hz.symm).resolve_left (by positivity)
  have block := blockBall_tests_of_spaces (T:=T) ht (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)
  have pos : 0 < form T p B := block.2.2 b
  have nil : form T p p = 0 := block.1 b
  let t := form T z B / form T p B
  have tB : t * form T p B = form T z B := div_mul_cancel₀ _ pos.ne'
  have prim : form T (z-t•p) B = 0 := by simp [tB]
  have rev := (form_symm T p z).trans z0
  have hm := PartI.primitive T (PartI.ball_positive T ht) (z-t•p) prim
  simpa [z0,rev,nil] using hm

variable [Fintype J]

/-- At the fixed polytopal reference, the equatorial form on zero traces
is nonnegative and controls the actual equatorial L¹ trace. -/
theorem reference_control (A : Body d) (T : Refs k) (ht : Critical T) (hp : ∀ i, isPoly (T i))
    (b : MaxBlock T) (spaces : blockSpace T b.val = blockSpace C a.val) (B : Directions (k+2) J)
    (realized : ((H.directions A).append B).PolyhedralRefinements T) (pos : ∀ i, 0 ≤ B.weight i)
    (U : Set (Dir (k+2))) (base : supp (PartI.area T (subspaceBall (blockSpace T b.val))) ⊆ U)
    (R : ℝ) (foot : B.ChartFootprints (blockSpace C a.val) U R)
    {L : ℝ} (hL : 0 ≤ L)
    (compare : ∀ w ∈ unchangedVirtuals T b, ∃ t ∈ blockSpace T b.val,
      absIntegral (PartI.area T (ball _)) (virtualTrace _ w-Gluing.lin _ t) ≤
        L*absIntegral (PartI.area T (subspaceBall (blockSpace T b.val))) (virtualTrace _ w)) :
    ∃ K ≥ (0:ℝ), ∀ z : Virtual (k+2), (∀ u ∈ U, eval z u = 0) →
      0 ≤ H.angularEnergy A z ∧ absIntegral (H.area A) (virtualTrace _ z) ≤ K * Real.sqrt (H.angularEnergy A z) := by
  let E := blockSpace C a.val
  let θ := H.area A
  have restrict' := H.restrict_area_of_refinements A T B realized pos (Directions.footprints_avoid foot)
  have sub : (θ : Measure (Dir (k+2))) ≤ (PartI.area T (ball _) : Measure (Dir (k+2))) := by
    dsimp only [θ]; rw [←restrict',FiniteMeasure.restrict_measure_eq]; exact Measure.restrict_le_self
  have orth (u) (hu : u ∈ supp θ) : u.val ∈ (blockSpace T b.val)ᗮ := by rw [spaces]; exact H.area_support A hu
  obtain ⟨K,hK,bound⟩ := equatorial_control ht hp b θ sub orth hL compare
  refine ⟨K,hK,fun z hz => ?_⟩
  obtain ⟨w,eq,off⟩ := equatorial_extension E z R
  have equ (u : Dir (k+2)) (hu : u.val ∈ Eᗮ) : eval w u = eval z u := by
    simpa only [homogeneousEval_dir] using eq u.val hu
  have ho : ∀ i, B.weight i ≠ 0 → ∀ s ∈ Ioo 0 (B.len i), eval w (B.unitArc i s) = 0 := by
    intro i hi s hs
    obtain ⟨v,x,p,t,r,hv,hx,hp',hR,edge,ht',hr,hu⟩ := foot i hi s hs
    have vanish : homogeneousEval z p = 0 := by
      obtain p0 | ⟨datum,datumIn,dataEq⟩ := edge
      · simp [p0]
      · rw [←dataEq]; exact (homogeneousEval_dir z datum).trans (hz datum datumIn)
    rw [←homogeneousEval_dir w (B.unitArc i s),hu,homogeneousEval_smul w r hr.le,off v hv x p hx hp' hR vanish t ht',mul_zero]
  have baseZero (u) (hu : u ∈ supp (PartI.area T (subspaceBall (blockSpace T b.val)))) : eval w u = 0 := by
    have hmem : u.val ∈ (blockSpace T b.val)ᗮ := by
      rw [←block_measure_span ht b]; exact Submodule.subset_span ⟨u,hu,rfl⟩
    rw [spaces] at hmem
    exact (equ u hmem).trans (hz u (base hu))
  have en := H.energy_of_refinements A T B realized w
  change _ = _ + B.transverseEnergy w at en
  rw [B.transverseEnergy_zero w ho,add_zero,H.angularEnergy_congr A w z equ] at en
  have hw : 0 ≤ -form T w w := neg_nonneg.mpr (nonpos_on_block_trace ht b w baseZero)
  have en' : H.angularEnergy A z = (k+2:ℝ)*(-form T w w) := by linarith only [en]
  have ord : -form T w w ≤ H.angularEnergy A z := by rw [en']; exact le_mul_of_one_le_left hw (by exact_mod_cast (show 1 ≤ k+2 by omega))
  exact ⟨hw.trans ord,(bound z w (fun u hu => equ u (H.area_support A hu)) baseZero).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ord) hK)⟩

end EquatorialSubdivision
end AFStability.Graph
