import AFStability.GraphEquatorialMeasure
import AFStability.GraphMeasuredArcs

/-! The fixed equatorial arcs in the same oriented, arclength-parametrized
coordinates as the spherical mixed-volume pairing. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k n d : ℕ}

namespace CircleFrame
variable {P : Submodule ℝ (Space n)} (F : CircleFrame P)

def tangent (s : ℝ) := -Real.sin s • F.p + Real.cos s • F.q

theorem unit_tangent (s : ℝ) : ‖F.tangent s‖ = 1 := by
  simpa only [(hasDerivAt_circle F.p F.q s).deriv,tangent] using circle_speed F.p F.q F.unitP F.unitQ F.orth s

theorem tangent_orth (s : ℝ) : inner ℝ (F.spherical s).val (F.tangent s) = 0 := by
  change inner ℝ (circle F.p F.q s) (F.tangent s) = 0
  have rev : inner ℝ F.q F.p = 0 := (real_inner_comm _ _).trans F.orth
  simp [circle,tangent,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    rev,F.orth,F.unitP,F.unitQ]; ring

theorem circle_shift (l s : ℝ) : circle (F.spherical l).val (F.tangent l) s = (F.spherical (s+l)).val := by
  change circle (circle F.p F.q l) (F.tangent l) s = circle F.p F.q (s+l)
  simp only [circle,tangent,Real.cos_add,Real.sin_add]; module

end CircleFrame

namespace EquatorialSubdivision
variable {C : Refs k} {a : MaxBlock C} {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : EquatorialSubdivision C a e)

def directions (A : Body d) : Directions (k+2) H.Edge where
  start i := (H.arcp i (H.left i)).val
  tangent i := (H.frame i.1 i.2.1).tangent (H.left i)
  unitStart i := by simp
  unitTangent i := (H.frame i.1 i.2.1).unit_tangent (H.left i)
  orthogonal i := (H.frame i.1 i.2.1).tangent_orth (H.left i)
  len i := H.right i - H.left i
  lengthPos i := sub_pos.mpr (H.interval_pos i)
  weight i := (k+1:ℝ)*H.coefficient A i

theorem directions_short (A : Body d) (i : H.Edge) : (H.directions A).len i < Real.pi :=
  (H.frame i.1 i.2.1).interval_short H.vertices H.marks i.2.2.property

theorem directions_arc (A : Body d) (i : H.Edge) (s : ℝ) :
    (H.directions A).unitArc i s = H.arcp i (s+H.left i) :=
  Subtype.ext ((H.frame i.1 i.2.1).circle_shift _ _)

theorem directions_energy (A : Body d) (z : Virtual (k+2)) :
    (∑ i : H.Edge, (H.directions A).weight i *
      (let h := fun t => homogeneousEval z ((H.directions A).arc i t)
       ∫ t in (0:ℝ)..(H.directions A).len i, h t ^ 2 - deriv h t ^ 2)) =
      -(k+1 : ℝ)*H.angularEnergy A z := by
  simp only [angularEnergy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let f := fun t => eval z (H.arcp i t)
  let l := H.left i
  let r := H.right i
  have hh : (fun t => homogeneousEval z ((H.directions A).arc i t)) = fun t => f (t+l) := by
    funext t
    exact (homogeneousEval_dir z ((H.directions A).unitArc i t)).trans (congrArg (eval z) (H.directions_arc A i t))
  have hh' (t : ℝ) : homogeneousEval z ((H.directions A).arc i t) = f (t+l) := congrFun hh t
  simp only [hh,hh',deriv_comp_add_const]
  change ((k+1:ℝ)*H.coefficient A i) * (∫ t in (0:ℝ)..r-l, f (t+l)^2-deriv f (t+l)^2) =
    -(k+1:ℝ)*(H.coefficient A i*(∫ t in l..r, deriv f t^2-f t^2))
  have hs := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=r-l) (fun t => f t^2-deriv f t^2) l
  simp only [zero_add,sub_add_cancel] at hs
  have neg : (∫ t in l..r, f t^2-deriv f t^2) = -(∫ t in l..r, deriv f t^2-f t^2) := by
    rw [←intervalIntegral.integral_neg]; simp only [neg_sub]
  rw [hs,neg]
  ring


theorem directions_arclength (A : Body d) : (H.directions A).arcMeasure = H.arclength A := by
  unfold Directions.arcMeasure arclength
  apply Finset.sum_congr rfl
  intro i _
  let l := H.left i
  let r := H.right i
  let shift (t : ℝ) := t+l
  have shiftMeas : Measurable shift := (continuous_id.add continuous_const).measurable
  have arcMeas : Measurable (H.arcp i) := by
    apply Continuous.measurable; apply Continuous.subtype_mk; unfold circle; fun_prop
  have transported : Measure.map shift (volume.restrict (Ioc 0 (r-l))) = volume.restrict (Ioc l r) := by
    have Hs := ((measurePreserving_add_right (volume : Measure ℝ) l).restrict_preimage (s:=Ioc l r) measurableSet_Ioc).map_eq
    simpa only [preimage_add_const_Ioc,sub_self] using Hs
  have he : (H.directions A).unitArc i = H.arcp i ∘ shift := funext (H.directions_arc A i)
  have hc : (H.directions A).weight i / (k+1:ℝ) = H.coefficient A i := by
    change (k+1:ℝ)*_ / (k+1:ℝ) = _
    field_simp
  rw [hc,he,←Measure.map_map arcMeas shiftMeas]
  change _ • Measure.map _ (Measure.map shift (volume.restrict (Ioc 0 (r-l)))) = _
  rw [transported]

end EquatorialSubdivision
end AFStability.Graph
