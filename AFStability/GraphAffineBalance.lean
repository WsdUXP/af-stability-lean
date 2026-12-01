import AFStability.GraphNetworkDirections
import AFStability.GraphFaceMeasure

/-! Spherical balancing at an ordinary chart vertex implies balancing of the
actual affine edge directions. The chart-weight width cancels the speed
change of the inverse radial parametrization. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

def removeRadial (v x : Space n) : Space n →ₗ[ℝ] Space n :=
  LinearMap.id - (innerSL ℝ v).toLinearMap.smulRight (v+x)

theorem removeRadial_apply (v x y : Space n) :
    removeRadial v x y = y - inner ℝ v y • (v+x) := rfl

private theorem trig_chart (c t : ℝ) (hc : 0 < c) :
    Real.cos (angle c t) = c / radius c t ∧ Real.sin (angle c t) = t / radius c t := by
  have hr : 0 < radius c t := Real.sqrt_pos.mpr (by positivity)
  have he : 1 + (t/c)^2 = (c^2+t^2)/c^2 := by field_simp [hc.ne']
  have eq : Real.sqrt (1+(t/c)^2) = radius c t / c := by rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hc.le,radius]
  simp only [angle,Real.cos_arctan,Real.sin_arctan,eq]
  constructor <;> field_simp [hc.ne',hr.ne']

theorem ChartLine.unproject_unit_tangent (L : ChartLine n) (v : Dir n)
    (base_orth : inner ℝ v.val L.origin = 0) (axis_orth : inner ℝ v.val L.axis = 0) (t : ℝ) :
    removeRadial v.val (L.point t) (L.width • L.tangent v.val (angle L.width t)) =
      radius L.width t • L.axis := by
  let T := removeRadial v.val (L.point t)
  have onAxis : T L.axis = L.axis := by simp [T,removeRadial_apply,axis_orth]
  have onStart : T (v.val+L.origin) = (-t) • L.axis := by
    simp [T,removeRadial_apply,inner_add_right,base_orth,ChartLine.point]
  have val := trig_chart L.width t L.width_pos
  have hr : 0 < radius L.width t := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos L.width_pos) (sq_nonneg t))
  have sq : (radius L.width t)^2 = L.width^2+t^2 := Real.sq_sqrt (by positivity)
  change T _ = _
  rw [map_smul,ChartLine.tangent,map_add,map_smul,map_smul,ChartLine.base,map_smul,onStart,onAxis,
    val.1,val.2,smul_smul,smul_smul,←add_smul,smul_smul]
  congr 1
  field_simp [L.width_pos.ne',hr.ne']
  nlinarith [congrArg (fun x : ℝ => L.width * x) sq]

namespace ChartNetwork
variable {V S R : Type*} [Fintype S] [Fintype R] (G : ChartNetwork n V S R)

def outgoingSpherical (v : Dir n) : End S R → Space n
  | .inl e => (G.line e).tangent v.val (angle (G.line e).width (G.lo e))
  | .inr e => -(G.line (.inl e)).tangent v.val (angle (G.line (.inl e)).width (G.hi e))

theorem balanced_of_spherical [DecidableEq V] (v : Dir n)
    (orig : ∀ e, inner ℝ v.val (G.line e).origin = 0) (axis : ∀ e, inner ℝ v.val (G.line e).axis = 0)
    (centered : ∀ j, ∑ h ∈ Finset.univ.filter (fun h => G.vertex h = j),
      (G.weight (edge h) * (G.line (edge h)).width) • G.outgoingSpherical v h = 0) : G.Balanced := by
  intro j
  let T := removeRadial v.val (G.pos j)
  let r := Real.sqrt (1+‖G.pos j‖^2)
  have rp : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have eval (h : End S R) (hj : G.vertex h = j) :
      T ((G.weight (edge h) * (G.line (edge h)).width) • G.outgoingSpherical v h) =
        r • (G.weight (edge h) • G.outward h) := by
    cases h with
    | inl e =>
      change G.start e = j at hj
      have pt := (G.initial e).trans (congrArg G.pos hj)
      have er : radius (G.line e).width (G.lo e) = r := by
        rw [radius,(G.line e).point_radius,pt]
      change T ((G.weight e * (G.line e).width) • (G.line e).tangent _ _) = r • (G.weight e • (G.line e).axis)
      rw [mul_smul,map_smul,show T = removeRadial v.val ((G.line e).point (G.lo e)) by rw [pt],ChartLine.unproject_unit_tangent _ v (orig _) (axis _),er,smul_comm]
    | inr e =>
      let h := Sum.inl (β:=R) e
      change G.finish e = j at hj
      have pt := (G.final e).trans (congrArg G.pos hj)
      have er : radius (G.line h).width (G.hi e) = r := by rw [radius,(G.line h).point_radius,pt]
      change T ((G.weight h * (G.line h).width) • (-(G.line h).tangent _ _)) = r • (G.weight h • (-(G.line h).axis))
      rw [smul_neg,map_neg,smul_neg,smul_neg,mul_smul,map_smul,show T = removeRadial v.val ((G.line h).point (G.hi e)) by rw [pt],ChartLine.unproject_unit_tangent _ v (orig _) (axis _),er,smul_comm]
  have eq := congrArg T (centered j)
  rw [map_sum,map_zero] at eq
  let I := Finset.univ.filter (fun h : End S R => G.vertex h = j)
  have h : (∑ e ∈ I, T ((G.weight (edge e) * (G.line (edge e)).width) • G.outgoingSpherical v e)) =
      ∑ e ∈ I, r • (G.weight (edge e) • G.outward e) :=
    Finset.sum_congr rfl fun e he => eval e (Finset.mem_filter.mp he).2
  change (∑ e ∈ I, T _) = 0 at eq
  rw [h,←Finset.smul_sum] at eq
  exact (smul_eq_zero.mp eq).resolve_left rp.ne'

end ChartNetwork
end AFStability.Graph
