import AFStability.GraphNetworkBounds
import AFStability.GraphMeasuredArcs

/-! Spherical directions determined by the actual affine network segments
and rays, and the conversion of their summed angular energies to the
Euclidean Dirichlet integral including every edge Jacobian. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
variable {n : ℕ}

namespace ChartLine
variable (L : ChartLine n)
def base (v : Space n) := L.width⁻¹ • (v+L.origin)
def tangent (v : Space n) (s : ℝ) := -Real.sin s • L.base v + Real.cos s • L.axis

theorem base_norm {v : Space n} (hv : ‖v‖ = 1) (perp : inner ℝ v L.origin = 0) : ‖L.base v‖ = 1 := by
  have hw : ‖v + L.origin‖ = L.width :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (offset_norm_sq _ _ hv perp))
  rw [base,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr L.width_pos.le),hw,inv_mul_cancel₀ L.width_pos.ne']

theorem base_perp {v : Space n} (hv : inner ℝ v L.axis = 0) : inner ℝ (L.base v) L.axis = 0 := by
  simp [base,real_inner_smul_left,inner_add_left,hv,L.perpendicular]

theorem spherical_shift (v : Space n) (l t : ℝ) :
    circle (circle (L.base v) L.axis l) (L.tangent v l) t = circle (L.base v) L.axis (t+l) := by
  simp only [circle,tangent,Real.cos_add,Real.sin_add]
  module

theorem spherical_orth (v : Space n) (hn : ‖L.base v‖ = 1) (hp : inner ℝ (L.base v) L.axis = 0) (t : ℝ) :
    inner ℝ (circle (L.base v) L.axis t) (L.tangent v t) = 0 := by
  have rev := (real_inner_comm (L.base v) L.axis).trans hp
  simp [circle,tangent,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hn,L.unit,hp,rev]; ring
end ChartLine

namespace ChartNetwork
variable {V S R : Type*} (G : ChartNetwork n V S R)

def initialAngle (e : S ⊕ R) := angle (G.line e).width (G.lo e)
def finalAngle : S ⊕ R → ℝ
  | .inl s => angle (G.line (.inl s)).width (G.hi s)
  | .inr _ => Real.pi/2

theorem angles_increase (strict : ∀ s, G.lo (.inl s) < G.hi s) (e : S ⊕ R) :
    G.initialAngle e < G.finalAngle e := by
  cases e with
  | inl s => exact Real.arctan_strictMono (div_lt_div_of_pos_right (strict s) (ChartLine.width_pos _))
  | inr r => exact Real.arctan_lt_pi_div_two _

theorem angles_short (e : S ⊕ R) : G.finalAngle e - G.initialAngle e < Real.pi := by
  have hlo := Real.neg_pi_div_two_lt_arctan (G.lo e/(G.line e).width)
  cases e with
  | inl s =>
    have hhi := Real.arctan_lt_pi_div_two (G.hi s/(G.line (.inl s)).width)
    change Real.arctan _ - Real.arctan _ < _;linarith
  | inr r => change Real.pi/2-Real.arctan _ < _;linarith

end ChartNetwork

variable {I : Type*} {V S R : I → Type*}
variable (G : ∀ i, ChartNetwork n (V i) (S i) (R i)) (v : I → Dir n)

structure ChartOrthogonality : Prop where
  origin : ∀ i e, inner ℝ (v i).val ((G i).line e).origin = 0
  axis : ∀ i e, inner ℝ (v i).val ((G i).line e).axis = 0

def networkDirections (m : I → ℝ) (perp : ChartOrthogonality G v)
    (strict : ∀ i s, (G i).lo (.inl s) < (G i).hi s) : Directions n (Σ i, S i ⊕ R i) where
  start q := let L := (G q.1).line q.2; circle (L.base (v q.1).val) L.axis ((G q.1).initialAngle q.2)
  tangent q := ((G q.1).line q.2).tangent (v q.1).val ((G q.1).initialAngle q.2)
  unitStart q := circle_norm _ _ (ChartLine.base_norm _ (by simp) (perp.origin _ _)) (ChartLine.unit _)
    (ChartLine.base_perp _ (perp.axis _ _)) _
  unitTangent q := by
    let L := (G q.1).line q.2
    simpa only [(hasDerivAt_circle _ _ _).deriv,ChartLine.tangent] using circle_speed (L.base (v q.1).val) L.axis
      (L.base_norm (by simp) (perp.origin _ _)) L.unit (L.base_perp (perp.axis _ _)) ((G q.1).initialAngle q.2)
  orthogonal q := ChartLine.spherical_orth _ _ (ChartLine.base_norm _ (by simp) (perp.origin _ _))
    (ChartLine.base_perp _ (perp.axis _ _)) _
  len q := (G q.1).finalAngle q.2 - (G q.1).initialAngle q.2
  lengthPos q := sub_pos.mpr ((G q.1).angles_increase (strict q.1) q.2)
  weight q := m q.1 * ((G q.1).weight q.2 * ((G q.1).line q.2).width)

theorem networkDirections_arc (m : I → ℝ) (perp : ChartOrthogonality G v)
    (strict : ∀ i s, (G i).lo (.inl s) < (G i).hi s) (q : Σ i, S i ⊕ R i) (t : ℝ) :
    (networkDirections G v m perp strict).arc q t =
      let L := (G q.1).line q.2; circle (L.base (v q.1).val) L.axis (t+(G q.1).initialAngle q.2) :=
  ChartLine.spherical_shift _ _ _ _

theorem network_angular_sum [Fintype I] [∀ i,Fintype (V i)] [∀ i,Fintype (S i)] [∀ i,Fintype (R i)]
    [∀ i,DecidableEq (V i)] (m : I → ℝ) (perp : ChartOrthogonality G v)
    (strict : ∀ i s, (G i).lo (.inl s) < (G i).hi s)
    (balance : ∀ i, (G i).Balanced) (z : Virtual n)
    (zero : ∀ i (r : R i), homogeneousEval z ((G i).line (.inr r)).axis = 0) :
    let B := networkDirections G v m perp strict
    (∑ q, B.weight q * (let f := fun t => homogeneousEval z (B.arc q t)
        ∫ t in (0:ℝ)..B.len q, deriv f t^2-f t^2)) = ∑ i, m i * (G i).dirichlet (v i).val z := by
  classical
  let B := networkDirections G v m perp strict
  have edge (i : I) (e : S i ⊕ R i) :
      let q := Sigma.mk i e
      B.weight q * (let f := fun t => homogeneousEval z (B.arc q t)
          ∫ t in (0:ℝ)..B.len q, deriv f t^2-f t^2) =
          m i * ((G i).weight e * (((G i).line e).width * ((G i).line e).sphericalEnergy
            (v i).val z ((G i).initialAngle e) ((G i).finalAngle e))) := by
    let l := (G i).initialAngle e
    let r := (G i).finalAngle e
    let f := ((G i).line e).angular (v i).val z
    have hh : (fun t => homogeneousEval z (B.arc ⟨i,e⟩ t)) = fun t => f (t+l) := by
      funext t;rw [show B.arc ⟨i,e⟩ t = _ from networkDirections_arc G v m perp strict ⟨i,e⟩ t];rfl
    dsimp only
    simp only [congrFun hh,deriv_comp_add_const]
    change (m i*((G i).weight e*((G i).line e).width)) * (∫ t in (0:ℝ)..r-l, deriv f (t+l)^2-f (t+l)^2) =
      m i*((G i).weight e*(((G i).line e).width*(∫ t in l..r, deriv f t^2-f t^2)))
    have eq := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=r-l) (fun t => deriv f t^2-f t^2) l
    simp only [zero_add,sub_add_cancel] at eq
    rw [eq]; ring
  dsimp only
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  trans ∑ e, m i * ((G i).weight e * (((G i).line e).width * ((G i).line e).sphericalEnergy
            (v i).val z ((G i).initialAngle e) ((G i).finalAngle e)))
  · apply Finset.sum_congr rfl
    intro e _
    exact edge i e
  rw [←Finset.mul_sum,Fintype.sum_sum_type]
  congr 1
  simpa only [ChartNetwork.initialAngle,ChartNetwork.finalAngle,ChartNetwork.dirichlet,
    ChartNetwork.edgeEnergy,Fintype.sum_sum_type] using (G i).energy (balance i) (v i).val z (zero i)

end AFStability.Graph
