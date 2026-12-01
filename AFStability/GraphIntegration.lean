import AFStability.GraphRay
import AFStability.GraphVirtual

/-! Weighted edge identities on an actual finite embedded network with
straight edges and unbounded rays. Vertex positions, incidence and the
balance of outgoing weights suffice. All energies are integrals of the
actual homogeneous virtual body along the specified lines and circles. -/
noncomputable section
open Filter MeasureTheory AFPart2.Geometry
open scoped Topology
namespace AFStability.Graph

variable {n : ℕ}
structure ChartLine (n : ℕ) where
  origin : Space n
  axis : Space n
  unit : ‖axis‖ = 1
  perpendicular : inner ℝ origin axis = 0

namespace ChartLine
variable (L : ChartLine n)
def width := Real.sqrt (1 + ‖L.origin‖^2)

theorem width_pos : 0 < L.width := Real.sqrt_pos.mpr (by positivity)

def point (t : ℝ) := L.origin + t • L.axis

theorem point_coordinate (t : ℝ) : inner ℝ (L.point t) L.axis = t := by
  simp [point,inner_add_left,real_inner_smul_left,L.perpendicular,L.unit]

theorem point_radius (t : ℝ) : L.width ^ 2 + t^2 = 1 + ‖L.point t‖^2 := by
  simp [point,width,norm_add_sq_real,real_inner_smul_right,L.perpendicular, norm_smul,L.unit,sq_abs,
    Real.sq_sqrt (show 0 ≤ 1+‖L.origin‖^2 by positivity)]
  ring

def angular (v : Space n) (f : Virtual n) (s : ℝ) :=
  homogeneousEval f (circle (L.width⁻¹ • (v+L.origin)) L.axis s)
def profile (v : Space n) (f : Virtual n) (t : ℝ) := homogeneousEval f (v + L.point t)

theorem pullback (v : Space n) (f : Virtual n) :
    chart L.width (L.angular v f) = L.profile v f := by
  funext t
  simpa only [angular,profile,point,add_assoc] using virtual_chart_eq f L.width_pos (v+L.origin) L.axis t

def sphericalEnergy (v : Space n) (f : Virtual n) (s₀ s₁ : ℝ) :=
  ∫ s in s₀..s₁, deriv (L.angular v f) s ^ 2 - L.angular v f s ^ 2

theorem segment (v : Space n) (f : Virtual n) (a b : ℝ) :
    L.width * L.sphericalEnergy v f (angle L.width a) (angle L.width b) =
      (∫ t in a..b, deriv (L.profile v f) t ^ 2) +
      (flux L.width (L.profile v f) a - flux L.width (L.profile v f) b) := by
  obtain ⟨K,hK⟩ := virtual_circle_lipschitz f (L.width⁻¹ • (v+L.origin)) L.axis
  have h := chart_energy_lipschitz L.width_pos (z := L.angular v f) hK a b
  rw [L.pullback] at h
  unfold sphericalEnergy
  linarith only [h]

theorem ray (v : Space n) (f : Virtual n) (a : ℝ) (zero : homogeneousEval f L.axis = 0) :
    L.width * L.sphericalEnergy v f (angle L.width a) (Real.pi/2) =
      (∫ t in Set.Ioi a, deriv (L.profile v f) t ^ 2) + flux L.width (L.profile v f) a := by
  obtain ⟨K,hK⟩ := virtual_circle_lipschitz f (L.width⁻¹ • (v+L.origin)) L.axis
  obtain ⟨M,hM⟩ := homogeneousEval_lipschitz f
  have hB : ∀ᶠ t : ℝ in atTop, |chart L.width (L.angular v f) t| ≤ M*‖v+L.origin‖ := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [L.pullback]
    simpa only [profile,point,add_assoc] using bounded_on_ray hM L.axis (v+L.origin) zero
      (fun r hr => homogeneousEval_smul f r hr _) t ht
  simpa only [L.pullback] using chart_ray_energy L.width_pos (z := L.angular v f) hK a hB
end ChartLine

/-- `S` indexes bounded segments and `R` indexes rays. Counts need not be
positive. The parameters along a segment increase from its first vertex to
its second.  All rays are oriented outward. -/
structure ChartNetwork (n : ℕ) (V S R : Type*) where
  pos : V → Space n
  line : S ⊕ R → ChartLine n
  weight : S ⊕ R → ℝ
  weight_pos : ∀ e, 0 < weight e
  start : S ⊕ R → V
  finish : S → V
  lo : S ⊕ R → ℝ
  hi : S → ℝ
  ordered : ∀ e, lo (.inl e) ≤ hi e
  initial : ∀ e, (line e).point (lo e) = pos (start e)
  final : ∀ e, (line (.inl e)).point (hi e) = pos (finish e)

namespace ChartNetwork
variable {V S R : Type*} (G : ChartNetwork n V S R)
abbrev End (S R : Type*) := (S ⊕ R) ⊕ S

def vertex : End S R → V := Sum.elim G.start G.finish
def edge : End S R → S ⊕ R := Sum.elim id Sum.inl
def parameter : End S R → ℝ := Sum.elim G.lo (fun i => -G.hi i)
def outward : End S R → Space n := Sum.elim (fun e => (G.line e).axis) (fun i => -(G.line (.inl i)).axis)

private theorem coord (h : End S R) : G.parameter h = inner ℝ (G.pos (G.vertex h)) (G.outward h) := by
  cases h with
  | inl e => simpa [parameter,vertex,outward,← G.initial e] using ((G.line e).point_coordinate (G.lo e)).symm
  | inr i => simp [parameter,vertex,outward,← G.final i,inner_neg_right,ChartLine.point_coordinate]

private theorem rad (h : End S R) : (G.line (edge h)).width^2 + G.parameter h ^ 2 = 1+‖G.pos (G.vertex h)‖^2 := by
  cases h with
  | inl e => simpa [parameter,vertex,edge,G.initial] using (G.line e).point_radius (G.lo e)
  | inr i => simpa [parameter,vertex,edge,G.final] using (G.line (.inl i)).point_radius (G.hi i)

variable [Fintype V] [Fintype S] [Fintype R] [DecidableEq V]
/-- Kirchhoff's condition in actual outgoing Euclidean directions. -/
def Balanced : Prop := ∀ j : V,
  ∑ e ∈ Finset.univ.filter (fun h => G.vertex h = j), G.weight (edge e) • G.outward e = 0

private theorem boundary_sum (balance : G.Balanced) (p : V → ℝ) :
    ∑ h : End S R, G.weight (edge h) * (G.parameter h * p (G.vertex h)^2 /
      ((G.line (edge h)).width^2 + G.parameter h^2)) = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ G.vertex]
  apply Finset.sum_eq_zero
  intro j _
  let I := Finset.univ.filter fun h => G.vertex h = j
  have h := balanced_flux I (G.pos j) (p j) (fun e => G.weight (edge e)) G.outward G.parameter
    (fun e => (G.line (edge e)).width) (fun e he => by simpa [(Finset.mem_filter.mp he).2] using G.coord e)
    (fun e he => by simpa [(Finset.mem_filter.mp he).2] using G.rad e) (balance j)
  convert h using 1
  apply Finset.sum_congr rfl
  intro e he
  rw [(Finset.mem_filter.mp he).2]

/-- On the balanced affine chart the spherical signed energy, with the
Jacobian factor on each line, is its Euclidean weighted Dirichlet energy.
There is no endpoint term, even if the slopes do not vanish on a ray. -/
theorem energy (balance : G.Balanced) (v : Space n) (f : Virtual n)
    (zero : ∀ r : R, homogeneousEval f (G.line (.inr r)).axis = 0) :
    (∑ e : S, let L := G.line (.inl e); G.weight (.inl e) *
      (L.width * L.sphericalEnergy v f (angle L.width (G.lo (.inl e))) (angle L.width (G.hi e)))) +
    (∑ r : R, let L := G.line (.inr r); G.weight (.inr r) *
      (L.width * L.sphericalEnergy v f (angle L.width (G.lo (.inr r))) (Real.pi/2))) =
    (∑ e : S, G.weight (.inl e) * ∫ t in G.lo (.inl e)..G.hi e, deriv ((G.line (.inl e)).profile v f) t ^ 2) +
    (∑ r : R, G.weight (.inr r) * ∫ t in Set.Ioi (G.lo (.inr r)), deriv ((G.line (.inr r)).profile v f) t ^ 2) := by
  classical
  have cancel := G.boundary_sum balance (fun j => homogeneousEval f (v+G.pos j))
  simp only [Fintype.sum_sum_type,edge,vertex,parameter,Sum.elim_inl,Sum.elim_inr,id_eq,neg_sq,neg_mul,neg_div,mul_neg,Finset.sum_neg_distrib] at cancel
  simp only [ChartLine.segment,ChartLine.ray _ v f _ (zero _),mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [flux,ChartLine.profile,G.initial,G.final]
  linarith only [cancel]

end ChartNetwork
end AFStability.Graph
