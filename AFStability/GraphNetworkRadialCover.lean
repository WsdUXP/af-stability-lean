import AFStability.GraphActualNetworks
import AFStability.GraphVertexConnectivity
import AFStability.GraphMarkedArcs

/-! Projectivizing a closed straight chart piece lands on its spherical arc,
including the endpoints of bounded segments and the base of each ray. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ}

namespace ChartNetwork
variable {V S R : Type*} (G : ChartNetwork n V S R)

theorem parameter_of_straight {j : S ⊕ R} {x : Space n} (hx : x ∈ (G.straight j).carrier) :
    ∃ t, (G.line j).point t = x ∧ G.lo j ≤ t ∧ (∀ b, j = .inl b → t ≤ G.hi b) := by
  cases j with
  | inl b =>
    obtain ⟨r,hr,rfl⟩ := hx
    refine ⟨G.lo (.inl b)+r,?_,le_add_of_nonneg_right hr.1,?_⟩
    · change _ = G.pos (G.start (.inl b))+r•(G.line (.inl b)).axis
      rw [←G.initial]; unfold ChartLine.point; module
    · rintro b' he
      cases he
      linarith [hr.2]
  | inr b =>
    obtain ⟨r,hr,rfl⟩ := hx
    refine ⟨G.lo (.inr b)+r,?_,le_add_of_nonneg_right hr,fun _ h => by cases h⟩
    change _ = G.pos (G.start (.inr b))+r•(G.line (.inr b)).axis
    rw [←G.initial]; unfold ChartLine.point; module
end ChartNetwork

namespace AffineFiberNetworks
variable {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (N : AffineFiberNetworks E atoms)

theorem mem_twoCone_of_straight (ξ : Area n) (i : atoms) (j : N.S i ⊕ N.R i)
    {x : Space n} {s : ℝ} {w : Dir n} (hx : x ∈ ((N.net i).straight j).carrier) (hs : 0 < s)
    (eq : s • w.val = i.val.val+x) : w ∈ twoCone ((N.directions ξ).sourceDir ⟨i,j⟩) ((N.directions ξ).targetDir ⟨i,j⟩) := by
  let G := N.net i
  let L := G.line j
  let B := N.directions ξ
  obtain ⟨t,xt,lo,hi⟩ := G.parameter_of_straight hx
  let θ := angle L.width t - G.initialAngle j
  have ang : θ + G.initialAngle j = angle L.width t := sub_add_cancel _ _
  have low : 0 ≤ θ := sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right lo L.width_pos.le))
  have high : angle L.width t ≤ G.finalAngle j := by
    cases j with
    | inl b => exact Real.arctan_mono (div_le_div_of_nonneg_right (hi b rfl) (G.line (.inl b)).width_pos.le)
    | inr b => exact (Real.arctan_lt_pi_div_two _).le
  have ht : θ ∈ Icc 0 (B.len ⟨i,j⟩) := ⟨low,sub_le_sub_right high _⟩
  let u := B.unitArc ⟨i,j⟩ θ
  have coord : u.val = (radius L.width t)⁻¹ • (i.val.val+x) := by
    change (networkDirections N.net (fun i => i.val) _ N.perp N.strict).arc ⟨i,j⟩ θ = _
    rw [networkDirections_arc]
    change circle (L.base i.val.val) L.axis (θ+G.initialAngle j) = _
    rw [ang,←xt]
    simpa only [ChartLine.base,ChartLine.point,add_assoc] using circle_angle L.width_pos (i.val.val+L.origin) L.axis t
  rw [←eq,smul_smul] at coord
  have rat : (radius L.width t)⁻¹ * s = 1 := by
    have nn := congrArg norm coord
    have pos : 0 ≤ (radius L.width t)⁻¹ * s := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hs.le
    simpa [norm_smul,Real.norm_of_nonneg pos,eq_comm] using nn
  have uw : u=w := Subtype.ext (by simpa only [rat,one_smul] using coord)
  exact uw ▸ (B.minor ⟨i,j⟩ (N.short ξ _)).positive_combination θ ht

end AffineFiberNetworks
end AFStability.Graph
