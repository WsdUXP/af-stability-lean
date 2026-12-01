import AFStability.GraphCoarseBalance
import AFStability.GraphAffineBalance

/-! The finite endpoints of the transverse spherical arcs recover their
affine vertices. An unbounded ray ends on the equator. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {n : ℕ}

namespace AffineFiberNetworks
variable {E : Submodule ℝ (Space n)} {atoms : Finset (Dir n)} (N : AffineFiberNetworks E atoms)
variable (inW : ∀ i j, (N.net i).pos j ∈ Eᗮ)

include N in
private theorem chart_nonzero (i : atoms) (x : Space n) (hx : x∈Eᗮ) : i.val.val+x ≠ 0 := by
  intro h
  have he := congrArg (fun w : Space n => inner ℝ i.val.val w) h
  simp [inner_add_right,(E.mem_orthogonal _).mp hx _ (N.inside _ i.property)] at he

def vertexDir (inW : ∀ i j, (N.net i).pos j ∈ Eᗮ) (i : atoms) (j : N.V i) : Dir n :=
  let v := i.val.val + (N.net i).pos j
  ⟨‖v‖⁻¹ • v,by
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (N.chart_nonzero i _ (inW i j))
    simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),hn]⟩

theorem vertex_fiber (i : atoms) (j : N.V i) : N.vertexDir inW i j ∈ sphericalFiber E i.val :=
  (project_chart_ray E (N.inside _ i.property)
    (inv_pos.mpr (norm_pos_iff.mpr (N.chart_nonzero i _ (inW i j)))) (inW i j) rfl).1

theorem vertex_eq (inject : ∀ i, Function.Injective (N.net i).pos)
    (i : atoms) (x y : N.V i) : N.vertexDir inW i x = N.vertexDir inW i y ↔ x=y := by
  constructor
  · intro h
    let r (j : N.V i) := ‖i.val.val + (N.net i).pos j‖⁻¹
    have pos (j : N.V i) : 0 < r j := inv_pos.mpr (norm_pos_iff.mpr (N.chart_nonzero i _ (inW i j)))
    have eq (j : N.V i) := (project_chart_ray E (u:=N.vertexDir inW i j) (N.inside _ i.property) (pos j) (inW i j) rfl).2
    have den : r x=r y := (eq x).symm.trans (h ▸ eq y)
    have h' := congrArg Subtype.val h
    change r x • (i.val.val+(N.net i).pos x) = r y • (i.val.val+(N.net i).pos y) at h'
    rw [←den] at h'
    exact inject i (add_left_cancel ((smul_right_injective _ (pos x).ne') h'))
  · rintro rfl; rfl

theorem vertex_ne {i j : atoms} (h : i ≠ j) (x : N.V i) (y : N.V j) :
    N.vertexDir inW i x ≠ N.vertexDir inW j y := by
  intro eq
  exact Set.disjoint_left.mp (sphericalFiber_disjoint E (fun e => h (Subtype.ext e))) (N.vertex_fiber inW i x)
    (eq ▸ N.vertex_fiber inW j y)

private theorem circle_vertex (i : atoms) (e : N.S i ⊕ N.R i) (t : ℝ) (j : N.V i)
    (hp : ((N.net i).line e).point t = (N.net i).pos j) :
    let L := (N.net i).line e
    circle (L.base i.val.val) L.axis (angle L.width t) = (N.vertexDir inW i j).val := by
  let L := (N.net i).line e
  have hr : radius L.width t = ‖i.val.val+(N.net i).pos j‖ := by
    rw [radius,L.point_radius,hp,←Real.sqrt_sq (norm_nonneg (i.val.val+(N.net i).pos j)),norm_add_sq_real,
      (E.mem_orthogonal _).mp (inW i j) _ (N.inside _ i.property)];simp
  dsimp only
  change circle (L.width⁻¹ • (i.val.val+L.origin)) L.axis _ = _
  rw [circle_angle L.width_pos,hr]
  change _ = _ • (i.val.val+(N.net i).pos j)
  rw [←hp];simp only [L,ChartLine.point,add_assoc]

theorem start_vertex (ξ : Area n) (i : atoms) (j : N.S i ⊕ N.R i) :
    (N.directions ξ).unitArc ⟨i,j⟩ 0 = N.vertexDir inW i ((N.net i).start j) := by
  apply Subtype.ext
  change circle _ _ 0 = _
  simp only [circle,Real.cos_zero,one_smul,Real.sin_zero,zero_smul,add_zero]
  exact N.circle_vertex inW i j _ _ ((N.net i).initial j)

private theorem final_value (ξ : Area n) (i : atoms) (j : N.S i ⊕ N.R i) :
    let B := N.directions ξ
    (B.unitArc ⟨i,j⟩ (B.len ⟨i,j⟩)).val =
      circle (((N.net i).line j).base i.val.val) ((N.net i).line j).axis ((N.net i).finalAngle j) := by
  dsimp only
  change (networkDirections ..).arc _ _ = _
  rw [networkDirections_arc]
  change circle _ _ (_-_+_) = _
  rw [sub_add_cancel]

theorem finish_vertex (ξ : Area n) (i : atoms) (s : N.S i) :
    let B := N.directions ξ
    B.unitArc ⟨i,.inl s⟩ (B.len ⟨i,.inl s⟩) = N.vertexDir inW i ((N.net i).finish s) := by
  apply Subtype.ext
  rw [N.final_value ξ i (.inl s)]
  exact N.circle_vertex inW i (.inl s) _ _ ((N.net i).final s)

theorem ray_equator (ξ : Area n) (i : atoms) (r : N.R i) :
    let B := N.directions ξ
    B.unitArc ⟨i,.inr r⟩ (B.len ⟨i,.inr r⟩) ∈ sphericalEquator E := by
  change ((N.directions ξ).unitArc _ _).val ∈ Eᗮ
  rw [N.final_value]
  simpa only [ChartNetwork.finalAngle,circle,Real.cos_pi_div_two,zero_smul,Real.sin_pi_div_two,one_smul,zero_add]
    using N.axis i (.inr r)

theorem finish_velocity (ξ : Area n) (i : atoms) (e : N.S i ⊕ N.R i) :
    let B := N.directions ξ
    B.velocity ⟨i,e⟩ (B.len ⟨i,e⟩) = ((N.net i).line e).tangent i.val.val ((N.net i).finalAngle e) := by
  let L := (N.net i).line e
  let a := (N.net i).initialAngle e
  let b := (N.net i).finalAngle e
  change -Real.sin (b-a) • circle (L.base i.val.val) L.axis a +
    Real.cos (b-a) • L.tangent i.val.val a = L.tangent i.val.val b
  have shift (t : ℝ) : -Real.sin t • circle (L.base i.val.val) L.axis a +
      Real.cos t • L.tangent i.val.val a = L.tangent i.val.val (t+a) := by
    simp only [Real.sin_add,Real.cos_add,ChartLine.tangent,circle]
    module
  rw [shift,sub_add_cancel]

end AffineFiberNetworks
end AFStability.Graph
