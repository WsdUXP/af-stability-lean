import AFStability.GraphLabelledPieces
import AFStability.GraphPositivePieces
import AFStability.GraphPositiveCell

/-! On every oriented piece of a rank-one face the relative-interior
sample exposes exactly the faces which define the realized label.
Splitting a whole line at its perpendicular foot preserves this property. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
open scoped Pointwise
variable {n m : ℕ}

theorem LineDecomposition.point_on_line {F : Set (Space n)} (D : LineDecomposition F)
    (rank : Module.finrank ℝ (Submodule.span ℝ (F-F)) = 1) {p : StraightPiece n} (hp : p ∈ D.pieces)
    {z : Space n} (hz : z ∈ F) : ∃ t : ℝ, p.point t = z := by
  let L := Submodule.span ℝ (F-F)
  have ah : p.axis ∈ L := D.axis_mem_span hp
  have a0 : (⟨p.axis,ah⟩ : L) ≠ 0 := by
    intro h
    have := D.unit p hp
    rw [show p.axis = 0 from congrArg Subtype.val h,norm_zero] at this
    norm_num at this
  have mem : p.start ∈ F := D.subface hp (by
    rw [p.carrier_as_image]
    refine ⟨0,?_,by simp [StraightPiece.point]⟩
    cases p with
    | segment _ _ _ l => exact ⟨le_rfl,l⟩
    | ray _ _ => exact (le_refl (0:ℝ)))
  have diff : z-p.start ∈ L := Submodule.subset_span ⟨z,hz,_,mem,rfl⟩
  obtain ⟨t,eq⟩ := exists_smul_eq_of_finrank_eq_one rank a0 (⟨_,diff⟩ : L)
  have eq' : t • p.axis = z-p.start := congrArg Subtype.val eq
  exact ⟨t,by rw [StraightPiece.point,eq'];abel⟩

namespace PolytopeVertices
variable {B : Fin m → Body n} (P : PolytopeVertices B)

theorem sample_exposes_cell {E : Submodule ℝ (Space n)} (v : Dir n) (hv : v.val ∈ E)
    (u : Dir n) {z : Space n} {c : ℝ} (hc : 0<c) (hc' : c • u.val = v.val+z)
    (hz : z ∈ P.chartFace Eᗮ v.val (P.maximumPattern u.val))
    (D : LineDecomposition (P.chartFace Eᗮ v.val (P.maximumPattern u.val)))
    (rank : Module.finrank ℝ (Submodule.span ℝ (P.chartFace Eᗮ v.val (P.maximumPattern u.val)-
      P.chartFace Eᗮ v.val (P.maximumPattern u.val))) = 1)
    {p : StraightPiece n} (hp : p ∈ D.pieces) (j : Fin m) :
    exposedBody (B j) (chartDirection v (p.point p.sampleTime)) = exposedBody (B j) u := by
  classical
  let F := P.chartFace Eᗮ v.val (P.maximumPattern u.val)
  have all (r : ℝ) (hr : r ∈ p.domain) : p.point r ∈ F :=
    D.subface hp (p.carrier_as_image ▸ mem_image_of_mem _ hr)
  let s := p.sampleTime
  have hs : s ∈ interior p.domain := p.sample_interior (D.strict _ hp)
  have hsz := all s (interior_subset hs)
  obtain ⟨r,er⟩ := D.point_on_line rank hp hz
  obtain ⟨x,hx,maxx,_⟩ := P.maxEq j u.val
  have active : x ∈ (exposedBody (B j) u).carrier := ⟨P.inside j x hx,maxx⟩
  have max_at (t : ℝ) (ht : t∈p.domain) :=
    P.contact_on_cell Eᗮ v.val u j active (all t ht)
  apply P.exposed_eq_of_same_pattern
  ext y
  simp only [activeNodes,Finset.mem_filter]
  apply and_congr_right
  intro node
  rw [chartDirection_maximizes (B j) v _ _ (chartDirection_ne hv hsz.1)]
  constructor
  · intro hm
    let a := inner ℝ (x-y) (v.val+p.start)
    let b := inner ℝ (x-y) p.axis
    have row (t : ℝ) : a+t*b = inner ℝ x (v.val+p.point t)-inner ℝ y (v.val+p.point t) := by
      simp only [a,b,StraightPiece.point,inner_add_right,real_inner_smul_right,inner_sub_left];ring
    have nn (t : ℝ) (ht : t∈p.domain) : 0≤a+t*b := by
      rw [row,max_at t ht]
      obtain ⟨_,_,val,top⟩ := P.maxEq j (v.val+p.point t)
      exact sub_nonneg.mpr ((top y node).trans_eq val)
    have h := affine_zero_extend hs nn (by rw [row,max_at _ (interior_subset hs),hm,sub_self]) r
    rw [row,er,←hc',real_inner_smul_right,real_inner_smul_right,←mul_sub,
      mul_eq_zero] at h
    exact (sub_eq_zero.mp (h.resolve_left hc.ne')).symm.trans maxx
  · intro hu
    exact P.contact_on_cell Eᗮ v.val u j ⟨P.inside j y node,hu⟩ hsz

end PolytopeVertices
end AFStability.Graph
