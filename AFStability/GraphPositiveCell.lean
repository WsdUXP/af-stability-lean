import AFStability.GraphPositiveCellRank
import AFStability.GraphWeightedSubdivision
import AFStability.GraphFiberPartition

/-! A positive transverse spherical edge determines a realized, rank-one
maximum-pattern cell in its affine fiber chart. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
open scoped Pointwise
variable {n k : ℕ} {J : Type*}

namespace PolytopeVertices
variable {B : J → Body n} (P : PolytopeVertices B)

theorem maximumPattern_of_exposed_eq {u w : Dir n}
    (same : ∀ j, exposedBody (B j) u = exposedBody (B j) w) :
    P.maximumPattern u.val = P.maximumPattern w.val := by
  funext j
  ext p
  have act (z : Dir n) : p ∈ P.maximumPattern z.val j ↔ p.val ∈ (exposedBody (B j) z).carrier := by
    change _ ↔ p.val ∈ (B j).carrier ∧ inner ℝ p.val z.val = supportFn (B j) z
    simp [maximumPattern,P.inside j p.val p.property,homogeneousSupport,supportFn]
  rw [act u,act w,same]

theorem coordinate_mem_cell (W : Submodule ℝ (Space n)) (v x : Space n) (hx : x ∈ W) (u : Dir n)
    (c : ℝ) (hc : 0 < c) (coord : c • u.val = v+x) :
    x ∈ P.chartFace W v (P.maximumPattern u.val) := by
  refine ⟨hx,fun j p hp => ?_⟩
  have eq := P.maximumPattern_smul u.val c hc
  rw [coord] at eq
  have hh : p ∈ P.maximumPattern (v+x) j := eq.symm ▸ hp
  simpa [maximumPattern] using hh

end PolytopeVertices

namespace EdgeArc
variable {R : Body (k+2)} {g : FanEdge R} (G : EdgeArc R g)

theorem outside_pattern_constant {B : J → Body (k+2)} (P : PolytopeVertices B)
    (ref : ∀ j, refines R (B j)) {w : Dir (k+2)} (hw : w ∈ openTwoCone G.src G.dst) :
    P.maximumPattern w.val = P.maximumPattern G.arc.midpoint.val := by
  apply P.maximumPattern_of_exposed_eq
  intro j
  obtain ⟨p,hp,hs,hd⟩ := G.supporting_point (ref j)
  exact SetLike.coe_injective ((face_open_twoCone hp hs hd hw).trans (face_open_twoCone hp hs hd G.arc.midpoint_open).symm)

theorem open_chart_coordinate {B : J → Body (k+2)} (P : PolytopeVertices B)
    (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (hv : v.val ∈ E)
    (ref : ∀ j, refines R (B j)) {w : Dir (k+2)} (hw : w ∈ openTwoCone G.src G.dst)
    (fiber : w ∈ sphericalFiber E v) :
    ∃ x ∈ P.chartFace Eᗮ v.val (P.maximumPattern G.arc.midpoint.val),
      Real.sqrt (1+‖x‖^2) • w.val = v.val+x ∧ P.maximumPattern (v.val+x) = P.maximumPattern G.arc.midpoint.val := by
  obtain ⟨x,hx,coord⟩ := sphericalFiber_coordinates E hv fiber
  have pos : 0 < Real.sqrt (1+‖x‖^2) := Real.sqrt_pos.mpr (by positivity)
  have he := G.outside_pattern_constant P ref hw
  refine ⟨x,he ▸ P.coordinate_mem_cell Eᗮ v.val x hx w _ pos coord,coord,?_⟩
  rw [← coord,P.maximumPattern_smul w.val _ pos,he]

/-- Every open point is in this same closed affine cell. The distinct
coordinates supplied below lie in the actual spherical edge plane and
give an explicit nonzero direction in the affine chart cell. -/
theorem transverse_cell_chord {B : J → Body (k+2)} (P : PolytopeVertices B)
    (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (hv : v.val ∈ E)
    (ref : ∀ j, refines R (B j)) (fiber : ∀ w ∈ openTwoCone G.src G.dst, w ∈ sphericalFiber E v) :
    let F := P.chartFace Eᗮ v.val (P.maximumPattern G.arc.midpoint.val)
    ∃ x ∈ F, ∃ y ∈ F, y ≠ x ∧ Real.sqrt (1+‖x‖^2) • G.arc.midpoint.val = v.val+x ∧
      v.val+y ∈ arcPlane G.src G.arc.tangent := by
  let q := G.arc
  let s := q.length/3
  let m := q.length/2
  have sh : s ∈ Ioo 0 q.length := by dsimp [s]; constructor <;> linarith [q.positive]
  have mh : m ∈ Ioo 0 q.length := by dsimp [m]; constructor <;> linarith [q.positive]
  have op : q.point s ∈ openTwoCone G.src G.dst := by
    have H := q.point_mem_open_subcone (l := 0) (r := q.length) le_rfl le_rfl q.positive (Ioo_subset_Icc_self sh)
    simpa [q.point_zero,q.point_last] using H.mpr sh
  obtain ⟨x,hx,ex,_⟩ := G.open_chart_coordinate P E v hv ref G.arc.midpoint_open (fiber _ G.arc.midpoint_open)
  obtain ⟨y,hy,ey,_⟩ := G.open_chart_coordinate P E v hv ref op (fiber _ op)
  refine ⟨x,hx,y,hy,?_,ex,?_⟩
  · intro neq
    subst y
    have nonzero : Real.sqrt (1+‖x‖^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h := (smul_right_injective (Space (k+2)) nonzero) (ey.trans ex.symm)
    have msg := q.point_injective (Ioo_subset_Icc_self sh) (Ioo_subset_Icc_self mh) (Subtype.ext h)
    dsimp [m,s] at msg
    linarith [q.positive]
  · rw [← ey]
    exact (arcPlane G.src q.tangent).smul_mem _ (q.point_in_plane s)

/-- Exact dimension of the outside pattern associated to a positive
off-equator edge. The slots lying in the intrinsic subspace need not
appear in the transverse cell definition. -/
theorem positive_cell_rank (C : Refs k) {B : J → Body (k+2)} (P : PolytopeVertices B)
    (E : Submodule ℝ (Space (k+2))) (v : Dir (k+2)) (hv : v.val ∈ E)
    (ref : ∀ j, refines R (B j)) (fiber : ∀ w ∈ openTwoCone G.src G.dst, w ∈ sphericalFiber E v)
    (slots : ∀ i, direction (exposedBody (C i) G.arc.midpoint) ≤ E ∨ ∃ j, C i = B j)
    (positive : 0 < G.weight C) :
    let F := P.chartFace Eᗮ v.val (P.maximumPattern G.arc.midpoint.val)
    Module.finrank ℝ (Submodule.span ℝ (F-F)) = 1 := by
  let F := P.chartFace Eᗮ v.val (P.maximumPattern G.arc.midpoint.val)
  let D := Submodule.span ℝ (F-F)
  obtain ⟨x,hx,y,hy,ne,_,_⟩ := G.transverse_cell_chord P E v hv ref fiber
  have hxy : y-x ∈ D := Submodule.subset_span ⟨y,hy,x,hx,rfl⟩
  haveI : Nontrivial D := ⟨⟨⟨y-x,hxy⟩,0,fun h => sub_ne_zero.mpr ne (congrArg Subtype.val h)⟩⟩
  have aw : G.arc.midpoint.val ∉ Eᗮ := fun h =>
    (fiber _ G.arc.midpoint_open).1 (E.starProjection_apply_eq_zero_iff.mpr h)
  exact le_antisymm (finite_chart_rank_le_one E v.val C B P G.arc.midpoint aw slots _ (arcPlane_rank _ _) positive.ne') (Module.finrank_pos (R := ℝ) (M := D))

end EdgeArc
end AFStability.Graph
