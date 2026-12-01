import AFStability.GraphArcFaces
import AFStability.GraphArcPlanes
import AFStability.GraphOrientedSubdivision
import AFStability.GraphUnusedEdges
import AFStability.GraphEquatorialPositive

/-! The weights on a simple fan are the actual mixed volumes of the common
reference faces at interior edge normals. They are the endpoint tangent
atoms, persist on every subedge, and vanish on all extra fine edges. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {k n : ℕ}

namespace MinorArc
variable {u v : Dir n} (q : MinorArc u v)

def midpoint := q.point (q.length/2)

theorem midpoint_open : q.midpoint ∈ openTwoCone u v := by
  let m := q.length/2
  have hm : m ∈ Ioo 0 q.length := ⟨half_pos q.positive,half_lt_self q.positive⟩
  have h := (q.point_mem_open_subcone le_rfl le_rfl q.positive (show m∈Icc 0 q.length from ⟨hm.1.le,hm.2.le⟩)).mpr hm
  simpa only [q.point_zero,q.point_last] using h

end MinorArc
namespace EdgeArc
variable {R : Body (k+2)} {e : FanEdge R} (A : EdgeArc R e)

def weight (D : Refs k) : ℝ := projectedEdgeVolume (arcPlane A.src A.arc.tangent) (fun i => exposedBody (D i) A.arc.midpoint)

theorem weight_nonneg (D : Refs k) (i : Fin k) : 0 ≤ A.weight D :=
  projectedEdgeVolume_nonneg _ (arcPlane_rank _ _) _ i

theorem supporting_point {K : Body (k+2)} (ref : refines R K) :
    ∃ y ∈ K.carrier, A.src ∈ normalsAt K y ∧ A.dst ∈ normalsAt K y := by
  obtain ⟨_,x,hx,mu,mv⟩ := A.incident
  obtain ⟨y,hy,h⟩ := ref x hx
  exact ⟨y,hy,h mu.1,h mv.1⟩

theorem weight_at (D : Refs k) (ref : ∀ i, refines R (D i)) {w : Dir (k+2)} (hw : w∈openTwoCone A.src A.dst) :
    A.weight D = projectedEdgeVolume (arcPlane A.src A.arc.tangent) (fun i => exposedBody (D i) w) := by
  unfold weight
  congr 1
  funext i
  obtain ⟨y,hy,hu,hv⟩ := A.supporting_point (ref i)
  apply SetLike.coe_injective
  exact (face_open_twoCone hy hu hv A.arc.midpoint_open).trans (face_open_twoCone hy hu hv hw).symm

theorem source_atom (D : Refs k) (ref : ∀ i, refines R (D i)) : secondFaceVolume D A.src A.arc.tangent = A.weight D := by
  rw [secondFaceVolume_eq_projectedEdgeVolume,weight]
  congr 1
  funext i
  obtain ⟨y,hy,hu,hv⟩ := A.supporting_point (ref i)
  apply SetLike.coe_injective
  exact (A.arc.nested_src hy hu hv).trans (face_open_twoCone hy hu hv A.arc.midpoint_open).symm

theorem target_atom (D : Refs k) (ref : ∀ i, refines R (D i)) : secondFaceVolume D A.dst A.arc.incoming = A.weight D := by
  rw [secondFaceVolume_eq_projectedEdgeVolume,A.arc.plane_back,weight]
  congr 1
  funext i
  obtain ⟨y,hy,hu,hv⟩ := A.supporting_point (ref i)
  apply SetLike.coe_injective
  exact (A.arc.nested_dst hy hu hv).trans (face_open_twoCone hy hu hv A.arc.midpoint_open).symm

end EdgeArc
namespace FanSubdivision
variable {R F : Body (k+2)} {O : FanOrientation R} {hr : simple R} {hf : simple F} (S : FanSubdivision O hr hf)

theorem piece_weight (D : Refs k) (ref : refines F R) (hD : ∀ i, refines R (D i)) (p : S.Parts) :
    (S.pieceArc p).weight D = (O.edgeArc hr p.1).weight D := by
  let q := O.arc hr p.1
  let c := S.cuts p.1
  let l := c.cut p.2.val
  let r := c.cut (p.2.val+1)
  let m := (l+r)/2
  have lr : l < r := c.strict p.2.val p.2.isLt
  have hl := S.node_bounds p.1 p.2.val p.2.isLt.le
  have hr' := S.node_bounds p.1 (p.2.val+1) p.2.isLt
  have lm : l < m := by dsimp [m]; linarith
  have mr : m < r := by dsimp [m]; linarith
  have h₀ : 0 < m := hl.1.trans_lt lm
  have h₁ : m < q.length := mr.trans_le hr'.2
  have hm : m ∈ Icc 0 q.length := ⟨h₀.le,h₁.le⟩
  have coarse : q.point m ∈ openTwoCone (O.src p.1) (O.dst p.1) := by
    simpa only [q.point_zero,q.point_last] using (q.point_mem_open_subcone le_rfl le_rfl q.positive hm).mpr ⟨h₀,h₁⟩
  have fine : q.point m ∈ openTwoCone (S.pieceArc p).src (S.pieceArc p).dst :=
    (q.point_mem_open_subcone hl.1 hr'.2 lr hm).mpr ⟨lm,mr⟩
  rw [(S.pieceArc p).weight_at D (fun i => refines_trans ref (hD i)) fine,
    (O.edgeArc hr p.1).weight_at D hD coarse]
  exact congrArg (fun P => projectedEdgeVolume P (fun i => exposedBody (D i) (q.point m))) (q.plane_at l)

theorem unused_weight (D : Refs k) (ref : refines F R) (hD : ∀ i, refines R (D i)) (e : FanEdge F)
    (miss : e ∉ Set.range S.part) (A : EdgeArc F e) : A.weight D=0 :=
  unused_projectedEdgeVolume_zero S D hD ref miss A.src A.dst A.incident A.endpoints A.arc A.arc.midpoint_open _ (arcPlane_rank _ _)

include S in
/-- Concrete weighted angular subdivision. All input weights are calculated
from the actual exposed faces of the coarsened reference polytopes. -/
theorem weighted_refinement (D : Refs k) (ref : refines F R) (hD : ∀ i, refines R (D i)) :
    ∃ A : ∀ e : FanEdge F, EdgeArc F e, Nonempty
      ((EdgeArc.directions (O.edgeArc hr) (fun e => (O.edgeArc hr e).weight D)).Refines (EdgeArc.directions A (fun e => (A e).weight D))) := by
  obtain ⟨A,hA⟩ := S.orient_fine
  exact ⟨A,⟨S.refines_directions A hA _ _ (fun p => (congrArg (fun z => z.weight D) (hA p)).trans (S.piece_weight D ref hD p))
    (fun e miss => S.unused_weight D ref hD e miss (A e))⟩⟩

end FanSubdivision
end AFStability.Graph
