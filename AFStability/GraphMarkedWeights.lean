import AFStability.GraphMarkedArcs
import AFStability.GraphMarkedParts

/-! Gluing the ordered pieces of independently prescribed spherical arcs to
a single oriented weighted fine fan. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set
variable {k : ℕ} {ι : Type*} {F : Body (k+2)} {hf : simple F}

namespace Directions

/-- True mixed volumes of the exposed faces in the plane of a marked arc. -/
def faceWeight (A : Directions (k+2) ι) (D : Refs k) (i : ι) (s : ℝ) : ℝ :=
  projectedEdgeVolume (arcPlane (A.sourceDir i) (A.sourceTangent i)) (fun j => exposedBody (D j) (A.unitArc i s))

def disjointInteriors (A : Directions (k+2) ι) : Prop :=
  MarkedSubdivision.DistinctArcInteriors A.sourceDir A.targetDir

end Directions
namespace MarkedSubdivision
variable (A : Directions (k+2) ι) (short : ∀ i, A.len i<Real.pi)
  (S : MarkedSubdivision (fun i => A.minor i (short i)) hf)

theorem true_piece_weight (D : Refs k) (ref : ∀ i, refines F (D i))
    (weights : ∀ i t, t ∈ Ioo 0 (A.len i) → A.faceWeight D i t = A.weight i) (p : S.Parts) :
    (S.pieceArc p).weight D = A.weight p.1 := by
  let q := A.minor p.1 (short p.1)
  let c := S.cuts p.1
  let l := c.cut p.2.val
  let r := c.cut (p.2.val+1)
  let m := (l+r)/2
  have lr : l < r := c.strict p.2 p.2.isLt
  have hl := S.node_bounds p.1 p.2.val p.2.isLt.le
  have hr := S.node_bounds p.1 (p.2.val+1) p.2.isLt
  have lm : l < m := by dsimp [m]; linarith
  have mr : m < r := by dsimp [m]; linarith
  have h₀ : 0 < m := hl.1.trans_lt lm
  have h₁ : m < q.length := mr.trans_le hr.2
  have hm : m ∈ Icc 0 q.length := ⟨h₀.le,h₁.le⟩
  have fine : q.point m ∈ openTwoCone (S.pieceArc p).src (S.pieceArc p).dst :=
    (q.point_mem_open_subcone hl.1 hr.2 lr hm).mpr ⟨lm,mr⟩
  rw [(S.pieceArc p).weight_at D ref fine,←weights p.1 m ⟨h₀,h₁⟩]
  exact congrArg (fun P => projectedEdgeVolume P (fun i => exposedBody (D i) (q.point m))) (q.plane_at l)

include S in
theorem weighted_stitch (D : Refs k) (hk : 0<k) (ref : ∀ i, refines F (D i))
    (sep : A.disjointInteriors) (weights : ∀ i t, t ∈ Ioo 0 (A.len i) → A.faceWeight D i t = A.weight i)
    (covered : ∀ (P : ∀ e : FanEdge F, EdgeArc F e) (e : FanEdge F), 0 < (P e).weight D →
      ∃ w ∈ openTwoCone (P e).src (P e).dst, ∃ i, w ∈ twoCone (A.sourceDir i) (A.targetDir i)) :
    ∃ P : ∀ e : FanEdge F, EdgeArc F e, Nonempty (A.Refines (EdgeArc.directions P (fun e => (P e).weight D))) := by
  let emb : S.Parts ↪ FanEdge F := ⟨S.part,S.part_injective sep⟩
  obtain ⟨P,spec⟩ := FanSubdivision.extend_injective emb (EdgeArc F) S.pieceArc ((orientFan F).edgeArc hf)
  refine ⟨P,⟨⟨fun i => (S.cuts i).count,fun i => (S.cuts i).cut,fun i => (S.cuts i).initial,
    fun i => (S.cuts i).last,emb,?_,?_,?_,?_⟩⟩⟩
  · intro e miss
    apply le_antisymm _ ((P e).weight_nonneg D ⟨0,hk⟩)
    by_contra! h
    obtain ⟨w,hw,i,hi⟩ := covered P e h
    exact miss (S.covered_mem_range e (P e) hw hi)
  · intro i j
    exact (congrArg (fun T => T.weight D) (spec ⟨i,j⟩)).trans (S.true_piece_weight A short D ref weights ⟨i,j⟩)
  · intro i j
    change (P (emb ⟨i,j⟩)).arc.length=_
    rw [spec]
    rfl
  · intro i j t
    let p : S.Parts := ⟨i,j⟩
    change circle (P (emb p)).src.val (P (emb p)).arc.tangent.val.val t = _
    rw [spec]
    exact circle_shift _ _ _ _

end MarkedSubdivision
end AFStability.Graph
