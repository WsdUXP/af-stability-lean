import AFStability.GraphFanRealization
import AFStability.GraphWeightedSubdivision
import AFStability.GraphArcUnique

/-! Reindex an actual weighted fan by the finite vertex and edge labels
used in the mixed-volume graph identity. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {n k m l : ℕ}

def Directions.Refines.reindex_fine {I T U : Type*} {A : Directions n I} {B : Directions n T}
    (H : A.Refines B) (e : U ≃ T) (B' : Directions n U)
    (weights : ∀ i, B'.weight i = B.weight (e i))
    (lengths : ∀ i, B'.len i = B.len (e i))
    (arcs : ∀ i t, B'.arc i t=B.arc (e i) t) : A.Refines B' := by
  let j := H.edge.trans e.symm.toEmbedding
  refine ⟨H.count,H.cut,H.initial,H.last,j,?_,?_,?_,?_⟩
  · intro i hm
    rw [weights]
    apply H.newZero
    rintro ⟨p,hp⟩
    exact hm ⟨p,show e.symm (H.edge p)=i by rw [hp,e.symm_apply_apply]⟩
  · intro a i
    rw [weights]
    change B.weight (e (e.symm (H.edge ⟨a,i⟩)))=_
    rw [e.apply_symm_apply,H.weights]
  · intro a i
    rw [lengths]
    change B.len (e (e.symm (H.edge ⟨a,i⟩)))=_
    rw [e.apply_symm_apply,H.lengths]
  · intro a i t
    rw [arcs]
    change B.arc (e (e.symm (H.edge ⟨a,i⟩))) t=_
    rw [e.apply_symm_apply,H.orientedArc]

private theorem tangent_transport {u v u' v' : Dir n} (hu : u=u') (hv : v=v') (A : MinorArc u v) (B : MinorArc u' v') :
    A.tangent.val.val=B.tangent.val.val ∧ A.length=B.length := by
  subst u'; subst v'
  rw [Subsingleton.elim A B]
  exact ⟨rfl,rfl⟩

private theorem src_transport {R : Body (k+2)} {e : FanEdge R} (A : EdgeArc R e) (C : Refs k) (ref : ∀i, refines R (C i))
    {u v : Dir (k+2)} (hu : u=A.src) (hv : v=A.dst) (B : MinorArc u v) :
    secondFaceVolume C u B.tangent = A.weight C ∧ secondFaceVolume C v B.incoming = A.weight C := by
  subst u; subst v
  rw [Subsingleton.elim B A.arc]
  exact ⟨A.source_atom C ref,A.target_atom C ref⟩

namespace EdgeArc
variable {R : Body (k+2)} (A : ∀ e : FanEdge R, EdgeArc R e)
variable (V : Fin m ≃ ↥(facetNormals R)) (E : Fin l ≃ FanEdge R)
local notation "N" => FanOrientation.indexedNormal V
local notation "s" => FanOrientation.indexedSrc (EdgeArc.orientation A) V E
local notation "d" => FanOrientation.indexedDst (EdgeArc.orientation A) V E

def indexed (j : Fin l) : MinorArc (N (s j)) (N (d j)) :=
  (EdgeArc.orientation A).indexedArc V E (fun j => (A (E j)).arc) j

theorem indexed_incident (j : Fin l) : IncidentPair R (N (s j)) (N (d j)) := by
  rw [(EdgeArc.orientation A).indexed_src_val,(EdgeArc.orientation A).indexed_dst_val]
  exact (A (E j)).incident

theorem indexed_endpoints (j : Fin l) : (E j).val = {N (s j),N (d j)} := by
  rw [(EdgeArc.orientation A).indexed_src_val,(EdgeArc.orientation A).indexed_dst_val]
  exact (A (E j)).endpoints

theorem indexed_atoms (C : Refs k) (ref : ∀i, refines R (C i)) (j : Fin l) :
    secondFaceVolume C (N (s j)) (indexed A V E j).tangent = (A (E j)).weight C ∧
    secondFaceVolume C (N (d j)) (indexed A V E j).incoming = (A (E j)).weight C :=
  src_transport _ _ ref ((EdgeArc.orientation A).indexed_src_val V E j) ((EdgeArc.orientation A).indexed_dst_val V E j) _

theorem indexed_refines {I : Type*} {coarse : Directions (k+2) I} (C : Refs k) (X : Body (k+2)) (ref : refines R X)
    (hw : ∀j, 0 ≤ (A (E j)).weight C)
    (localArea : ∀ i, TangentAreaRep C (N i) (∑ h : Fin l ⊕ Fin l,
      ENNReal.ofReal (if Sum.elim s d h=i then (A (E (Sum.elim id id h))).weight C else 0) •
      Measure.dirac (FanOrientation.halfTangents V s d (indexed A V E) i h)))
    (H : coarse.Refines (directions A (fun e => (A e).weight C))) :
    Nonempty (coarse.Refines ((EdgeArc.orientation A).realize V E C X ref (indexed A V E) (fun j => (A (E j)).weight C) hw localArea).directions) := by
  let G := (EdgeArc.orientation A).realize V E C X ref (indexed A V E) (fun j => (A (E j)).weight C) hw localArea
  refine ⟨H.reindex_fine E G.directions (fun _=>rfl) (fun j => ?_) (fun j t => ?_)⟩
  · exact (tangent_transport ((EdgeArc.orientation A).indexed_src_val V E j) ((EdgeArc.orientation A).indexed_dst_val V E j) (indexed A V E j) (A (E j)).arc).2
  · have eq := (tangent_transport ((EdgeArc.orientation A).indexed_src_val V E j) ((EdgeArc.orientation A).indexed_dst_val V E j) (indexed A V E j) (A (E j)).arc).1
    change circle (N (s j)).val (FanOrientation.halfTangents V s d (indexed A V E) (s j) (.inl j)).val.val t =
      circle (A (E j)).src.val (A (E j)).arc.tangent.val.val t
    have tan : FanOrientation.halfTangents V s d (indexed A V E) (s j) (.inl j) = (indexed A V E j).tangent := by
      simp [FanOrientation.halfTangents]
    rw [tan,eq]
    exact congrArg (fun z : Dir (k+2) => circle z.val (A (E j)).arc.tangent.val.val t)
      ((EdgeArc.orientation A).indexed_src_val V E j)

end EdgeArc
end AFStability.Graph
