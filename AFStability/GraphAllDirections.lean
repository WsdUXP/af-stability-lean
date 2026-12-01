import AFStability.GraphDirectionSample
import AFStability.GraphDirectionNetwork
import AFStability.GraphCanonicalComparison

/-! The first assertion of Lemma 1.7 for every unit vector in the critical
subspace. A prescribed normal may be absent from the source area measure.
Adding its two antipodes to a finite spanning centered rule realizes it as
a facet normal of a full-dimensional intrinsic polytope. -/
noncomputable section
namespace AFStability.Graph.PolytopeVertices
open AFPart2 AFPart2.Geometry Gluing OneBlock Set MeasureTheory
open scoped Classical
variable {k : ℕ}

variable {C : Refs k} (hc : Critical C) (a : MaxBlock C) (poly : ∀ i ∉ a.val, isPoly (C i))
variable (F : PolytopeVertices (outerSlots C a.val).get)
include hc poly

/-- The graph is connected for every direction in the subspace,
independently of the intrinsic atoms of the original tuple. -/
theorem directionGraph_connected (v : Dir (k+2)) (hv : v.val ∈ blockSpace C a.val) :
    (F.directionGraph (blockSpace C a.val) v).vertices.Connected := by
  let E := blockSpace C a.val
  let e := intrinsicCoordinates C a
  let w : Dir (blockDim C a) := ⟨e.symm ⟨v.val,hv⟩,by simp⟩
  have mapped : embeddedDirection e w = v := by
    apply Subtype.ext
    exact congrArg (fun z : E => (z : Space (k+2))) (e.apply_symm_apply ⟨v.val,hv⟩)
  obtain ⟨A,ν,full,surf,hpoly,ctr,finite,hw⟩ := polytope_with_prescribed_normal hc a e w
  let I := intrinsicAtoms e ν finite
  have vI : v ∈ I := (mem_intrinsicAtoms e finite v).mpr ⟨w,hw,mapped⟩
  let i : I := ⟨v,vI⟩
  let T := intrinsicReplacement C a e A
  let J : LocalBody C a := ⟨embeddedBody e A,embeddedBody_inside e _,embeddedBody_full e A full⟩
  let b := replaceLabel hc a J a
  let η := ambientMeasure e ν
  let U := (finite_transverse_support hc a poly).toFinset
  let H := equatorialSubdivision a e poly U
  let Q := H.directions A
  have raw := canonicalFanComparison hc a poly e ν F A ν full surf hpoly ctr ⟨finite,rfl,rfl⟩
  have ht : Critical T := label_critical hc a J
  have hT (j : Fin k) : isPoly (T j) := by
    by_cases h : j ∈ a.val
    · simpa [T,intrinsicReplacement,h] using embeddedBody_poly e A hpoly
    · simpa [T,intrinsicReplacement,h] using poly j h
  have he : blockSpace T b.val = E := label_space hc a J a
  have intrinsic : IsIntrinsicArea T b.val E η := by
    rw [show b.val = a.val from label_val _ _ _ _]
    exact ambient_repeated a A surf (fun j hj => by simp [T,intrinsicReplacement,hj])
  have qpos (j) : 0 ≤ Q.weight j := mul_nonneg (by positivity) (H.coefficient_nonneg A j)
  have qe (j t) : (Q.unitArc j t).val ∈ Eᗮ := by
    rw [show Q.unitArc j t = _ from H.directions_arc A j t];exact H.arc_mem_equator _ _
  have g := F.positiveNetworks_connected (intrinsicAtoms_inside e finite) a.val b ht hT he Q qpos qe η intrinsic
    (fun _ h => intrinsicAtoms_covers e finite h) raw.1 raw.2 i (intrinsicAtoms_positive e finite v vI)
  exact g

/-- Uniformly finite edge and vertex counts, uniformly bounded endpoint
positions, a fixed finite set of strictly positive weights, all ray
directions in the actual trace support, and connectedness. -/
theorem all_direction_graphs :
    let E := blockSpace C a.val
    ∃ (count : ℕ) (radius : ℝ) (spectrum : Finset ℝ), 0 ≤ radius ∧ (∀ t ∈ spectrum, 0 < t) ∧
      ∀ v : Dir (k+2), v.val ∈ E →
        let G := F.directionGraph E v
        (F.weightedPieces E v).Nonempty ∧ G.vertices.Connected ∧
        (F.weightedPieces E v).card ≤ count ∧ (ChartNetwork.endpoints (F.weightedPieces E v)).card ≤ count ∧
        (∀ j, ‖G.pos j‖ ≤ radius) ∧ (∀ j, G.weight j ∈ spectrum) ∧
        ∀ r, ∃ u ∈ supp (PartI.area C (subspaceBall E)), u.val = (G.line (.inr r)).axis := by
  let E := blockSpace C a.val
  obtain ⟨R,hR,bnd⟩ := F.labelled_vertex_radius Eᗮ
  obtain ⟨weights,_,_,allweights⟩ := finite_fiber_weights F Eᗮ
  refine ⟨4*Nat.card F.FaceLabel,R,weights.filter (fun t => 0<t),hR,fun t h => (Finset.mem_filter.mp h).2,?_⟩
  intro v hv
  let L := F.allOneFaces Eᗮ v
  let A := F.weightedPieces E v
  have conn := F.directionGraph_connected hc a poly v hv
  have vertices : A.Nonempty := by
    let j := conn.nonempty.some
    obtain ⟨p,hp,_⟩ := Finset.mem_biUnion.mp j.property
    exact ⟨p,hp⟩
  have incl (p) (hp : p ∈ A) : p ∈ L.pieces := ((F.weighted_mem E v p).mp hp).1
  have ends : ChartNetwork.endpoints A ⊆ ChartNetwork.endpoints L.pieces := by
    intro x h
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨p,incl p hp,hx⟩
  have canon (f : Fintype F.FaceLabel) : @Fintype.card F.FaceLabel f = Nat.card F.FaceLabel :=
    (@Nat.card_eq_fintype_card F.FaceLabel f).symm
  have hn := L.card_le
  have vn := L.vertex_count
  simp only [canon] at hn vn
  refine ⟨vertices,conn,(Finset.card_le_card (fun p h => incl p h)).trans (hn.trans (by omega)),
    (Finset.card_le_card ends).trans vn,?_,?_,?_⟩
  · intro j
    exact bnd v _ L j.val (ends j.property)
  · intro j
    let p := ChartNetwork.piece A j
    have pos := (F.weighted_mem E v p).mp (ChartNetwork.piece_mem A j)
    exact Finset.mem_filter.mpr ⟨(allweights _ (L.axis_mem_lineAxes pos.1) _).1,pos.2⟩
  · intro r
    obtain ⟨p,hp⟩ := r
    have h := Finset.mem_filter.mp (show p ∈ ChartNetwork.rayPieces A from hp)
    cases p with
    | segment x d l hl => simp [StraightPiece.bounded] at h
    | ray x d => exact F.weighted_ray_marked hc a poly v hv x d h.1

end AFStability.Graph.PolytopeVertices
