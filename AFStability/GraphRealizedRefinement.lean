import AFStability.GraphIndexedRefinement
import AFStability.GraphHalfEdgeAtoms
import AFStability.GraphPositiveTangents
import AFStability.GraphFanSupport
import AFStability.GraphPairing
import AFStability.RegularRefinement

/-! Every actual simple common refining polytope supplies the classical
finite angular graph, with all further polytopal-test refinements realized
by their actual face measures. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k m l : ℕ} {R F : Body (k+2)} {I : Type*}

theorem realized_indexed (D : Refs k) (hk : 0 < k) (poly : ∀ i, isPoly (D i))
    (hf : simple F) (refD : ∀ i, refines F (D i)) (X : Body (k+2)) (hX : isPoly X) (refX : refines F X)
    (A : ∀ e : FanEdge F, EdgeArc F e) (V : Fin m ≃ ↥(facetNormals F)) (E : Fin l ≃ FanEdge F)
    (coarse : Directions (k+2) I) (H : coarse.Refines (EdgeArc.directions A (fun e => (A e).weight D))) :
    ∃ G : SphericalFan D X (Fin m) (Fin l), supp (PartI.area D X) ⊆ Set.range G.normal ∧ Nonempty (coarse.Refines G.directions) := by
  let O := EdgeArc.orientation A
  let N := FanOrientation.indexedNormal V
  let s := O.indexedSrc V E
  let d := O.indexedDst V E
  let J := EdgeArc.indexed A V E
  let w (j : Fin l) := (A (E j)).weight D
  have hn (j) : 0 ≤ w j := (A (E j)).weight_nonneg D ⟨0,hk⟩
  have local' (i : Fin m) : TangentAreaRep D (N i) (∑ h : Fin l ⊕ Fin l,
      ENNReal.ofReal (if Sum.elim s d h=i then w (Sum.elim id id h) else 0) •
      Measure.dirac (FanOrientation.halfTangents V s d J i h)) :=
    HalfIndex.indexed_localArea V s d J hf D hk poly E (EdgeArc.indexed_incident A V E) (EdgeArc.indexed_endpoints A V E)
      w hn (fun j => (EdgeArc.indexed_atoms A V E D refD j).1) (fun j => (EdgeArc.indexed_atoms A V E D refD j).2)
      (fun z a nz => neighbor_of_nonzero_face hf D poly refD (N z) (V z).property a nz) i
  let G := O.realize V E D X refX J w hn local'
  refine ⟨G,?_,EdgeArc.indexed_refines A V E D X refX hn local' H⟩
  intro u hu
  let z : facetNormals F := ⟨u,support_in_refining_facets D F X hf hX refX refD hu⟩
  exact ⟨V.symm z,congrArg Subtype.val (V.apply_symm_apply z)⟩

/-- The current coarse arcs may come from any finite chart decomposition.
For each genuine polytope X it suffices to realize its weighted angular
subdivision inside an actual simple common refining fan. -/
theorem polyhedral_refinements_of_fans (D : Refs k) (hk : 0 < k) (poly : ∀ i, isPoly (D i))
    (coarse : Directions (k+2) I) (fans : ∀ X : Body (k+2), isPoly X →
      ∃ F : Body (k+2), simple F ∧ (∀ i, refines F (D i)) ∧ refines F X ∧
        ∃ A : ∀ e : FanEdge F, EdgeArc F e, Nonempty (coarse.Refines (EdgeArc.directions A (fun e => (A e).weight D)))) :
    coarse.PolyhedralRefinements D := by
  classical
  intro X hX
  obtain ⟨F,hf,fD,fX,A,⟨hA⟩⟩ := fans X hX
  letI : Fintype (facetNormals F) := (Polar.finite_facetNormals F hf.1 hf.2.1).fintype
  letI : Fintype (FanEdge F) := (edgeSet_finite hf).fintype
  let V := (Fintype.equivFin (facetNormals F)).symm
  let E := (Fintype.equivFin (FanEdge F)).symm
  obtain ⟨G,supp,inc⟩ := realized_indexed D hk poly hf fD X hX fX A V E _ hA
  exact ⟨_,_,G,PartI.area D X,PartI.area_spec D X,(ambient_polytopal_atoms D poly X hX).1,supp,inc⟩

/-- This discharges the graph pairing's geometric hypothesis for every
polytopal test X and every finite tuple refined by the simple R. -/
theorem actual_polyhedral_refinements (D : Refs k) (hk : 0 < k) (poly : ∀ i, isPoly (D i))
    (hr : simple R) (hD : ∀ i, refines R (D i)) (O : FanOrientation R) :
    (EdgeArc.directions (O.edgeArc hr) (fun e => (O.edgeArc hr e).weight D)).PolyhedralRefinements D := by
  apply polyhedral_refinements_of_fans D hk poly
  intro X hX
  obtain ⟨F,hf,_,_,ref⟩ := regular_refinements _ (R+X) (poly_add hr.1 hX)
  have fR := refines_trans ref (sum_refines_left R X)
  have fX := refines_trans ref (sum_refines_right R X)
  let S := subdivideFan O hr hf fR
  obtain ⟨A,⟨hA⟩⟩ := S.weighted_refinement D fR hD
  exact ⟨F,hf,(fun i => refines_trans fR (hD i)),fX,A,⟨hA⟩⟩

end AFStability.Graph
