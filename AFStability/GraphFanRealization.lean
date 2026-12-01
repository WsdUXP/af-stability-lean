import AFStability.GraphFanOrientation
import AFStability.GraphArcSubcone

/-! Assemble a spherical fan from the actual facet rays of a polytope.
The only measure data here are the projected face atoms at the vertices.
Orientation, length, endpoint tangents, and support on every full arc are
deduced from the incident endpoint pair. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k m l : ℕ}

theorem nonempty_tangent (u : Dir (k+2)) : Nonempty (TangentDir u) := by
  have hn : u.val ≠ 0 := by
    intro h
    have hnorm : ‖u.val‖ = 1 := by simp
    rw [h,norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hs := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,finrank_euclideanSpace_fin] at hs
  let H := (ℝ ∙ u.val)ᗮ
  have dim : 0 < Module.finrank ℝ H := by dsimp [H]; omega
  letI : Nontrivial H := Module.finrank_pos_iff.mp dim
  change Nonempty ↥(Metric.sphere (0 : H) 1)
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : H)) (r:=1)).mpr zero_le_one
  exact ⟨⟨x,hx⟩⟩

namespace FanOrientation
variable {R : Body (k+2)} (O : FanOrientation R)
    (V : Fin m ≃ ↥(facetNormals R)) (E : Fin l ≃ FanEdge R)

def indexedNormal (i : Fin m) : Dir (k+2) := (V i).val

def indexedSrc (j : Fin l) : Fin m := V.symm ⟨O.src (E j), O.facet_src _⟩

def indexedDst (j : Fin l) : Fin m := V.symm ⟨O.dst (E j), O.facet_dst _⟩

theorem indexed_src_val (j : Fin l) : indexedNormal V (O.indexedSrc V E j) = O.src (E j) := by
  simp [indexedNormal,indexedSrc]

theorem indexed_dst_val (j : Fin l) : indexedNormal V (O.indexedDst V E j) = O.dst (E j) := by
  simp [indexedNormal,indexedDst]

def indexedArc (A : ∀ j, MinorArc (O.src (E j)) (O.dst (E j))) (j : Fin l) :
    MinorArc (indexedNormal V (O.indexedSrc V E j)) (indexedNormal V (O.indexedDst V E j)) :=
  (O.indexed_src_val V E j).symm ▸ ((O.indexed_dst_val V E j).symm ▸ A j)

def halfTangents (src dst : Fin l → Fin m) (A : ∀ j, MinorArc (indexedNormal V (src j)) (indexedNormal V (dst j)))
    (i : Fin m) : Fin l ⊕ Fin l → TangentDir (indexedNormal V i)
  | .inl j => if h : src j = i then h ▸ (A j).tangent else (nonempty_tangent _).some
  | .inr j => if h : dst j = i then h ▸ (A j).incoming else (nonempty_tangent _).some

theorem supports_on_arc (X : Body (k+2)) (ref : refines R X) (j : Fin l)
    (A : MinorArc (indexedNormal V (O.indexedSrc V E j)) (indexedNormal V (O.indexedDst V E j))) :
    ∃ p : Space (k+2), ∀ s ∈ Icc 0 A.length, homogeneousSupport X
      (circle (indexedNormal V (O.indexedSrc V E j)).val A.tangent.val.val s) =
      inner ℝ p (circle (indexedNormal V (O.indexedSrc V E j)).val A.tangent.val.val s) := by
  obtain ⟨_,x,hx,hs,ht⟩ := O.incident (E j)
  obtain ⟨y,hy,sub⟩ := ref x hx
  refine ⟨y,fun s h => A.common_support X y hy ?_ ?_ s h⟩
  · rw [O.indexed_src_val]
    exact sub hs.1
  · rw [O.indexed_dst_val]
    exact sub ht.1

def realize (D : Refs k) (X : Body (k+2)) (ref : refines R X)
    (A : ∀ j, MinorArc (indexedNormal V (O.indexedSrc V E j)) (indexedNormal V (O.indexedDst V E j)))
    (w : Fin l → ℝ) (hw : ∀ j, 0 ≤ w j)
    (localArea : ∀ i, TangentAreaRep D (indexedNormal V i) (∑ h : Fin l ⊕ Fin l, ENNReal.ofReal
      (if Sum.elim (O.indexedSrc V E) (O.indexedDst V E) h = i then w (Sum.elim id id h) else 0) •
      Measure.dirac (halfTangents V _ _ A i h))) : SphericalFan D X (Fin m) (Fin l) where
  normal := indexedNormal V
  distinct := Subtype.val_injective.comp V.injective
  src := O.indexedSrc V E
  dst := O.indexedDst V E
  tangent := halfTangents V _ _ A
  length := fun j => (A j).length
  posLength := fun j => (A j).positive
  weight := w
  nonneg := hw
  finish := by intro j; simpa [halfTangents] using (A j).endpoint
  backward := by intro j; simpa [halfTangents] using (A j).backward
  supportPoint := by intro j; simpa [halfTangents] using O.supports_on_arc V E X ref j (A j)
  localArea := localArea

end FanOrientation
end AFStability.Graph
