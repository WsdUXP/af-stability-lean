import AFStability.GraphMarkedWeights
import AFStability.GraphMarkedSupport

/-! Sufficient geometric criteria for polytopal refinement of an arbitrary
finite family of marked arcs. Only the ordinary mixed area support and
the true mixed volumes of its exposed faces occur in the criteria. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2 AFPart2.Geometry Set
variable {k : ℕ} {ι : Type*} [Fintype ι]

theorem polyhedral_of_marked_arcs (A : Directions (k+2) ι) (D : Refs k) (hk : 0<k)
    (poly : ∀ i, isPoly (D i)) (short : ∀ i, A.len i<Real.pi) (sep : A.disjointInteriors)
    (weights : ∀ i t, t ∈ Ioo 0 (A.len i) → A.faceWeight D i t = A.weight i)
    (cover : ∀ w ∈ supp (PartI.area D (ball _)), ∃ i, w ∈ twoCone (A.sourceDir i) (A.targetDir i)) :
    A.PolyhedralRefinements D := by
  classical
  apply polyhedral_refinements_of_fans D hk poly
  intro X hX
  let C : Option (Fin k) → Body (k+2) := fun j => j.elim X D
  let q := fun i => A.minor i (short i)
  obtain ⟨F,hf,_,_,ref,_,sorted⟩ := marked_arc_refinement C
    (fun j => by cases j with | none => exact hX | some i => exact poly i) ∅ A.sourceDir A.targetDir q
  choose c adj using sorted
  let S : MarkedSubdivision q hf := ⟨c,adj⟩
  have refs (i) : refines F (D i) := ref (some i)
  refine ⟨F,hf,refs,ref none,S.weighted_stitch A short D hk refs sep weights ?_⟩
  intro P e pos
  exact ⟨(P e).arc.midpoint,(P e).arc.midpoint_open,cover _ (positive_fine_midpoint_in_support D hk poly hf refs P e pos)⟩

end AFStability.Graph.Directions
