import AFStability.GraphFanRealization
import AFStability.PatchSimplicity
import AFStability.GluingGeometry
import AFPart2.CommonFan

/-! Any actual polytopal slot, including an uncentered one, has its area
supported on the facet normals of a simple common refinement. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory
variable {k n : ℕ}

theorem direction_le_add_left (X R : Body n) : direction R ≤ direction (X+R) := by
  obtain ⟨p,hp⟩ := X.nonempty
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply Submodule.subset_span
  exact ⟨p+x,⟨p,hp,x,hx,rfl⟩,p+y,⟨p,hp,y,hy,rfl⟩,by abel⟩

theorem support_in_refining_facets (D : Refs k) (R X : Body (k+2))
    (hr : simple R) (poly : isPoly X) (ref : refines R X) (all : ∀ i, refines R (D i)) :
    supp (PartI.area D X) ⊆ facetNormals R := by
  let Q := X+R
  have full : direction Q = ⊤ := by
    apply top_unique
    rw [←hr.2.1]
    exact direction_le_add_left X R
  have sq := PartI.support_of_compatible D Q (poly_add poly hr.1) full
    (fun i => refines_trans (sum_refines_right X R) (all i))
  have sub : supp (PartI.area D X) ⊆ supp (PartI.area D Q) := by
    rw [show Q = X+R from rfl,Gluing.area_add]
    change _ ⊆ ((PartI.area D X+PartI.area D R : Area (k+2)) : Measure (Dir (k+2))).support
    rw [FiniteMeasure.toMeasure_add,Measure.support_add]
    exact subset_union_left
  exact sub.trans (sq.trans (Quantitative.facet_subset_of_refining_simple hr (refines_sum_self ref)))

end AFStability.Graph
