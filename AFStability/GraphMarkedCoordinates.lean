import AFStability.GraphMarkedArcs

/-! The relative interiors and closed cones of marked arcs, in their
original spherical arclength coordinates. -/
noncomputable section
namespace AFStability.Graph.Directions
open AFPart2 AFPart2.Geometry Set
variable {n : ℕ} {ι : Type*} (A : Directions n ι) (i : ι) (short : A.len i<Real.pi) (w : Dir n)

include short in
theorem mem_cone_iff_parameter :
    w ∈ twoCone (A.sourceDir i) (A.targetDir i) ↔ ∃ t ∈ Icc 0 (A.len i), A.unitArc i t=w := by
  let q := A.minor i short
  exact ⟨q.point_of_cone,fun ⟨t,ht,eq⟩ => eq ▸ q.positive_combination t ht⟩

include short in
theorem mem_openCone_iff_parameter :
    w ∈ openTwoCone (A.sourceDir i) (A.targetDir i) ↔ ∃ t ∈ Ioo 0 (A.len i), A.unitArc i t=w := by
  let q := A.minor i short
  have inside {t : ℝ} (ht : t ∈ Icc 0 (A.len i)) :
      q.point t ∈ openTwoCone (A.sourceDir i) (A.targetDir i) ↔ t ∈ Ioo 0 (A.len i) := by
    simpa only [q.point_zero,q.point_last] using q.point_mem_open_subcone le_rfl le_rfl q.positive ht
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := q.point_of_cone (q.openCone_iff.mp h).1
    exact ⟨t,(inside ht).mp (e.symm ▸ h),e⟩
  · rintro ⟨t,ht,e⟩
    exact e ▸ (inside ⟨ht.1.le,ht.2.le⟩).mpr ht

end AFStability.Graph.Directions
