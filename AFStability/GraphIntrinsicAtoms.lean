import AFStability.OneBlockVariation
import AFStability.GraphFiberPartition

/-! Intrinsic chart labels for an actual finite surface area measure.
Each ambient atom is the image of its intrinsic normal with the same
positive mass. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Gluing Set MeasureTheory
variable {n d : ℕ} {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)

theorem embeddedDirection_injective : Function.Injective (embeddedDirection e) := by
  intro x y he
  apply Subtype.ext
  exact e.injective (Subtype.ext (congrArg (fun z : Dir n => z.val) he))

def intrinsicAtoms (ν : Area d) (finite : (supp ν).Finite) : Finset (Dir n) := by
  classical
  exact finite.toFinset.image (embeddedDirection e)

theorem mem_intrinsicAtoms {ν : Area d} (finite : (supp ν).Finite) (v : Dir n) :
    v ∈ intrinsicAtoms e ν finite ↔ ∃ w ∈ supp ν, embeddedDirection e w = v := by
  classical
  simp only [intrinsicAtoms,Finset.mem_image,finite.mem_toFinset]

theorem intrinsicAtoms_inside {ν : Area d} (finite : (supp ν).Finite) (v : Dir n)
    (hv : v ∈ intrinsicAtoms e ν finite) : v.val ∈ E := by
  obtain ⟨w,_,rfl⟩ := (mem_intrinsicAtoms e finite v).mp hv
  exact (e w.val).property

theorem intrinsicAtoms_covers {ν : Area d} (finite : (supp ν).Finite) :
    supp (ambientMeasure e ν) ⊆ (intrinsicAtoms e ν finite : Set _) := by
  let S := (intrinsicAtoms e ν finite : Set (Dir n))
  have closed : IsClosed S := (intrinsicAtoms e ν finite).finite_toSet.isClosed
  apply Measure.support_subset_of_isClosed closed
  change S ∈ ae ((ambientMeasure e ν : Area n) : Measure (Dir n))
  rw [ambientMeasure,FiniteMeasure.toMeasure_map]
  apply (ae_map_iff (embeddedDirection e).continuous.aemeasurable closed.measurableSet).mpr
  exact (ae_mem_supp ν).mono (fun x hx => (mem_intrinsicAtoms e finite _).mpr ⟨x,hx,rfl⟩)

theorem embedded_atom_mass (ν : Area d) (w : Dir d) :
    (ambientMeasure e ν : Measure (Dir n)).real {embeddedDirection e w} = (ν : Measure (Dir d)).real {w} := by
  rw [measureReal_def,ambientMeasure,FiniteMeasure.toMeasure_map,Measure.map_apply
    (embeddedDirection e).continuous.measurable (measurableSet_singleton _)]
  have pre : (embeddedDirection e) ⁻¹' {embeddedDirection e w} = ({w} : Set (Dir d)) :=
    Set.ext (fun y => (embeddedDirection_injective e).eq_iff)
  rw [pre]
  rfl

theorem intrinsicAtoms_positive {ν : Area d} (finite : (supp ν).Finite) (v : Dir n)
    (hv : v ∈ intrinsicAtoms e ν finite) : 0 < (ambientMeasure e ν : Measure (Dir n)).real {v} := by
  obtain ⟨w,hw,rfl⟩ := (mem_intrinsicAtoms e finite v).mp hv
  rw [embedded_atom_mass]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  let S := supp ν \ {w}
  have closed : IsClosed S := (finite.subset diff_subset).isClosed
  have full : S ∈ ae (ν : Measure (Dir d)) :=
    (ae_mem_supp ν).and (compl_mem_ae_iff.mpr h)
  exact (Measure.support_subset_of_isClosed closed full hw).2 (mem_singleton _)

end AFStability.Graph
