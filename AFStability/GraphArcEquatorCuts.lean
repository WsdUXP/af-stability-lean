import AFStability.GraphArcCone
import AFStability.GraphMeasuredArcs

/-! Independent of any fan sorting, a shorter great-circle arc either lies
in a linear subspace or has at most one interior intersection with it. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

theorem circle_contained_of_two_points (W : Submodule ℝ (Space n)) (p t : Space n)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < Real.pi)
    (pr : circle p t r ∈ W) (ps : circle p t s ∈ W) :
    ∀ x, circle p t x ∈ W := by
  have d := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hrs) (by linarith : s-r < Real.pi)
  have sn := Real.sin_pos_of_pos_of_lt_pi hr (hrs.trans hs)
  have eq : Real.sin (s-r) • p = Real.sin s • circle p t r - Real.sin r • circle p t s := by
    simp only [circle,Real.sin_sub,smul_add,smul_smul,sub_smul]
    module
  have mp : Real.sin (s-r) • p ∈ W := eq ▸ W.sub_mem (W.smul_mem _ pr) (W.smul_mem _ ps)
  have hp : p ∈ W := by simpa [smul_smul,d.ne'] using W.smul_mem (Real.sin (s-r))⁻¹ mp
  have mt : Real.sin r • t ∈ W := by simpa [circle] using W.sub_mem pr (W.smul_mem (Real.cos r) hp)
  have ht : t ∈ W := by simpa [smul_smul,sn.ne'] using W.smul_mem (Real.sin r)⁻¹ mt
  exact fun x => W.add_mem (W.smul_mem _ hp) (W.smul_mem _ ht)

/-- The non-equatorial intersections are explicitly bounded by one mark,
and the bound is independent of every mixed volume and facet weight. -/
theorem arc_subspace_marks {ι : Type*} (A : Directions n ι) (e : ι) (W : Submodule ℝ (Space n))
    (short : A.len e < Real.pi) : ∃ marks : Finset ℝ, marks.card ≤ 1 ∧
      (∀ s ∈ marks, s ∈ Ioo 0 (A.len e)) ∧ ((∀ s, A.arc e s ∈ W) ∨
        ∀ s ∈ Ioo 0 (A.len e), A.arc e s ∈ W ↔ s ∈ marks) := by
  classical
  by_cases all : ∀ s, A.arc e s ∈ W
  · exact ⟨∅,by simp,by simp,Or.inl all⟩
  by_cases hits : ∃ t ∈ Ioo 0 (A.len e), A.arc e t ∈ W
  · obtain ⟨r,hr,hW⟩ := hits
    refine ⟨{r},by simp,fun s hs => (Finset.mem_singleton.mp hs) ▸ hr,Or.inr (fun s hs => ?_)⟩
    rw [Finset.mem_singleton]
    refine ⟨fun h => ?_,fun eq => eq ▸ hW⟩
    rcases lt_trichotomy s r with hsr | eq | hrs
    · exact (all (circle_contained_of_two_points W (A.start e) (A.tangent e) hs.1 hsr (hr.2.trans short) h hW)).elim
    · exact eq
    · exact (all (circle_contained_of_two_points W (A.start e) (A.tangent e) hr.1 hrs (hs.2.trans short) hW h)).elim
  · exact ⟨∅,by simp,by simp,Or.inr (fun s hs => iff_of_false (fun h => hits ⟨s,hs,h⟩) (Finset.notMem_empty _))⟩

end AFStability.Graph
