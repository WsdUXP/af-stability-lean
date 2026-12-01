import AFStability.GraphReferenceSample

/-! Adding opposite atoms to a centered spanning finite measure gives a
polytopal Minkowski solution with a prescribed unit facet normal. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry Quadrature Set MeasureTheory
variable {k d : ℕ}

private def singleNormal (w : Dir d) : Area d := ⟨Measure.dirac w,inferInstance⟩

private theorem singleNormal_support (w : Dir d) : supp (singleNormal w) = {w} := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_singleton
    change {w} ∈ ae (Measure.dirac w)
    simp
  · apply Set.singleton_subset_iff.mpr
    apply (Measure.mem_support_iff_forall _).mpr
    intro S h
    change 0 < (Measure.dirac w) S
    apply lt_of_lt_of_le _ (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds h)))
    simp

theorem polytope_with_prescribed_normal {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (w : Dir d) :
    ∃ (A : Body d) (ν : Area d), direction A = ⊤ ∧ IsSurfaceArea A ν ∧ isPoly A ∧
      (0 : Space d) ∈ A.carrier ∧ (supp ν).Finite ∧ w ∈ supp ν := by
  obtain ⟨ξ,hi⟩ := PartI.intrinsic_area_exists C hc a e
  obtain ⟨_,μ,_,_,_,_,data,_⟩ := polytopal_reference_for_tests hc a e ξ hi 0 (fun j => j.elim0)
  have span := spanning_of_sphereMoments_eq ξ μ (PartI.intrinsic_area_spanning hc a e hi) data.2.2.symm
  have center := (firstMoment_eq_of_sphereMoments_eq μ ξ data.2.2).trans (PartI.intrinsic_area_centered hc a e hi)
  let q : Dir d := ⟨-w.val,by simp⟩
  let D := singleNormal w + singleNormal q
  let ν := μ + D
  have spanning : supportSpan ν = ⊤ := by simpa [ν] using mixture_span μ D span 1
  have add (A B : Area d) : supp (A+B) = supp A ∪ supp B := by
    change ((A+B : Area d) : Measure (Dir d)).support = _
    rw [FiniteMeasure.toMeasure_add,Measure.support_add];rfl
  have supports : supp ν = supp μ ∪ ({w} ∪ {q}) := by rw [show ν = μ+(singleNormal w+singleNormal q) from rfl,add,add,singleNormal_support,singleNormal_support]
  have finite : (supp ν).Finite := supports ▸ data.1.union ((finite_singleton w).union (finite_singleton q))
  have int (B : Area d) : Integrable (fun u : Dir d => u.val) (B : Measure _) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cent : (∫ u : Dir d, u.val ∂(ν : Measure _)) = 0 := by
    change (∫ u : Dir d, u.val ∂((μ+D : Area d) : Measure _)) = 0
    rw [FiniteMeasure.toMeasure_add,integral_add_measure (int μ) (int D),center,zero_add]
    change (∫ u : Dir d, u.val ∂((singleNormal w+singleNormal q : Area d) : Measure _)) = 0
    rw [FiniteMeasure.toMeasure_add, integral_add_measure (int _) (int _)]
    change (∫ u : Dir d, u.val ∂Measure.dirac w)+(∫ u : Dir d, u.val ∂Measure.dirac q) = 0
    simp [q]
  have hd : 2 ≤ d := by
    have eq : d = blockDim C a := by simpa [Space,blockDim] using e.toLinearEquiv.finrank_eq
    rw [eq]; exact PartI.blockDim_ge_two a
  obtain ⟨A,hA,hν⟩ := PartI.minkowski_intrinsic d hd ν spanning cent
  refine ⟨recenteredBody A,ν,(direction_recentered A).trans hA,surface_recentered A hν,
    (poly_recentered A).mp (PartI.finite_surface_polytope hd A ν hA hν finite),zero_mem_recentered A,finite,?_⟩
  rw [supports]
  exact Or.inr (Or.inl (mem_singleton _))

end AFStability.OneBlock
