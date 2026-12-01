import AFStability.GraphFaceProjection
import AFStability.GraphFiniteWeights

/-! Monotonicity of full-degree mixed volume on arbitrary finite-dimensional
Euclidean planes, including the zero- and one-dimensional cases. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
open scoped Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem mixedVolume_mono_in_plane {m : ℕ} (rank : Module.finrank ℝ V = m)
    (F G : Fin m → ConvexBody V) (incl : ∀ i, F i ≤ G i) :
    polarization volume (List.ofFn fun i => (F i).carrier) ≤
      polarization volume (List.ofFn fun i => (G i).carrier) := by
  classical
  rcases m with _ | m
  · simp
  rcases m with _ | m
  · rw [ofFn_indexPolar,ofFn_indexPolar]
    unfold indexPolar
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    by_cases h : s = ∅
    · simp [h]
    · have h0 : (0 : Fin 1) ∈ s := by
        obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have he : j = 0 := Fin.ext (by omega)
        exact he ▸ hj
      have es : s = {0} := by ext i; have hi : i = 0 := Fin.ext (by omega); subst i; simp [h0]
      rw [es]
      simp only [Finset.card_singleton,Nat.sub_self,pow_zero,one_mul,Finset.sum_singleton]
      exact ENNReal.toReal_mono (G 0).isCompact.measure_lt_top.ne (measure_mono (incl 0))
  · let e := ((stdOrthonormalBasis ℝ V).reindex (finCongr rank)).repr
    let A (i) := isometryBody e (F i)
    let B (i) := isometryBody e (G i)
    have le (i) : A i ≤ B i := Set.image_mono (incl i)
    have ht (T : Fin (m+2) → ConvexBody V) : polarization volume (List.ofFn fun i => (T i).carrier) =
        mv (fun j => isometryBody e (T j.succ.succ)) (isometryBody e (T 0)) (isometryBody e (T (0 : Fin (m+1)).succ)) := by
      have iso := (polarization_isometry e (List.ofFn fun i => (T i).carrier)).symm
      refine iso.trans ?_
      rw [List.map_ofFn,List.ofFn_succ,List.ofFn_succ]
      rfl
    rw [ht,ht]
    exact (referenceSlotLaws_of_areas (k:=m) (fun C Y => PartI.exists_area C Y)).mono
      (fun j => le j.succ.succ) (le 0) (le (0 : Fin (m+1)).succ)

end AFStability.Graph
