import AFStability.GraphChartReplacementWeight
import AFStability.GraphRayTraceMeasure

/-! Changing the enumeration of the outside slots preserves the transverse
edge weight. This identifies the chart measure and network weights. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry MeasureTheory Set
variable {k r n : ℕ}

private def traceLookup {ι : Type*} (P : ι → Prop) (l : List ι) (nodup : l.Nodup)
    (covers : ∀ i, i ∈ l ↔ P i) : Fin l.length ≃ {i : ι // P i} := by
  let f (i : Fin l.length) : {i : ι // P i} := ⟨l.get i,(covers _).mp (List.get_mem l i)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact (List.nodup_iff_injective_get.mp nodup) (congrArg Subtype.val h)
  · intro j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((covers j.val).mpr j.property)
    exact ⟨i,Subtype.ext hi⟩

private theorem polar_enumeration {ι V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure V) (P : ι → Prop) [Fintype {i : ι // P i}] (g : ι → Set V)
    (l : List ι) (nodup : l.Nodup) (covers : ∀ i, i ∈ l ↔ P i) :
    polarization μ (l.map g) = indexPolar μ (Fintype.card {i : ι // P i}) (fun i : {i : ι // P i} => g i.val) := by
  let e := traceLookup P l nodup covers
  have length : l.length = Fintype.card {i : ι // P i} := by simpa using Fintype.card_congr e
  have he : l.map g = List.ofFn (g ∘ l.get) := by rw [←List.map_ofFn,List.ofFn_get]
  rw [he,ofFn_indexPolar]
  refine Eq.trans ?_ (indexPolar_congr μ _ e (fun i : {i : ι // P i} => g i.val) (g ∘ l.get) (fun _ => rfl)).symm
  exact congrArg (fun m => indexPolar μ m (g ∘ l.get)) length

private def outsideIndices (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2))) :=
  o (0 : Fin (r+1)).succ :: ((Finset.univ \ tailBlock I o).sort (· ≤ ·)).map (fun i => o i.succ.succ)

private theorem outsideIndices_nodup (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2))) :
    (outsideIndices I o).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · simp only [List.mem_map,not_exists]
    intro i hi
    have ne : o i.succ.succ ≠ o (0 : Fin (r+1)).succ :=
      fun h => i.succ_ne_zero (Fin.succ_inj.mp (o.injective h))
    exact ne hi.2
  · exact List.Nodup.map (fun _ _ h => Fin.succ_inj.mp (Fin.succ_inj.mp (o.injective h))) (Finset.sort_nodup _ _)

private theorem outsideIndices_covers (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2)))
    (first : o 0 ∈ I) (second : o (0 : Fin (r+1)).succ ∉ I) (j : Fin (r+2)) :
    j ∈ outsideIndices I o ↔ j ∉ I := by
  classical
  constructor
  · intro hm
    rcases List.mem_cons.mp hm with hj | hj
    · simpa [hj] using second
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      simpa [tailBlock] using hi
  · intro hj
    obtain ⟨l,rfl⟩ := o.surjective j
    refine Fin.cases (fun h => (h first).elim) (fun m => ?_) l hj
    refine Fin.cases (by simp [outsideIndices]) (fun i hi => ?_) m
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨i,by simpa [tailBlock] using hi,rfl⟩

theorem orderedOutside_weight {C : Refs (r+2)} (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2)))
    (first : o 0 ∈ I) (second : o (0 : Fin (r+1)).succ ∉ I)
    (W : Submodule ℝ (Space (r+2+2))) (a : Space (r+2+2)) (u : Dir (r+2+2)) :
    fiberEdgeWeight W a (orderedOutside C I o u).get =
      fiberEdgeWeight W a (fun i => exposedBody ((outerSlots C I).get i) u) := by
  classical
  let H := W ⊓ (ℝ ∙ a)ᗮ
  let g (j : Fin (r+2)) := H.orthogonalProjection '' (exposedBody (C j) u).carrier
  have ord : polarization volume ((outsideIndices I o).map g) =
      polarization volume (((Finset.univ \ I).sort (· ≤ ·)).map g) := by
    refine (polar_enumeration volume (fun i => i ∉ I) g _ (outsideIndices_nodup _ _) (outsideIndices_covers _ _ first second)).trans ?_
    exact (polar_enumeration volume (fun i => i ∉ I) g _ (Finset.sort_nodup _ _) (fun i => by simp)).symm
  change polarization volume (List.ofFn ((fun K : Body _ => H.orthogonalProjection '' K.carrier) ∘
    (orderedOutside C I o u).get)) = polarization volume (List.ofFn ((fun K : Body _ =>
      H.orthogonalProjection '' (exposedBody K u).carrier) ∘ (outerSlots C I).get))
  rw [←List.map_ofFn,List.ofFn_get,←List.map_ofFn,List.ofFn_get]
  simpa [orderedOutside,outsideIndices,outerSlots,List.map_map,Function.comp_def,g] using ord

end AFStability.Graph
