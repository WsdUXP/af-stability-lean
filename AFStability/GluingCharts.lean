import AFStability.GluingProjections
import AFStability.GluingCoordinate
import AFStability.BlockMeasureSpan

/-! All single-corner charts are constructed from orthonormal coordinates
and the Part I mixed-area identities. Maximal block indices are transported
by the actual dimension inclusions of the replacement cube. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
open scoped RealInnerProductSpace
namespace AFStability.Gluing
variable {k : ℕ}

def matchBlock {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) : MaxBlock C ≃ MaxBlock (pairRefs C a b i j) :=
  (pairBlocks_equiv hc a b i j).choose

theorem matchBlock_val {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (t : MaxBlock C) :
    (matchBlock hc a b i j t).val = t.val := (pairBlocks_equiv hc a b i j).choose_spec t

theorem matchBlock_space {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (t : MaxBlock C) :
    blockSpace (pairRefs C a b i j) (matchBlock hc a b i j t).val = blockSpace C t.val := by
  rw [matchBlock_val,(pairRefs_spaces hc a b i j).2 t]

theorem pairCritical {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) : Critical (pairRefs C a b i j) :=
  critical_of_blockDimensions_le hc fun _ => Submodule.finrank_mono (iSup₂_mono (fun m _ => (pairRefs_spaces hc a b i j).1 m))

def canonicalProbe {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (t : MaxBlock C) (X : Body (k+2)) :
    Probe (pairRefs C a b i j) (blockSpace C t.val) X :=
  let D := pairRefs C a b i j
  let c := matchBlock hc a b i j t
  { index := c
    same := matchBlock_space hc a b i j t
    d := blockDim D c
    chart := intrinsicCoordinates D c
    measures := (PartI.mixed_area_duality_family (pairCritical hc a b i j) c (intrinsicCoordinates D c) X).some
    existence := PartI.minkowski_intrinsic _ (PartI.blockDim_ge_two c) }

theorem pairBlock_measure_span {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (t : MaxBlock C) :
    supportSpan (PartI.area (pairRefs C a b i j) (ballOf C t)) = (blockSpace C t.val)ᗮ := by
  have hh := block_measure_span (pairCritical hc a b i j) (matchBlock hc a b i j t)
  simpa only [matchBlock_space,ballOf] using hh

theorem pair_orthogonalSupport {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (t : MaxBlock C) :
    orthogonalSupport (blockSpace C t.val) (PartI.area (pairRefs C a b i j) (ballOf C t)) := by
  intro u hu
  rw [← pairBlock_measure_span hc a b i j t]
  exact Submodule.subset_span ⟨u,hu,rfl⟩

def comparisonCharts_at {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (ξ : Unchanged a b → Area (k+2)) (hi : ∀ t, IsIntrinsicArea C t.val.val (blockSpace C t.val.val) (ξ t))
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (X : Body (k+2)) :
    ComparisonCharts C a b ξ (pairRefs C a b i j) X where
  probe t := canonicalProbe hc a b i j t.val X
  others u t htu K _ := projection_frozen t.val (hi t) (fun m hm => by
    have hu : m ∉ u.val.val := fun hm' => htu (Subtype.ext (maxBlock_eq_of_common_index hc t.val u.val hm hm'))
    change intrinsicReplacement (pairRefs C a b i j) (matchBlock hc a b i j u.val) _ K m = C m
    simp [intrinsicReplacement,matchBlock_val,hu,pairRefs_unchanged hc a b i j t hm]) X

private theorem corner_left {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (A : LocalBody C a) :
    overwriteBlock (pairRefs C a b i j) a A.val = pairRefs C a b (some A) j := by
  funext t
  by_cases hx : t ∈ a.val
  · have hy : t ∉ b.val := fun hm => hab (maxBlock_eq_of_common_index hc a b hx hm)
    cases j <;> simp [pairRefs,overwriteBlock,hx,hy]
  · cases i <;> cases j <;> simp [pairRefs,overwriteBlock,hx]

private theorem corner_right {C : Refs k} (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (B : LocalBody C b) :
    overwriteBlock (pairRefs C a b i j) b B.val = pairRefs C a b i (some B) := by
  funext t
  cases i <;> cases j <;> by_cases ht : t ∈ b.val <;> simp [pairRefs,overwriteBlock,ht]

private theorem replace_probe {C D : Refs k} (a : MaxBlock C) (t : MaxBlock D) (same : t.val = a.val)
    {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] blockSpace D t.val) (K : Body d) :
    intrinsicReplacement D t e K = overwriteBlock D a (embeddedBody e K) := by
  funext m
  simp only [intrinsicReplacement,overwriteBlock,same]

theorem cornerCharts_at {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    Nonempty (CornerCharts C a b (pairRefs C a b i j)) := by
  let p := canonicalProbe hc a b i j a (ballOf C b)
  let q := canonicalProbe hc a b i j b (ballOf C a)
  refine ⟨⟨p,q,?_,?_⟩⟩
  · intro K hK
    let A : LocalBody C a := ⟨embeddedBody p.chart K,fun _ hx => p.same.le (embeddedBody_inside _ _ hx),
      (embeddedBody_full _ _ hK).trans p.same⟩
    exact ⟨some A,j,(replace_probe a p.index (matchBlock_val hc a b i j a) p.chart K).trans (corner_left hc a b hab i j A)⟩
  · intro K hK
    let B : LocalBody C b := ⟨embeddedBody q.chart K,fun _ hx => q.same.le (embeddedBody_inside _ _ hx),
      (embeddedBody_full _ _ hK).trans q.same⟩
    exact ⟨i,some B,(replace_probe b q.index (matchBlock_val hc a b i j b) q.chart K).trans (corner_right a b i j B)⟩

theorem overwrite_pair_left {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (A : LocalBody C a) :
    overwriteBlock (pairRefs C a b i j) a A.val = pairRefs C a b (some A) j :=
  corner_left hc a b hab i j A

theorem overwrite_pair_right {C : Refs k} (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (B : LocalBody C b) :
    overwriteBlock (pairRefs C a b i j) b B.val = pairRefs C a b i (some B) :=
  corner_right a b i j B

end AFStability.Gluing
