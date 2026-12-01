import AFStability.GluingDensity
import AFStability.GluingAreaGeometry
import AFStability.GluingIntegrability

/-! Quadratic moment identities and product integrability for two independent
intrinsic moment rules, with arbitrary pointwise Minkowski solutions. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set Topology
namespace AFStability.Gluing
variable {k d d' : ℕ} {C : Refs k} {a b : MaxBlock C}
variable {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} {e' : Space d' ≃ₗᵢ[ℝ] blockSpace C b.val}
variable {Ω Λ : Type*} [TopologicalSpace Ω] [TopologicalSpace Λ] [MeasurableSpace Ω] [MeasurableSpace Λ]
variable (P : CoordinateLaw C a e Ω) (Q : CoordinateLaw C b e' Λ)

private theorem matchBoth (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (t : MaxBlock C) :
    ∃ c : MaxBlock (pairRefs C a b i j), c.val = t.val ∧ blockSpace (pairRefs C a b i j) c.val = blockSpace C t.val :=
  ⟨matchBlock hc a b i j t,matchBlock_val hc a b i j t,matchBlock_space hc a b i j t⟩

private theorem leftMoments (hc : Critical C) (hab : a ≠ b) (j : Option (LocalBody C b)) (g : Virtual (k+2)) :
    ∃ f : Fn (k+2), Energy (pairRefs C a b none j) g = AFStability.moment P.actual.original f ∧
      ∀ x, Energy (pairRefs C a b (some (P.actual.body x)) j) g = AFStability.moment (P.actual.sampled x) f := by
  obtain ⟨c,hidx,hspace⟩ := matchBoth hc a b none j a
  have hon (t) (ht : t ∈ a.val) : pairRefs C a b none j t = C t := by
    have hm : t ∉ b.val := fun hm => hab (maxBlock_eq_of_common_index hc a b ht hm)
    cases j <;> simp [pairRefs,overwriteBlock,hm]
  obtain ⟨f,he,hf⟩ := P.density (pairRefs C a b none j) (pairCritical hc a b none j) c hidx hspace hon g
  exact ⟨f,he,fun x => (congrArg (fun R => Energy R g) (overwrite_pair_left hc a b hab none j (P.actual.body x)).symm).trans (hf x)⟩

private theorem rightMoments (hc : Critical C) (hab : a ≠ b) (i : Option (LocalBody C a)) (g : Virtual (k+2)) :
    ∃ f : Fn (k+2), Energy (pairRefs C a b i none) g = AFStability.moment Q.actual.original f ∧
      ∀ y, Energy (pairRefs C a b i (some (Q.actual.body y))) g = AFStability.moment (Q.actual.sampled y) f := by
  obtain ⟨c,hidx,hspace⟩ := matchBoth hc a b i none b
  have hon (t) (ht : t ∈ b.val) : pairRefs C a b i none t = C t := by
    have hm : t ∉ a.val := fun hm => hab (maxBlock_eq_of_common_index hc a b hm ht)
    cases i <;> simp [pairRefs,overwriteBlock,hm]
  obtain ⟨f,he,hf⟩ := Q.density (pairRefs C a b i none) (pairCritical hc a b i none) c hidx hspace hon g
  exact ⟨f,he,fun y => (congrArg (fun R => Energy R g) (overwrite_pair_right a b i none (Q.actual.body y)).symm).trans (hf y)⟩

include P Q in
theorem pairLaw_from_coordinateLaw [BorelSpace Ω] [BorelSpace Λ] [CompactSpace Ω] [CompactSpace Λ]
    [TopologicalSpace.MetrizableSpace Ω] [SecondCountableTopology Ω]
    (hc : Critical C) (hab : a ≠ b) (ξ : Unchanged a b → Area (k+2))
    (hi : ∀ t, IsIntrinsicArea C t.val.val (blockSpace C t.val.val) (ξ t))
    (cent : ∀ t (v : Space (k+2)), (∫ x, linearFn v x ∂(ξ t : Measure (Dir (k+2)))) = 0) :
    Nonempty (PairLaw C a b ξ Ω Λ) := by
  refine ⟨⟨P.actual,Q.actual,(fun x y => (sampleGeometry_from_partI hc a b hab ξ hi cent P.actual Q.actual x y).some),
    leftMoments P hc hab none,rightMoments Q hc hab none,(fun g x => rightMoments Q hc hab (some (P.actual.body x)) g),?_⟩⟩
  intro g hg
  let A (x : Ω) := Energy (firstTuple C a b (P.actual.body x)) g
  let B (y : Λ) := Energy (secondTuple C a b (Q.actual.body y)) g
  let AB (z : Ω × Λ) := Energy (bothTuple C a b (P.actual.body z.1) (Q.actual.body z.2)) g
  obtain ⟨f,_,hf⟩ := leftMoments P hc hab none g
  obtain ⟨q,_,hq⟩ := rightMoments Q hc hab none g
  have intA : Integrable A (P.actual.law : Measure Ω) := by
    have eq (x : Ω) : A x = AFStability.moment (P.actual.sampled x) f := hf x
    exact (show Continuous A by simpa only [funext eq] using P.continuous_test f).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have intB : Integrable B (Q.actual.law : Measure Λ) := by
    have eq (y : Λ) : B y = AFStability.moment (Q.actual.sampled y) q := hq y
    exact (show Continuous B by simpa only [funext eq] using Q.continuous_test q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨intA,intB,integrable_separate_nonneg _ _ A AB intA ?_ ?_ ?_ ?_⟩
  · intro z
    exact neg_nonneg.mpr (PartI.primitive _ (testSum_positive hc a b hab (some (P.actual.body z.1)) (some (Q.actual.body z.2)))
      g (common_pair_sum hg _ _))
  · intro y
    obtain ⟨v,_,hv⟩ := leftMoments P hc hab (some (Q.actual.body y)) g
    simpa only [AB,hv] using P.continuous_test v
  · intro x
    obtain ⟨v,_,hv⟩ := rightMoments Q hc hab (some (P.actual.body x)) g
    simpa only [AB,hv] using Q.continuous_test v
  · intro x
    obtain ⟨v,he,hv⟩ := rightMoments Q hc hab (some (P.actual.body x)) g
    simpa only [AB,A,he,hv] using Q.actual.barycenter v

end AFStability.Gluing
