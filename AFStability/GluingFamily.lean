import AFStability.GluingSample
import AFStability.GluingFinish

/-! The measured replacement step of the induction on nonpolytopal blocks.
The probability bounds are taken on the product law before the primitive
function g is chosen; the optimal stability constants are never integrated. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
variable {k : ℕ}

/-- A sampled polytopal solution of the intrinsic Minkowski problem, carrying
the moment-preserving random quadrature on its block. -/
structure PolytopalLaw (C : Refs k) (a : MaxBlock C) (Ω : Type*) [MeasurableSpace Ω] where
  law : ProbabilityMeasure Ω
  body : Ω → LocalBody C a
  poly : ∀ x, isPoly (body x).val
  original : Area (k+2)
  sampled : Ω → Area (k+2)
  sampledMass : ∀ x, (sampled x).mass = original.mass
  originalArea : IsIntrinsicArea C a.val (blockSpace C a.val) original
  sampledArea : ∀ x, IsIntrinsicArea (overwriteBlock C a (body x).val) a.val (blockSpace C a.val) (sampled x)
  barycenter : ∀ f : Fn (k+2), (∫ x, AFStability.moment (sampled x) f ∂(law : Measure Ω)) =
    AFStability.moment original f

/-- Raw mixed-volume data for a product law. The three fixed integrands are
the original and the two successive applications of the critical-measure
formula; none is a stability estimate. -/
structure PairLaw (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (Ω Λ : Type*) [MeasurableSpace Ω] [MeasurableSpace Λ] where
  left : PolytopalLaw C a Ω
  right : PolytopalLaw C b Λ
  geometry : ∀ x y, SampleGeometry C a b ξ (left.body x) (right.body y)
  firstMoment : ∀ g, ∃ f : Fn (k+2), Energy C g = AFStability.moment left.original f ∧
    ∀ x, Energy (firstTuple C a b (left.body x)) g = AFStability.moment (left.sampled x) f
  secondMoment : ∀ g, ∃ f : Fn (k+2), Energy C g = AFStability.moment right.original f ∧
    ∀ y, Energy (secondTuple C a b (right.body y)) g = AFStability.moment (right.sampled y) f
  mixedMoment : ∀ g x, ∃ f : Fn (k+2),
    Energy (firstTuple C a b (left.body x)) g = AFStability.moment right.original f ∧
    ∀ y, Energy (bothTuple C a b (left.body x) (right.body y)) g = AFStability.moment (right.sampled y) f
  integrable : ∀ g, Common C a b g →
    Integrable (fun x => Energy (firstTuple C a b (left.body x)) g) (left.law : Measure Ω) ∧
    Integrable (fun y => Energy (secondTuple C a b (right.body y)) g) (right.law : Measure Λ) ∧
    Integrable (fun z : Ω × Λ => Energy (bothTuple C a b (left.body z.1) (right.body z.2)) g)
      ((left.law : Measure Ω).prod (right.law : Measure Λ))

/-- Induction on the three replaced tuples yields one unchanged-block
correction with an original-measure error uniformly controlled for all g∈P. -/
theorem PairLaw.estimate {C : Refs k} {a b : MaxBlock C} {ξ : Unchanged a b → Area (k+2)}
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (H : PairLaw C a b ξ Ω Λ) (hc : Critical C) (hab : a ≠ b) (ha : a.val ∈ exceptional C) (hb : b.val ∈ exceptional C)
    (ih : ∀ D : Refs k, Critical D → (exceptional D).card < (exceptional C).card → Stable D) :
    ∃ M ≥ (0 : ℝ), ∀ g, Common C a b g → ∃ w ∈ unchangedSpace C a b ξ,
      absIntegral (PartI.area C (testSum C a b)) (virtualTrace _ g-w) ≤ M*Real.sqrt (Energy C g) := by
  let μ : Measure Ω := H.left.law
  let ν : Measure Λ := H.right.law
  haveI : IsProbabilityMeasure μ := H.left.law.property
  haveI : IsProbabilityMeasure ν := H.right.law.property
  let A := H.left.body
  let B := H.right.body
  let S (l : ℕ) := {z : Ω × Λ | SampleBound C a b ξ (A z.1) (B z.2) l}
  have cover (z : Ω × Λ) : ∃ l, z ∈ S l := by
    have d₁ := count_decreases hc a ha (A z.1).val (H.left.poly z.1) (A z.1).property.2
    have d₂ := count_decreases hc b hb (B z.2).val (H.right.poly z.2) (B z.2).property.2
    have d₃ := double_count_decreases hc a b ha (A z.1).val (B z.2).val
      (H.left.poly z.1) (H.right.poly z.2) (A z.1).property.2 (B z.2).property.2
    exact (H.geometry z.1 z.2).bounded hc hab ⟨d₁.1,ih _ d₁.1 d₁.2⟩ ⟨d₂.1,ih _ d₂.1 d₂.2⟩
      ⟨d₃.1,ih _ d₃.1 d₃.2⟩
  obtain ⟨l,K,hK,sel⟩ := selectThree (μ.prod ν) S cover
  let L : ℝ := l
  have hL : 0 ≤ L := Nat.cast_nonneg _
  refine ⟨(4*(1+L+L)*L)*Real.sqrt K,by positivity,?_⟩
  intro g hg
  let A₁ (x : Ω) := Energy (firstTuple C a b (A x)) g
  let B₁ (y : Λ) := Energy (secondTuple C a b (B y)) g
  let AB (z : Ω × Λ) := Energy (bothTuple C a b (A z.1) (B z.2)) g
  have hx (z : Ω × Λ) : 0 ≤ A₁ z.1 :=
    neg_nonneg.mpr (PartI.primitive _ (testSum_positive hc a b hab (some (A z.1)) none) g (common_pair_sum hg _ _))
  have hy (z : Ω × Λ) : 0 ≤ B₁ z.2 :=
    neg_nonneg.mpr (PartI.primitive _ (testSum_positive hc a b hab none (some (B z.2))) g (common_pair_sum hg _ _))
  have hxy (z : Ω × Λ) : 0 ≤ AB z :=
    neg_nonneg.mpr (PartI.primitive _ (testSum_positive hc a b hab (some (A z.1)) (some (B z.2))) g (common_pair_sum hg _ _))
  obtain ⟨f,eq₁,ef⟩ := H.firstMoment g
  obtain ⟨p,eq₂,ep⟩ := H.secondMoment g
  have fa : (∫ x, A₁ x ∂μ) = Energy C g := by
    simpa only [A₁,A,ef,eq₁,μ] using H.left.barycenter f
  have fb : (∫ y, B₁ y ∂ν) = Energy C g := by
    simpa only [B₁,B,ep,eq₂,ν] using H.right.barycenter p
  have fab (x : Ω) : (∫ y, AB (x,y) ∂ν) = A₁ x := by
    obtain ⟨q,eq₃,eq'⟩ := H.mixedMoment g x
    simpa only [AB,A₁,A,B,eq',eq₃,ν] using H.right.barycenter q
  obtain ⟨i₁,i₂,i₃⟩ := H.integrable g hg
  have iA : Integrable A₁ μ := i₁
  have iB : Integrable B₁ ν := i₂
  have iAB : Integrable AB (μ.prod ν) := i₃
  have mean := threeCostsMean μ ν A₁ B₁ AB iA iB iAB (Energy C g) fa fb fab
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := sel (fun z => A₁ z.1) (fun z => B₁ z.2) AB (Energy C g)
    hx hy hxy (((iA.comp_fst ν).add (iB.comp_snd μ)).add iAB) mean
  obtain ⟨w,hw,he⟩ := (H.geometry z.1 z.2).glue hL hz hg h₁ h₂ h₃
  rw [Real.sqrt_mul hK.le] at he
  exact ⟨w,hw,by simpa only [mul_assoc] using he⟩

end AFStability.Gluing
