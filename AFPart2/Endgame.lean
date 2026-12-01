import AFPart2.Manuscript
import AFPart2.SectionFour
import AFPart2.LimitLinearity

/-! Concrete consequences of the Part I facts about mixed volume and measure.
Theorem B is reduced below to named, separate Part II obligations. -/
open Set MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace AFPart2.Geometry
variable {n k : ℕ}

def pointBody (v : Space n) : Body n where
  carrier := {v}
  convex' := convex_singleton _
  isCompact' := isCompact_singleton
  nonempty' := Set.singleton_nonempty v

@[simp] theorem supportFn_pointBody (v : Space n) : supportFn (pointBody v) = linearFn v := by
  ext u
  simp [supportFn, pointBody, linearFn]

theorem radical_of_tests {C : Refs k} (f : Virtual (k+2))
    (h : ∀ X : Body (k+2), form C f (atom X) = 0) : AFPart2.inRadical (form C) f := by
  intro g
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g1 g2 h1 h2 => simp [h1,h2]
  | single X a =>
    have he : Finsupp.single X a = a • atom X := by simp [atom]
    simp [he,h]

/-- Part I geometry in the form needed for the easy implication. Each field
refers to the concrete Euclidean model. For projection only the
complementary mixed-volume factor, independent of the body in the block,
is needed. -/
structure ClassicalFacts (C : Refs k) (μ : Area (k+2)) : Prop where
  nonneg : ∀ L, 0 ≤ mv C L L
  primitive : ∀ L, 0 < mv C L L → AFPart2.primitiveNonpos (form C) (atom L)
  symmetry : ∀ f g, form C f g = form C g f
  areas : ∀ X, ∃ ν : Area (k+2), IsArea C X ν ∧ supp ν ⊆ supp μ ∧
    ∀ s : Space (k+2), (∫ u, linearFn s u ∂(ν : Measure (Dir (k+2)))) = 0
  projection : ∀ (a : MaxBlock C) (X : Body (k+2)), ∃ c : ℝ,
    ∀ M : Body (k+2), M.carrier ⊆ (blockSpace C a.val : Set _) →
      mv C M X = c * intrinsic C a M
  spanning : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤

theorem background_from_classical {C : Refs k} {μ : Area (k+2)}
    (H : ClassicalFacts C μ) : Background C μ := by
  refine ⟨H.nonneg, H.primitive, H.symmetry, ?_, ?_, ?_⟩
  · intro s
    refine ⟨atom (pointBody s), by simp, radical_of_tests _ ?_⟩
    intro X
    obtain ⟨ν, hν, _, hz⟩ := H.areas X
    have h := hν (pointBody s)
    rw [supportFn_pointBody, hz] at h
    have hd : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
    simpa using (mul_eq_zero.mp h.symm).resolve_left hd.ne'
  · rintro a g ⟨M,N,hM,hN,he,rfl⟩
    refine ⟨atom M - atom N, by simp, radical_of_tests _ ?_⟩
    intro X
    obtain ⟨c,h⟩ := H.projection a X
    simp [h M hM,h N hN,he]
  · intro f hf
    apply radical_of_tests
    intro X
    obtain ⟨ν, hν, hsub, _⟩ := H.areas X
    have hi := virtual_area_representation C X ν hν f
    have hz : (∫ u, eval f u ∂(ν : Measure (Dir (k+2)))) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_mem_supp ν] with u hu
      exact hf u (hsub hu)
    rw [hz] at hi
    have hd : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
    exact (mul_eq_zero.mp hi.symm).resolve_left hd.ne'

/-- lem:limit-linearity for the original mixed area measures, using only the
spanning support fact in Part I. -/
theorem limitLinearity_of_spanning {C : Refs k} {μ : Area (k+2)}
    (hs : Submodule.span ℝ (Subtype.val '' supp μ) = ⊤) : LimitLinearity C μ := by
  intro f Ds ν _ _ hm h
  exact AFPart2.Replacement.limitLinearity μ ν hm ⟨eval f, continuous_eval f⟩ hs h

/-- Both the reverse implication and uniqueness of the scale use only Part I. -/
theorem equality_and_scale_of_representation {C : Refs k} {μ : Area (k+2)}
    (H : ClassicalFacts C μ) (K L : Body (k+2)) (hKL : 0 < mv C K L) {a : ℝ}
    (h : represented C μ (eval (difference K L a))) :
    mv C K L ^ 2 = mv C K K * mv C L L ∧ a = mv C K L / mv C L L := by
  have hr := radical_of_represented (background_from_classical H) h
  have hk : 0 < form C (atom K) (atom L) := by simpa using hKL
  have ht := hr (atom L)
  have hu := hr (atom K)
  have hs : mv C L K = mv C K L := by simpa using H.symmetry (atom L) (atom K)
  simp [difference,hs] at ht hu
  constructor
  · calc
      mv C K L ^ 2 = (a * mv C L L) * mv C K L := by rw [← sub_eq_zero.mp ht]; ring
      _ = mv C K K * mv C L L := by rw [sub_eq_zero.mp hu]; ring
  · simpa using AFPart2.ratio_of_inRadical (form C) hk hr

/-- Main checked reduction. The geometric input from Part II consists of
three propositions displayed here. The limit-linearity lemma is discharged. -/
theorem theoremB_of_three_geometric_results
    (classicalFacts : ∀ k (C : Refs k), centeredRefs C → Critical C →
      ∀ μ, IsArea C (ball _) μ → ClassicalFacts C μ)
    (partII : ∀ k (C : Refs k), centeredRefs C → Critical C → ∀ μ, IsArea C (ball _) μ →
      CriticalPolytopeReplacement C ∧ CriticalMeasureApproximation C μ ∧ SimultaneousCorrection C) :
    TheoremB := by
  apply theoremB_of_partII
  · intro k C hz hc μ hμ
    exact background_from_classical (classicalFacts k C hz hc μ hμ)
  · intro k C hz hc μ hμ
    obtain ⟨p,m,s⟩ := partII k C hz hc μ hμ
    exact ⟨p,m,limitLinearity_of_spanning (classicalFacts k C hz hc μ hμ).spanning,s⟩

end AFPart2.Geometry
