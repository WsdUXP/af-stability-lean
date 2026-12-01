import AFPart2.Geometry
import AFPart2.Radical
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Geometric statements used to assemble Theorem B. A definition of a
proposition is a proof obligation. Theorems below it identify the implications
already checked. Indices are the LaTeX labels in the manuscript. -/
open Set MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace AFPart2.Geometry
variable {k : ℕ}
abbrev Sph (k : ℕ) := Dir (k+2) → ℝ

def linearOn (μ : Area (k+2)) (f : Sph k) : Prop :=
  ∃ s : Space (k+2), Set.EqOn f (linearFn s) (supp μ)

def blockSum (C : Refs k) (χ : MaxBlock C → Virtual (k+2)) : Virtual (k+2) :=
  ∑ a, χ a

def exactExpression (C : Refs k) (r : Sph k) : Prop :=
  ∃ (s : Space (k+2)) (χ : MaxBlock C → Sph k),
    (∀ a, Degenerate C a (χ a)) ∧ ∀ u, r u = linearFn s u + ∑ a, χ a u

def allBlocksPoly (C : Refs k) : Prop := ∀ (a : MaxBlock C) i, i ∈ a.val → isPoly (C i)

def sameBlocks (C D : Refs k) : Prop :=
  (∀ a : MaxBlock C, ∃ b : MaxBlock D, b.val = a.val) ∧
  (∀ b : MaxBlock D, ∃ a : MaxBlock C, a.val = b.val) ∧
  (∀ (a : MaxBlock C) i, i ∈ a.val → C i = D i)

def refsTendsto (Cs : ℕ → Refs k) (C : Refs k) : Prop :=
  ∀ i, Tendsto (fun j => Metric.hausdorffDist ((Cs j i).carrier) ((C i).carrier)) atTop (𝓝 0)

def l1 (μ : Area (k+2)) (f : Sph k) : ℝ :=
  ∫ u, |f u| ∂(μ : Measure (Dir (k+2)))

/-- prop:fixedblocks -/
def FixedBlocks (C : Refs k) (μ : Area (k+2)) : Prop :=
  allBlocksPoly C → ∀ f, AFPart2.inRadical (form C) f → represented C μ (eval f)

/-- Data jointly produced in lem:approximate-original. -/
structure Approximation (C : Refs k) (f : Virtual (k+2)) where
  Cs : ℕ → Refs k
  μs : ℕ → Area (k+2)
  r : ℕ → Sph k
  polytopes : ∀ j i, isPoly (Cs j i)
  same : ∀ j, sameBlocks C (Cs j)
  convergence : refsTendsto Cs C
  area : ∀ j, IsArea (Cs j) (ball _) (μs j)
  expressions : ∀ j, exactExpression C (r j)
  error : Tendsto (fun j => l1 (μs j) (eval f - r j)) atTop (𝓝 0)

/-- lem:approximate-original -/
def ApproximateOriginal (C : Refs k) : Prop := allBlocksPoly C →
  ∀ f, AFPart2.inRadical (form C) f → Nonempty (Approximation C f)

/-- lem:compact-representations. It allows nonpolytopal approximating
collections outside the fixed blocks, as in the compactness argument. -/
def CompactRepresentations (C : Refs k) (μ : Area (k+2)) : Prop :=
  allBlocksPoly C → ∀ (f : Virtual (k+2)) (Cs : ℕ → Refs k)
    (μs : ℕ → Area (k+2)) (r : ℕ → Sph k), refsTendsto Cs C →
    (∀ j, sameBlocks C (Cs j)) → (∀ j, IsArea (Cs j) (ball _) (μs j)) →
    (∀ j, exactExpression C (r j)) →
    Tendsto (fun j => l1 (μs j) (eval f - r j)) atTop (𝓝 0) → represented C μ (eval f)

theorem fixedBlocks_of_approximation_and_compactness {C : Refs k} {μ : Area (k+2)}
    (approximate : ApproximateOriginal C) (compact : CompactRepresentations C μ) :
    FixedBlocks C μ := by
  intro hp f hf
  obtain ⟨A⟩ := approximate hp f hf
  exact compact hp f A.Cs A.μs A.r A.convergence A.same A.area A.expressions A.error

/-- Intrinsic measures are recorded on the ambient unit sphere, carried by the
subsphere in E. Their defining tests are all convex bodies contained in E. -/
def IsIntrinsicArea (C : Refs k) (a : Finset (Fin k)) (E : Submodule ℝ (Space (k+2)))
    (μ : Area (k+2)) : Prop :=
  (∀ u ∈ supp μ, (u : Space (k+2)) ∈ E) ∧
  ∀ K : Body (k+2), K.carrier ⊆ (E : Set _) →
    (∫ u, supportFn K u ∂(μ : Measure (Dir (k+2)))) =
      (Module.finrank ℝ E : ℝ) * intrinsicFor C a E K

def admissibleBlock (C D : Refs k) (a : MaxBlock C) : Prop :=
  ∃ A : Body (k+2), A.carrier ⊆ (blockSpace C a.val : Set _) ∧
    direction A = blockSpace C a.val ∧ (∀ i ∈ a.val, D i = A) ∧
    ∃ μ ν : Area (k+2), IsIntrinsicArea C a.val (blockSpace C a.val) μ ∧
      IsIntrinsicArea D a.val (blockSpace C a.val) ν ∧ supp ν ⊆ supp μ

def outsideFixed (C D : Refs k) : Prop :=
  ∀ i, (∀ a : MaxBlock C, i ∉ a.val) → D i = C i

def fullReplacement (C D : Refs k) : Prop :=
  outsideFixed C D ∧ ∀ a, admissibleBlock C D a

def anyReplacement (C D : Refs k) : Prop := outsideFixed C D ∧
  ∀ a : MaxBlock C, admissibleBlock C D a ∨ ∀ i ∈ a.val, D i = C i

def polyReplacement (C D : Refs k) : Prop := fullReplacement C D ∧
  ∀ (a : MaxBlock C) i, i ∈ a.val → isPoly (D i)

/-- lem:critical-polytope-replacement -/
def CriticalPolytopeReplacement (C : Refs k) : Prop :=
  ∀ f : Virtual (k+2), (∀ D, fullReplacement C D → AFPart2.inRadical (form D) f) →
    ∀ D, polyReplacement C D → ∀ μ, IsArea D (ball _) μ → linearOn μ (eval f)

/-- lem:critical-measure-approximation -/
def CriticalMeasureApproximation (C : Refs k) (μ : Area (k+2)) : Prop :=
  ∃ (Ds : ℕ → Refs k) (ν : ℕ → Area (k+2)), (∀ j, polyReplacement C (Ds j)) ∧
    (∀ j, IsArea (Ds j) (ball _) (ν j)) ∧ Tendsto ν atTop (𝓝 μ)

/-- lem:limit-linearity -/
def LimitLinearity (C : Refs k) (μ : Area (k+2)) : Prop :=
  ∀ (f : Virtual (k+2)) (Ds : ℕ → Refs k) (ν : ℕ → Area (k+2)),
    (∀ j, polyReplacement C (Ds j)) → (∀ j, IsArea (Ds j) (ball _) (ν j)) →
    Tendsto ν atTop (𝓝 μ) → (∀ j, linearOn (ν j) (eval f)) → linearOn μ (eval f)

/-- prop:sim -/
def SimultaneousCorrection (C : Refs k) : Prop :=
  ∀ f : Virtual (k+2), AFPart2.inRadical (form C) f →
    ∃ χ : MaxBlock C → Virtual (k+2), (∀ a, Degenerate C a (eval (χ a))) ∧
      ∀ D, anyReplacement C D → AFPart2.inRadical (form D) (f - blockSum C χ)

theorem fullReplacement_any {C D : Refs k} (h : fullReplacement C D) : anyReplacement C D :=
  ⟨h.1, fun a => Or.inl (h.2 a)⟩

theorem kernel_representation_of_sectionSix {C : Refs k} {μ : Area (k+2)}
    (poly : CriticalPolytopeReplacement C) (approx : CriticalMeasureApproximation C μ)
    (limit : LimitLinearity C μ) (simultaneous : SimultaneousCorrection C)
    (f : Virtual (k+2)) (hf : AFPart2.inRadical (form C) f) :
    represented C μ (eval f) := by
  classical
  obtain ⟨χ, hχ, hcorr⟩ := simultaneous f hf
  let g := f - blockSum C χ
  obtain ⟨Ds, ν, hD, hν, hlim⟩ := approx
  have hlin : ∀ j, linearOn (ν j) (eval g) := fun j =>
    poly g (fun D h => hcorr D (fullReplacement_any h)) (Ds j) (hD j) (ν j) (hν j)
  obtain ⟨s, hs⟩ := limit g Ds ν hD hν hlim hlin
  refine ⟨s, fun a => eval (χ a), hχ, ?_⟩
  intro u hu
  have he := hs hu
  simpa [g, blockSum, sub_eq_iff_eq_add, Finset.sum_apply] using he

/-- Part I inputs used at the final assembly. The first two entries are the
nonnegativity and primitive forms of AF. The last three express translation
invariance, the block projection formula and maximal support. -/
structure Background (C : Refs k) (μ : Area (k+2)) : Prop where
  nonneg : ∀ K, 0 ≤ mv C K K
  primitive : ∀ L, 0 < mv C L L → AFPart2.primitiveNonpos (form C) (atom L)
  symmetric : ∀ f g, form C f g = form C g f
  translation : ∀ s, ∃ t : Virtual (k+2), eval t = linearFn s ∧ AFPart2.inRadical (form C) t
  block : ∀ a h, Degenerate C a h →
    ∃ v : Virtual (k+2), eval v = h ∧ AFPart2.inRadical (form C) v
  support : ∀ v : Virtual (k+2), (∀ u ∈ supp μ, eval v u = 0) → AFPart2.inRadical (form C) v

theorem radical_of_represented {C : Refs k} {μ : Area (k+2)} (bg : Background C μ)
    {f : Virtual (k+2)} (h : represented C μ (eval f)) : AFPart2.inRadical (form C) f := by
  classical
  obtain ⟨s, χ, hχ, hr⟩ := h
  choose v hev hv using fun a => bg.block a (χ a) (hχ a)
  obtain ⟨t, het, ht⟩ := bg.translation s
  have h0 : AFPart2.inRadical (form C) (f - (t + ∑ a, v a)) := by
    apply bg.support
    intro u hu
    simp [het, hev, Finset.sum_apply, hr u hu]
  intro z
  have hx := h0 z
  simpa [Finset.sum_apply, LinearMap.sum_apply, ht z, show ∀ a, form C (v a) z = 0 from fun a => hv a z] using hx

/-- Checked reduction of both clauses of the concrete Theorem B. The four
Section 6 arguments are visible hypotheses until their geometric proofs exist. -/
theorem theoremB_of_partII
    (bg : ∀ k (C : Refs k), centeredRefs C → Critical C → ∀ μ, IsArea C (ball _) μ → Background C μ)
    (inputs : ∀ k (C : Refs k), centeredRefs C → Critical C → ∀ μ, IsArea C (ball _) μ →
      CriticalPolytopeReplacement C ∧ CriticalMeasureApproximation C μ ∧
      LimitLinearity C μ ∧ SimultaneousCorrection C) : TheoremB := by
  intro k C hz hc μ hμ K L hKL
  obtain ⟨p, a, l, s⟩ := inputs k C hz hc μ hμ
  have h := bg k C hz hc μ hμ
  have hk : 0 < form C (atom K) (atom L) := by simpa using hKL
  have hl : 0 ≤ form C (atom L) (atom L) := by simpa using h.nonneg L
  have hi := AFPart2.af_eq_iff_exists_radical (form C) h.symmetric hk hl
    (fun hp => h.primitive L (by simpa using hp))
  simp only [form_atom] at hi
  constructor
  · refine hi.trans ⟨?_, ?_⟩
    · rintro ⟨t, ht, hker⟩
      exact ⟨t, ht, kernel_representation_of_sectionSix p a l s _ hker⟩
    · rintro ⟨t, ht, hrep⟩
      exact ⟨t, ht, radical_of_represented h hrep⟩
  · intro t _ hr
    simpa using AFPart2.ratio_of_inRadical (form C) hk (radical_of_represented h hr)

end AFPart2.Geometry
