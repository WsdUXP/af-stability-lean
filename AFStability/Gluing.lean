import AFPart2.Compact
import AFPart2.Geometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Abel

/-! The two trace measures and the three-corner argument in the stability paper, §2.
The geometric inputs are isolated from the estimates on actual sphere measures. -/

open AFPart2 AFPart2.Geometry MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
noncomputable section

namespace AFStability.Gluing
variable {n : ℕ}

abbrev Fn (n : ℕ) := C(Dir n, ℝ)

def lin (n : ℕ) : Space n →ₗ[ℝ] Fn n where
  toFun s := ⟨linearFn s, continuous_const.inner continuous_subtype_val⟩
  map_add' s t := by ext u; simp [linearFn, inner_add_left]
  map_smul' t s := by ext u; simp [linearFn, real_inner_smul_left]

private theorem absInt (μ : Area n) (f : Fn n) :
    Integrable (fun u => |f u|) (μ : Measure (Dir n)) :=
  f.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem l1_add (μ : Area n) (f g : Fn n) :
    absIntegral μ (f + g) ≤ absIntegral μ f + absIntegral μ g := by
  unfold absIntegral
  rw [← integral_add (absInt μ f) (absInt μ g)]
  exact integral_mono (absInt μ (f+g)) ((absInt μ f).add (absInt μ g))
    (fun u => abs_add_le (f u) (g u))

theorem l1_neg (μ : Area n) (f : Fn n) : absIntegral μ (-f) = absIntegral μ f := by
  simp [absIntegral]

theorem l1_sub (μ : Area n) (f g : Fn n) :
    absIntegral μ (f-g) ≤ absIntegral μ f + absIntegral μ g := by
  simpa only [sub_eq_add_neg, l1_neg] using l1_add μ f (-g)

theorem l1_sub_comm (μ : Area n) (f g : Fn n) :
    absIntegral μ (f-g) = absIntegral μ (g-f) := by
  rw [← l1_neg μ (f-g), neg_sub]

theorem l1_triangle (μ : Area n) (f g h : Fn n) :
    absIntegral μ (f-h) ≤ absIntegral μ (f-g) + absIntegral μ (g-h) := by
  simpa only [sub_add_sub_cancel] using l1_add μ (f-g) (g-h)

theorem l1_add_measure (μ ν : Area n) (f : Fn n) :
    absIntegral (μ+ν) f = absIntegral μ f + absIntegral ν f := by
  unfold absIntegral
  rw [FiniteMeasure.toMeasure_add, integral_add_measure (absInt μ f) (absInt ν f)]

theorem l1_sum {ι : Type*} (μ : Area n) (s : Finset ι) (f : ι → Fn n) :
    absIntegral μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, absIntegral μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absIntegral]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (l1_add μ _ _).trans (add_le_add (le_refl _) ih)

/-- The projection formula puts the trace measure for block E on its orthogonal sphere. -/
def orthogonalSupport (E : Submodule ℝ (Space n)) (μ : Area n) : Prop :=
  ∀ u ∈ supp μ, (u : Space n) ∈ Eᗮ

theorem l1_congr_support (μ : Area n) {f g : Fn n} (h : ∀ u ∈ supp μ, f u = g u) :
    absIntegral μ f = absIntegral μ g := by
  apply integral_congr_ae
  filter_upwards [(μ : Measure (Dir n)).support_mem_ae] with u hu
  exact congrArg abs (h u hu)

theorem lin_vanishes {E : Submodule ℝ (Space n)} {μ : Area n} (hμ : orthogonalSupport E μ)
    {s : Space n} (hs : s ∈ E) (u : Dir n) (hu : u ∈ supp μ) : (lin n s) u = 0 :=
  (E.mem_orthogonal (u : Space n)).mp (hμ u hu) s hs

/-- Linear coercivity on the orthogonal sphere. One constant works for every
source measure near ν₀ whose support is still in Eᗮ. -/
theorem linearControl (E : Submodule ℝ (Space n)) (μ ν₀ : Area n)
    (hspan : Submodule.span ℝ (Subtype.val '' supp ν₀) = Eᗮ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ν in 𝓝 ν₀, orthogonalSupport E ν →
      ∀ s : Space n, ∃ t ∈ E, absIntegral μ (lin n s - lin n t) ≤ K * absIntegral ν (lin n s) := by
  let L := (lin n).comp Eᗮ.subtype
  let V := L.range
  have faithful (w : V) (hw : ∀ u ∈ (ν₀ : Measure (Dir n)).support, (w : Fn n) u = 0) : w = 0 := by
    obtain ⟨v,hv⟩ := w.property
    have ker : Submodule.span ℝ (Subtype.val '' supp ν₀) ≤ (innerSL ℝ (v : Space n)).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro x ⟨u,hu,rfl⟩
      change (L v) u = 0
      rw [hv]
      exact hw u hu
    rw [hspan] at ker
    have hz : (v : Space n) = 0 := inner_self_eq_zero.mp (ker v.property)
    apply Subtype.ext
    rw [← hv, show v = 0 by exact Subtype.ext hz, map_zero]
    rfl
  obtain ⟨c,hc,hl⟩ := uniform_absIntegral_lower V ν₀ faithful
  let m := ∫ _ : Dir n, (1 : ℝ) ∂(μ : Measure (Dir n))
  have hm : 0 ≤ m := integral_nonneg (fun _ => zero_le_one)
  refine ⟨m / c, div_nonneg hm hc.le, ?_⟩
  filter_upwards [hl] with ν hν horth s
  obtain ⟨t,ht,y,hy,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := E) s
  refine ⟨t,ht,?_⟩
  rw [map_add, add_sub_cancel_left]
  have hsame : absIntegral ν (lin n t + lin n y) = absIntegral ν (lin n y) := by
    apply l1_congr_support
    intro u hu
    simp [lin_vanishes horth ht u hu]
  rw [hsame]
  let w := L.rangeRestrict (⟨y,hy⟩ : Eᗮ)
  have hlo : c * ‖lin n y‖ ≤ absIntegral ν (lin n y) := hν w
  have hup := absIntegral_sub_le μ (lin n y) 0
  simp only [absIntegral, ContinuousMap.zero_apply, abs_zero, integral_zero, sub_zero] at hup
  calc
    absIntegral μ (lin n y) ≤ m * ‖lin n y‖ := by simpa [absIntegral,mul_comm,m] using hup
    _ ≤ (m / c) * absIntegral ν (lin n y) := by
      calc
        m * ‖lin n y‖ = (m/c) * (c * ‖lin n y‖) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (div_nonneg hm hc.le)

/-- Quantified comparison of traces, with the correcting vector in block E. -/
def TraceComparison (E : Submodule ℝ (Space n)) (μ ν : Area n)
    (W : Submodule ℝ (Fn n)) (K : ℝ) : Prop :=
  ∀ w ∈ W, ∃ t ∈ E, absIntegral μ (w-lin n t) ≤ K * absIntegral ν w

/-- Lemma 2.2. The correction supplied by intrinsic duality on each unchanged
block is first absorbed into the linear part. The projection formula compares
the two measures on each remaining block component. -/
theorem traceCompare {ι : Type*} [Fintype ι] (E : Submodule ℝ (Space n)) (μ ν : Area n)
    (W : Submodule ℝ (Fn n)) (B : ι → Submodule ℝ (Fn n)) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (decompose : ∀ w ∈ W, ∃ (s : Space n) (χ : ι → Fn n),
      w = lin n s + ∑ i, χ i ∧ ∀ i, χ i ∈ B i)
    (duality : ∀ w ∈ W, ∀ (s : Space n) (χ : ι → Fn n),
      w = lin n s + ∑ i, χ i → (∀ i, χ i ∈ B i) → ∀ i, ∃ v : Space n,
        lin n v ∈ B i ∧ absIntegral ν (χ i - lin n v) ≤ absIntegral ν w)
    (factors : ∀ i, ∀ z ∈ B i, absIntegral μ z ≤ p * absIntegral ν z)
    (linear : ∀ s : Space n, ∃ t ∈ E, absIntegral μ (lin n s - lin n t) ≤ q * absIntegral ν (lin n s)) :
    TraceComparison E μ ν W (p * Fintype.card ι + q * (1 + Fintype.card ι)) := by
  classical
  intro w hw
  obtain ⟨s,χ,he,hχ⟩ := decompose w hw
  choose v hv herr using duality w hw s χ he hχ
  let e (i : ι) := χ i - lin n (v i)
  let r := ∑ i, e i
  let x := s + ∑ i, v i
  have hd : w = lin n x + r := by
    rw [he]
    simp only [x,r,e,map_add,map_sum,Finset.sum_sub_distrib]
    abel
  have hν : absIntegral ν r ≤ Fintype.card ι * absIntegral ν w := by
    apply (l1_sum ν Finset.univ e).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => herr i)
  have hμ : absIntegral μ r ≤ p * Fintype.card ι * absIntegral ν w := by
    apply (l1_sum μ Finset.univ e).trans
    have hb (i : ι) := (factors i (e i) ((B i).sub_mem (hχ i) (hv i))).trans
      (mul_le_mul_of_nonneg_left (herr i) hp)
    calc
      _ ≤ ∑ _ : ι, p * absIntegral ν w := Finset.sum_le_sum (fun i _ => hb i)
      _ = _ := by simp; ring
  obtain ⟨t,ht,hlin⟩ := linear x
  have hx : absIntegral ν (lin n x) ≤ (1+Fintype.card ι) * absIntegral ν w := by
    have h := l1_sub ν w r
    rw [show w - r = lin n x by rw [hd]; abel] at h
    linarith
  refine ⟨t,ht,?_⟩
  have ht' := l1_add μ r (lin n x-lin n t)
  rw [show r + (lin n x - lin n t) = w - lin n t by rw [hd]; abel] at ht'
  have := mul_le_mul_of_nonneg_left hx hq
  nlinarith
end AFStability.Gluing
