import AFPart2.SectionFour
import AFPart2.SupportOperations
import AFPart2.Symmetry
import Mathlib.Analysis.LocallyConvex.Bounded

/-! # Absolute values of differences of support functions

We construct the positive and negative parts as genuine virtual bodies. With
mixed-area locality for disjoint positive parts, this gives the self-energy
identity needed in both Sections 4 and 5. -/

noncomputable section
namespace AFPart2.Geometry
open Set MeasureTheory Filter
open scoped BigOperators

/-- Closed convex hull of two compact convex bodies. -/
def hullOfTwo {n : ℕ} (K L : Body n) : Body n where
  carrier := closure (convexHull ℝ (K.carrier ∪ L.carrier))
  nonempty' := K.nonempty.mono (fun _ hx => subset_closure (subset_convexHull ℝ _ (Or.inl hx)))
  isCompact' := (isBounded_convexHull.mpr (K.isBounded.union L.isBounded)).isCompact_closure
  convex' := (convex_convexHull ℝ _).closure

/-- Taking the hull realizes the maximum, pointwise in every direction. -/
theorem supportFn_hullOfTwo {n : ℕ} (K L : Body n) (u : Dir n) :
    supportFn (hullOfTwo K L) u = max (supportFn K u) (supportFn L u) := by
  let m := max (supportFn K u) (supportFn L u)
  let H : Set (Space n) := {x | inner ℝ x (u : Space n) ≤ m}
  have hH : IsClosed H := isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hc : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change inner ℝ x (u : Space n) ≤ m at hx
    change inner ℝ y (u : Space n) ≤ m at hy
    change inner ℝ (a • x + b • y) (u : Space n) ≤ m
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      _ ≤ a*m + b*m := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = m := by rw [← add_mul, hab, one_mul]
  have hh : (hullOfTwo K L).carrier ⊆ H := by
    apply closure_minimal _ hH
    apply convexHull_min _ hc
    rintro x (hx | hx)
    · exact (inner_le_supportFn K u hx).trans (le_max_left _ _)
    · exact (inner_le_supportFn L u hx).trans (le_max_right _ _)
  obtain ⟨z, hz, he⟩ := exists_supportPoint (hullOfTwo K L) u
  have left : K.carrier ⊆ (hullOfTwo K L).carrier := fun _ hx =>
    subset_closure (subset_convexHull ℝ _ (Or.inl hx))
  have right : L.carrier ⊆ (hullOfTwo K L).carrier := fun _ hx =>
    subset_closure (subset_convexHull ℝ _ (Or.inr hx))
  refine le_antisymm (he ▸ hh hz) (max_le ?_ ?_)
  · obtain ⟨x, hx, h⟩ := exists_supportPoint K u
    exact h ▸ inner_le_supportFn _ u (left hx)
  · obtain ⟨y, hy, h⟩ := exists_supportPoint L u
    exact h ▸ inner_le_supportFn _ u (right hy)

/-- A finite formal real combination evaluates to an ordinary difference of
two genuine support functions. This equality is on the entire sphere. -/
theorem eval_is_difference {n : ℕ} (f : Virtual n) :
    ∃ K L : Body n, eval f = supportFn K - supportFn L := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨K,L,hf⟩ := hf
    obtain ⟨M,N,hg⟩ := hg
    exact ⟨K+M, L+N, by simp only [map_add, hf, hg, supportFn_add]; abel⟩
  | single K t =>
    have hsingle : Finsupp.single K t = t • atom K := by simp [atom]
    rw [hsingle, map_smul, eval_atom]
    rcases le_total 0 t with ht | ht
    · exact ⟨t • K, 0, by simp [supportFn_pos_smul ht, supportFn_zero]⟩
    · exact ⟨0, (-t) • K, by simp [supportFn_zero, supportFn_pos_smul (neg_nonneg.mpr ht)]⟩

/-- A joint construction of the positive and negative parts of every virtual
support function; the same two bodies work in every direction. -/
theorem virtual_parts {n : ℕ} (f : Virtual n) :
    ∃ p m : Virtual n, (∀ u, eval p u = max (eval f u) 0) ∧
      (∀ u, eval m u = max (-eval f u) 0) := by
  obtain ⟨K,L,hKL⟩ := eval_is_difference f
  refine ⟨atom (hullOfTwo K L) - atom L, atom (hullOfTwo K L) - atom K, ?_, ?_⟩
  all_goals
    intro u
    simp only [map_sub, Pi.sub_apply, eval_atom, supportFn_hullOfTwo, hKL]
    rcases le_total (supportFn K u) (supportFn L u) with h | h <;>
      simp [h, sub_nonpos.mpr, sub_nonneg.mpr, neg_sub]

/-- Locality input in the form used by the paper. For a nonnegative pair
with disjoint nonzero sets, locality gives zero mixed pairing. -/
def DisjointLocality {k : ℕ} (C : Refs k) : Prop :=
  ∀ p m : Virtual (k+2), (∀ u, 0 ≤ eval p u) → (∀ u, 0 ≤ eval m u) →
    (∀ u, eval p u = 0 ∨ eval m u = 0) → form C p m = 0

/-- Equation `eq:absolute-value`, using locality and the mixed-area integral
identity. For each `f`, an actual virtual representative of its absolute value
has the same self-pairing. -/
theorem virtual_abs_self {k : ℕ} (C : Refs k) (hlocal : DisjointLocality C)
    (desc : ∀ z : Virtual (k+2), eval z = 0 → AFPart2.inRadical (form C) z)
    (f : Virtual (k+2)) : ∃ b : Virtual (k+2),
      (∀ u, eval b u = |eval f u|) ∧ form C b b = form C f f := by
  obtain ⟨p,m,hp,hm⟩ := virtual_parts f
  have hpm : form C p m = 0 := by
    apply hlocal _ _ (fun u => hp u ▸ le_max_right _ _) (fun u => hm u ▸ le_max_right _ _)
    intro u
    rcases le_total (eval f u) 0 with h | h
    · exact Or.inl (by rw [hp, max_eq_right h])
    · exact Or.inr (by rw [hm, max_eq_right (neg_nonpos.mpr h)])
  have he : eval (f - (p-m)) = 0 := by
    ext u
    simp only [map_sub, Pi.sub_apply, hp, hm, Pi.zero_apply]
    rcases le_total (eval f u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hrad := desc _ he
  have hpair (q : Virtual (k+2)) : form C f q = form C (p-m) q := by
    exact sub_eq_zero.mp (by simpa using hrad q)
  refine ⟨p+m, ?_, ?_⟩
  · intro u
    simp only [map_add, Pi.add_apply, hp, hm]
    rcases le_total (eval f u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [hpair f, form_symm C (p-m) f, hpair (p-m)]
    simp [hpm, form_symm C m p]

/-- The absolute-value interpolation input of Section 4 follows from locality
and matching on the support of the mixed measure of the auxiliary polytope. -/
theorem abs_interpolation_from_locality {k : ℕ} (C : Refs k) (R : Body (k+2))
    (μR : Area (k+2)) (μ : TestBody (k+2) → Area (k+2))
    (hR : IsArea C R μR) (hμ : ∀ X, IsArea C X.val (μ X))
    (hlocal : DisjointLocality C)
    (desc : ∀ z : Virtual (k+2), eval z = 0 → AFPart2.inRadical (form C) z)
    (e : Virtual (k+2)) (he : ∀ u ∈ supp μR, eval e u = 0) :
    ∃ v, form C v (atom R) = 0 ∧ form C v v = form C e e ∧
      ∀ i, areaError μ e i = (k+2 : ℕ) * form C v (atom i.val) := by
  obtain ⟨v, hv, hE⟩ := virtual_abs_self C hlocal desc e
  refine ⟨v, ?_, hE, ?_⟩
  · have hi := virtual_area_representation C R μR hR v
    have hz : (∫ u, eval v u ∂(μR : Measure (Dir (k+2)))) = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [ae_mem_supp μR] with u hu; simp [hv, he u hu])
    rw [hz] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (by positivity)
  · intro i
    simpa [areaError, hv] using virtual_area_representation C _ (μ i) (hμ i) v

end AFPart2.Geometry
