import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimates on the affine charts of the critical graph

For an absolutely continuous edge trace the change of value is controlled by its
actual Dirichlet integral. We apply this on finite connected graphs and on a final
segment, which can be a portion of an unbounded ray. No lower bound on edge lengths
or individual atom masses occurs. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval
namespace AFStability.Graph

/-- The interval Poincaré estimate with the value fixed at the initial endpoint. -/
theorem edge_oscillation_sq {p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : AbsolutelyContinuousOnInterval p a b)
    (h2 : IntervalIntegrable (fun t => (deriv p t)^2) volume a b) :
    (p b - p a)^2 ≤ (b-a) * ∫ t in a..b, (deriv p t)^2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let d := b-a
  let c := p b-p a
  have hd : 0 < d := sub_pos.mpr hlt
  have hn := intervalIntegral.integral_nonneg (μ := volume) (a := a) (b := b)
    (f := fun t => d^2 * (deriv p t)^2 - (2*d*c) * deriv p t + c^2) hab
    (fun t _ => by nlinarith only [sq_nonneg (d * deriv p t - c)])
  rw [intervalIntegral.integral_add ((h2.const_mul _).sub (hp.intervalIntegrable_deriv.const_mul _))
    intervalIntegrable_const, intervalIntegral.integral_sub (h2.const_mul _) (hp.intervalIntegrable_deriv.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hp.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hn
  change 0 ≤ d^2 * (∫ t in a..b, (deriv p t)^2) - (2*d*c)*c + d*c^2 at hn
  change c^2 ≤ d * ∫ t in a..b, (deriv p t)^2
  by_contra! h
  nlinarith only [hn, mul_pos hd (sub_pos.mpr h)]

/-- A trace on an edge parametrized by arclength, oriented between two values. -/
structure EdgeTrace (start finish : ℝ) where
  length : ℝ
  nonneg : 0 ≤ length
  fn : ℝ → ℝ
  initial : fn 0 = start
  final : fn length = finish
  ac : AbsolutelyContinuousOnInterval fn 0 length
  finiteEnergy : IntervalIntegrable (fun t => (deriv fn t)^2) volume 0 length

/-- A Lipschitz chart restriction automatically meets both analytic conditions. -/
def EdgeTrace.ofLipschitz (p : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) {K : NNReal}
    (hp : LipschitzWith K p) : EdgeTrace (p 0) (p L) where
  length := L
  nonneg := hL
  fn := p
  initial := rfl
  final := rfl
  ac := hp.lipschitzOnWith.absolutelyContinuousOnInterval
  finiteEnergy := by
    apply (intervalIntegrable_const (c := (K : ℝ)^2)).mono_fun' ((measurable_deriv p).pow_const 2).aestronglyMeasurable
    filter_upwards with t
    have ht := norm_deriv_le_of_lipschitz (x₀ := t) hp
    rw [Real.norm_eq_abs] at ht
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (deriv p t))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg K.coe_nonneg (abs_nonneg (deriv p t))), sq_abs (deriv p t)]

def EdgeTrace.energy {x y : ℝ} (e : EdgeTrace x y) : ℝ :=
  ∫ t in (0:ℝ)..e.length, (deriv e.fn t)^2

theorem EdgeTrace.energy_nonneg {x y : ℝ} (e : EdgeTrace x y) : 0 ≤ e.energy :=
  intervalIntegral.integral_nonneg e.nonneg (fun _ _ => sq_nonneg _)

theorem EdgeTrace.oscillation {x y : ℝ} (e : EdgeTrace x y) :
    |y-x| ≤ Real.sqrt e.length * Real.sqrt e.energy := by
  have h := edge_oscillation_sq e.nonneg e.ac e.finiteEnergy
  rw [e.initial,e.final,sub_zero] at h
  rw [← Real.sqrt_mul e.nonneg]
  apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg e.nonneg e.energy_nonneg)).mpr
  simpa only [sq_abs] using h

/-- Arcwise oscillation telescopes along an actual walk. -/
theorem oscillation_along_walk {V : Type*} {G : SimpleGraph V} (p : V → ℝ) {K : ℝ}
    (edge : ∀ {i j}, G.Adj i j → |p j - p i| ≤ K) {u v : V} (w : G.Walk u v) :
    |p v - p u| ≤ w.length * K := by
  induction w with
  | nil => simp
  | @cons u v t huv w ih =>
    calc
      |p t - p u| ≤ |p t - p v| + |p v - p u| := abs_sub_le _ _ _
      _ ≤ (w.length : ℝ) * K + K := add_le_add ih (edge huv)
      _ = _ := by simp [Nat.cast_add]; ring

/-- Connectivity lets us select a simple path with fewer edges than vertices. -/
theorem oscillation_on_finite_graph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (connected : G.Connected) (p : V → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (edge : ∀ {i j}, G.Adj i j → |p j - p i| ≤ K) (u v : V) :
    |p v - p u| ≤ Fintype.card V * K := by
  obtain ⟨w,hw⟩ := connected.exists_isPath u v
  exact (oscillation_along_walk p edge w).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hw.length_lt.le) hK)

/-- Each weighted edge integral is dominated by the total Dirichlet integral. -/
theorem weighted_energy_le_total {ι : Type*} [Fintype ι] (m e : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (he : ∀ i, 0 ≤ e i) (i : ι) :
    m i * e i ≤ ∑ j, m j * e j :=
  Finset.single_le_sum (fun j _ => mul_nonneg (hm j) (he j)) (Finset.mem_univ i)

theorem EdgeTrace.oscillation_of_energy_bound {x y L q m : ℝ} (e : EdgeTrace x y)
    (hm : 0 < m) (hL : e.length ≤ L) (hq : m * e.energy ≤ q) :
    |y-x| ≤ Real.sqrt L * Real.sqrt (q/m) := by
  have he : e.energy ≤ q / m := (le_div_iff₀ hm).mpr (mul_comm m _ ▸ hq)
  exact e.oscillation.trans (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt he)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A path between finite vertices followed by an edge segment. `m` is a common
positive lower bound for edge weights. The segment may end in the interior of a ray. -/
theorem path_with_final_segment {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (p : V → ℝ) (base last : V) {value q m L : ℝ} (hm : 0 < m)
    (edges : ∀ {i j}, G.Adj i j → ∃ e : EdgeTrace (p i) (p j), e.length ≤ L ∧ m*e.energy ≤ q)
    (tail : EdgeTrace (p last) value) (tailLength : tail.length ≤ L) (tailEnergy : m*tail.energy ≤ q) :
    |value-p base| ≤ (Fintype.card V+1 : ℝ)*Real.sqrt L*Real.sqrt (q/m) := by
  have hv := oscillation_on_finite_graph hG p (mul_nonneg (Real.sqrt_nonneg L) (Real.sqrt_nonneg (q/m)))
    (fun h => by obtain ⟨e,hl,hq⟩ := edges h; exact e.oscillation_of_energy_bound hm hl hq) base last
  calc
    |value-p base| ≤ |value-p last| + |p last-p base| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add (tail.oscillation_of_energy_bound hm tailLength tailEnergy) hv).trans_eq (by ring)

/-- The uniform pointed Poincaré estimate on the affine chart: the finite
vertices lie within radius `R` and the last segment can extend to radius `r`. -/
theorem affine_chart_oscillation {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (p : V → ℝ) (base last : V) {value q m R r : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (edges : ∀ {i j}, G.Adj i j → ∃ e : EdgeTrace (p i) (p j), e.length ≤ 2*R ∧ m*e.energy ≤ q)
    (tail : EdgeTrace (p last) value) (ht : tail.length ≤ R+r) (he : m*tail.energy ≤ q) :
    |value-p base| ≤ (Fintype.card V+1 : ℝ)*Real.sqrt (2*R+1)*Real.sqrt (1+r)*Real.sqrt (q/m) := by
  have hL : 2*R ≤ (2*R+1)*(1+r) := by nlinarith [mul_nonneg hR hr]
  have tL : R+r ≤ (2*R+1)*(1+r) := by nlinarith [mul_nonneg hR hr]
  have h := path_with_final_segment hG p base last hm
    (fun hij => by obtain ⟨e,hl,hq⟩ := edges hij; exact ⟨e,hl.trans hL,hq⟩) tail (ht.trans tL) he
  rwa [Real.sqrt_mul (by linarith : 0 ≤ 2*R+1), ← mul_assoc] at h

/-- Division by the spherical-chart normalization absorbs the growth in radius. -/
theorem spherical_chart_bound {d A r : ℝ} (hA : 0 ≤ A)
    (hd : |d| ≤ A * Real.sqrt (1+r)) :
    |d / Real.sqrt (1+r^2)| ≤ A*Real.sqrt 2 := by
  have hden : 0 < Real.sqrt (1+r^2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hA)
  nlinarith only [sq_nonneg (r-1), sq_nonneg r]

/-- Cauchy–Schwarz with the same weights on mass and energy. Individual atoms
may approach zero, and the bound is independent of their number. -/
theorem weighted_sum_sqrt {ι : Type*} [Fintype ι] (w q : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i) :
    ∑ i, w i * Real.sqrt (q i) ≤ Real.sqrt (∑ i, w i) * Real.sqrt (∑ i, w i*q i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (q i))
  have hp i : Real.sqrt (w i)*(Real.sqrt (w i)*Real.sqrt (q i)) = w i*Real.sqrt (q i) := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw i)]
  simp only [hp,mul_pow,Real.sq_sqrt (hw _),Real.sq_sqrt (hq _)] at h
  have hw' : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hq' : 0 ≤ ∑ i, w i*q i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hq i)
  rw [← Real.sqrt_mul hw']
  exact (Real.le_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _))
    (mul_nonneg hw' hq')).mpr h

/-- Integrating and summing the chart bounds against their actual measures. -/
theorem sum_chart_integrals {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] (w q : ι → ℝ) (f : ι → X → ℝ)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (mass : ∀ i, (μ i).real univ ≤ M*w i) (integrable : ∀ i, Integrable (f i) (μ i))
    (bound : ∀ i, ∀ᵐ x ∂(μ i), |f i x| ≤ A*Real.sqrt (q i)) :
    (∑ i, ∫ x, |f i x| ∂(μ i)) ≤ (M*A)*Real.sqrt (∑ i, w i)*Real.sqrt (∑ i, w i*q i) := by
  have hi i : (∫ x, |f i x| ∂(μ i)) ≤ (M*A)*(w i*Real.sqrt (q i)) := by
    have h := integral_mono_ae (integrable i).abs (integrable_const (A*Real.sqrt (q i))) (bound i)
    rw [integral_const,smul_eq_mul] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (mass i) (mul_nonneg hA (Real.sqrt_nonneg _)))).trans_eq (by ring)
  calc
    _ ≤ ∑ i, (M*A)*(w i*Real.sqrt (q i)) := Finset.sum_le_sum fun i _ => hi i
    _ = (M*A)*(∑ i, w i*Real.sqrt (q i)) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (weighted_sum_sqrt w q hw hq) (mul_nonneg hM hA)).trans_eq (by ring)

end AFStability.Graph
