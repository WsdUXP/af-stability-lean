import AFPart2.BlockVirtual
import AFStability.GraphVirtual
import AFStability.Gluing
import AFStability.NormalizationAlgebra

/-! Binding the path estimate to the actual mixed area trace on a finite
collection of charts. The face geometry and equatorial term are the inputs. -/
noncomputable section
open Set MeasureTheory Topology
open scoped BigOperators
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Graph
variable {n : ℕ}

structure ChartConstants where
  vertices : ℕ
  radius : ℝ
  weight : ℝ
  mass : ℝ
  total : ℝ
  energy : ℝ
  equator : ℝ
  radius_nonneg : 0 ≤ radius
  weight_pos : 0 < weight
  mass_nonneg : 0 ≤ mass
  total_nonneg : 0 ≤ total
  energy_nonneg : 0 ≤ energy
  equator_nonneg : 0 ≤ equator

def ChartConstants.pointwise (k : ChartConstants) : ℝ :=
  (k.vertices+1 : ℝ) * Real.sqrt (2*k.radius+1) / Real.sqrt k.weight * Real.sqrt 2

def ChartConstants.bound (k : ChartConstants) : ℝ :=
  k.equator + (k.mass*k.pointwise)*Real.sqrt k.total*Real.sqrt k.energy

theorem ChartConstants.pointwise_nonneg (k : ChartConstants) : 0 ≤ k.pointwise := by
  unfold pointwise
  positivity

theorem ChartConstants.bound_nonneg (k : ChartConstants) : 0 ≤ k.bound := by
  unfold bound
  exact add_nonneg k.equator_nonneg (by apply mul_nonneg _ (Real.sqrt_nonneg _); apply mul_nonneg _ (Real.sqrt_nonneg _); exact mul_nonneg k.mass_nonneg k.pointwise_nonneg)

/-- A realization of the measured positive-face charts for one zero-trace
virtual body. The edge assumptions concern integrals of the actual homogeneous
restriction, not bounds on its values. -/
structure MeasuredCharts (k : ChartConstants) (E : Submodule ℝ (Space n)) (μ : Area n)
    (z : Virtual n) (δ : ℝ) where
  atoms : Finset (Dir n)
  intrinsic : ∀ u ∈ atoms, (u : Space n) ∈ E
  weight : atoms → ℝ
  energy : atoms → ℝ
  nonneg_weight : ∀ a, 0 ≤ weight a
  nonneg_energy : ∀ a, 0 ≤ energy a
  total_mass : ∑ a, weight a ≤ k.total
  chart_energy : ∑ a, weight a * energy a ≤ k.energy * δ
  part : atoms → Area n
  equatorial : Area n
  decompose : μ = equatorial + ∑ a, part a
  equator_support : ∀ᵐ u : Dir n ∂(equatorial : Measure (Dir n)), (u : Space n) ∈ Eᗮ
  equator_bound : absIntegral equatorial (virtualTrace n z) ≤ k.equator * Real.sqrt δ
  chart_mass : ∀ a, (part a : Measure (Dir n)).real univ ≤ k.mass * weight a
  size : atoms → ℕ
  size_le : ∀ a, size a ≤ k.vertices
  graph : ∀ a, SimpleGraph (Fin (size a))
  connected : ∀ a, (graph a).Connected
  anchor : ∀ a, Fin (size a)
  vertex : ∀ a, Fin (size a) → Space n
  radius_bound : ∀ a j, ‖vertex a j‖ ≤ k.radius
  edge : ∀ a {i j}, (graph a).Adj i j →
    k.weight*(chordEdge z (a.val : Space n) (vertex a i) (vertex a j)).energy ≤ energy a
  location : ∀ a, ∀ᵐ u : Dir n ∂(part a : Measure _),
    ∃ (j : Fin (size a)) (x : Space n), x ∈ Eᗮ ∧
      Real.sqrt (1+‖x‖^2) • u.val = (a.val : Space n) + x ∧
      k.weight*(chordEdge z (a.val : Space n) (vertex a j) x).energy ≤ energy a

private theorem absIntegral_sum {ι : Type*} [Fintype ι] (ν : ι → Area n) (f : C(Dir n,ℝ)) :
    absIntegral (∑ i, ν i) f = ∑ i, absIntegral (ν i) f := by
  rw [absIntegral,FiniteMeasure.toMeasure_sum,integral_finset_sum_measure]
  · rfl
  intro i _
  exact f.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The chart/energy and mass decomposition yields an *actual intrinsic
virtual polytope* with the zero-trace estimate (30). -/
theorem MeasuredCharts.estimate {k : ChartConstants} {E : Submodule ℝ (Space n)} {μ : Area n}
    {z : Virtual n} {δ : ℝ} (H : MeasuredCharts k E μ z δ) (hδ : 0 ≤ δ) :
    ∃ χ ∈ blockVirtual E, absIntegral μ (virtualTrace n (z-χ)) ≤ k.bound * Real.sqrt δ := by
  classical
  let values (u : Dir n) : ℝ := if h : u ∈ H.atoms then
    homogeneousEval z (u.val + H.vertex ⟨u,h⟩ (H.anchor ⟨u,h⟩)) else 0
  obtain ⟨χ,hχ,hconst,heq⟩ := intrinsic_chart_interpolation E H.atoms H.intrinsic values
  have off (a : H.atoms) : ∀ᵐ u : Dir n ∂(H.part a : Measure _),
      |eval (z-χ) u| ≤ k.pointwise * Real.sqrt (H.energy a) := by
    filter_upwards [H.location a] with u hu
    obtain ⟨j,x,hx,hcoord,htail⟩ := hu
    let d := homogeneousEval z ((a.val : Space n)+x) - values a.val
    let A := (k.vertices+1 : ℝ)*Real.sqrt (2*k.radius+1)*Real.sqrt (H.energy a/k.weight)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hgraph := virtual_chart_poincare (H.connected a) z (a.val : Space n) (H.vertex a)
      (H.anchor a) j x k.radius_nonneg k.weight_pos (H.radius_bound a) (H.edge a) htail
    have hsize : (Fintype.card (Fin (H.size a)) : ℝ) ≤ k.vertices := by exact_mod_cast (by simpa using H.size_le a : Fintype.card (Fin (H.size a)) ≤ k.vertices)
    have hd : |d| ≤ A*Real.sqrt (1+‖x‖) := by
      dsimp [d,values]
      rw [if_pos a.property]
      apply hgraph.trans
      dsimp [A]
      calc
        _ ≤ (k.vertices+1 : ℝ)*Real.sqrt (2*k.radius+1)*Real.sqrt (1+‖x‖)*Real.sqrt (H.energy a/k.weight) := by gcongr
        _ = _ := by ring
    let c := Real.sqrt (1+‖x‖^2)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hz' : c * eval z u = homogeneousEval z ((a.val : Space n)+x) := by
      rw [← hcoord,homogeneousEval_smul z _ hc.le,homogeneousEval_dir]
    have hχ' : c * eval χ u = values a.val := by
      rw [← hconst a.val a.property x hx,← hcoord,homogeneousEval_smul χ _ hc.le,homogeneousEval_dir]
    have hv : eval (z-χ) u = d/c := by
      rw [eq_div_iff hc.ne']; simp only [map_sub,Pi.sub_apply]
      dsimp [d]; linarith
    rw [hv]
    refine (spherical_chart_bound hA hd).trans_eq ?_
    dsimp [A,ChartConstants.pointwise]
    rw [Real.sqrt_div (H.nonneg_energy a)]
    ring
  let f := virtualTrace n (z-χ)
  have he : absIntegral H.equatorial f = absIntegral H.equatorial (virtualTrace n z) := by
    apply integral_congr_ae
    filter_upwards [H.equator_support] with u hu
    have hz' := (homogeneousEval_dir χ u).symm.trans (heq u.val hu)
    simp [f,virtualTrace,hz']
  have hc := sum_chart_integrals (fun a => (H.part a : Measure _)) H.weight H.energy
    (fun _ u => eval (z-χ) u) k.pointwise_nonneg k.mass_nonneg H.nonneg_weight H.nonneg_energy
    H.chart_mass (fun a => integrable_eval (z-χ) (H.part a)) off
  have hc' : (∑ a, absIntegral (H.part a) f) ≤
      (k.mass*k.pointwise)*Real.sqrt k.total*(Real.sqrt k.energy*Real.sqrt δ) := by
    apply hc.trans
    rw [← Real.sqrt_mul k.energy_nonneg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt H.total_mass)
      (mul_nonneg k.mass_nonneg k.pointwise_nonneg)) (Real.sqrt_le_sqrt H.chart_energy)
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg k.mass_nonneg k.pointwise_nonneg) (Real.sqrt_nonneg _))
  refine ⟨χ,mem_blockVirtual_of_support χ (fun K hK => (hχ K hK).2),?_⟩
  change absIntegral μ f ≤ _
  rw [H.decompose,Gluing.l1_add_measure,absIntegral_sum,he]
  exact (add_le_add H.equator_bound hc').trans_eq (by unfold ChartConstants.bound; ring)
end AFStability.OneBlock
