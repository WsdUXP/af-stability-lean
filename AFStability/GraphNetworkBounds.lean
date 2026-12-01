import AFStability.GraphIntegration
import AFStability.GraphVertexConnectivity

/-! The energies of actual chords across a bounded edge or part of a ray
are bounded by the total Euclidean Dirichlet energy of the chart network. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Filter Set MeasureTheory Topology
variable {n : ℕ}

namespace ChartLine
variable (L : ChartLine n)

private theorem delta (a b : ℝ) : L.point b - L.point a = (b-a) • L.axis := by
  simp only [point]; module

theorem chord_length {a b : ℝ} (h : a ≤ b) : ‖L.point b-L.point a‖ = b-a := by
  rw [L.delta,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h),L.unit,mul_one]

theorem chord_energy (v : Space n) (f : Virtual n) {a b : ℝ} (h : a ≤ b) :
    (chordEdge f v (L.point a) (L.point b)).energy =
    ∫ t in a..b, deriv (L.profile v f) t ^ 2 := by
  rcases h.eq_or_lt with rfl | h
  · simp [chordEdge,EdgeTrace.energy]
  have dir : chordDirection (L.point a) (L.point b) = L.axis := by
    rw [chordDirection,L.chord_length h.le,L.delta,smul_smul,inv_mul_cancel₀ (sub_ne_zero_of_ne h.ne'),one_smul]
  have eq : chordProfile f v (L.point a) (L.point b) = fun t => L.profile v f (t+a) := by
    funext t
    rw [chordProfile,dir,profile]
    simp only [point,add_smul]
    congr 1; abel
  change (∫ t in (0:ℝ)..‖L.point b - L.point a‖, deriv (chordProfile f v _ _) t ^ 2) = _
  rw [L.chord_length h.le,eq]
  simp only [deriv_comp_add_const]
  simpa only [zero_add,sub_add_cancel] using intervalIntegral.integral_comp_add_right
    (a:=0) (b:=b-a) (fun t => deriv (L.profile v f) t ^ 2) a

theorem reverse_chord_energy (v : Space n) (f : Virtual n) {a b : ℝ} (h : a ≤ b) :
    (chordEdge f v (L.point b) (L.point a)).energy =
    ∫ t in a..b, deriv (L.profile v f) t ^ 2 := by
  rcases h.eq_or_lt with rfl | h
  · simp [chordEdge,EdgeTrace.energy]
  have len : ‖L.point a-L.point b‖ = b-a := by simpa [norm_sub_rev (L.point a)] using L.chord_length h.le
  have negdir : chordDirection (L.point b) (L.point a) = -L.axis := by
    rw [chordDirection,len,L.delta,show a-b = -(b-a) by ring,neg_smul,smul_neg,smul_smul,
      inv_mul_cancel₀ (sub_ne_zero_of_ne h.ne'),one_smul]
  have eq : chordProfile f v (L.point b) (L.point a) = fun t => L.profile v f (b-t) := by
    funext t
    rw [chordProfile,negdir,profile]
    simp only [point,sub_smul,smul_neg]
    congr 1; abel
  change (∫ t in (0:ℝ)..‖L.point a-L.point b‖, deriv (chordProfile f v _ _) t^2) = _
  rw [len,eq]
  simp only [deriv_comp_const_sub,neg_sq]
  simpa only [sub_sub_cancel,sub_zero] using intervalIntegral.integral_comp_sub_left
    (a:=0) (b:=b-a) (fun t => deriv (L.profile v f) t ^ 2) b

theorem profile_integrable (v : Space n) (f : Virtual n) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv (L.profile v f) t ^ 2) volume a b := by
  obtain ⟨K,hK⟩ := virtual_circle_lipschitz f (L.width⁻¹ • (v+L.origin)) L.axis
  simpa only [L.pullback] using chart_deriv_square_integrable L.width_pos (z:=L.angular v f) hK a b

theorem ray_profile_integrable (v : Space n) (f : Virtual n) (a : ℝ) (zero : homogeneousEval f L.axis = 0) :
    IntegrableOn (fun t => deriv (L.profile v f) t ^ 2) (Ioi a) := by
  obtain ⟨K,hK⟩ := virtual_circle_lipschitz f (L.width⁻¹ • (v+L.origin)) L.axis
  obtain ⟨M,hM⟩ := homogeneousEval_lipschitz f
  have bound : ∀ᶠ t : ℝ in atTop, |chart L.width (L.angular v f) t| ≤ M*‖v+L.origin‖ := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [L.pullback]
    simpa only [profile,point,add_assoc] using bounded_on_ray hM L.axis (v+L.origin) zero
      (fun r hr => homogeneousEval_smul f r hr _) t ht
  simpa only [L.pullback] using chart_ray_integrable L.width_pos (z := L.angular v f) hK a bound
end ChartLine

namespace ChartNetwork
variable {V S R : Type*} [Fintype S] [Fintype R] (G : ChartNetwork n V S R)

def edgeEnergy (v : Space n) (f : Virtual n) : S ⊕ R → ℝ
  | .inl s => ∫ t in G.lo (.inl s)..G.hi s, deriv ((G.line (.inl s)).profile v f) t ^ 2
  | .inr r => ∫ t in Ioi (G.lo (.inr r)), deriv ((G.line (.inr r)).profile v f) t ^ 2

def dirichlet (v : Space n) (f : Virtual n) : ℝ := ∑ e, G.weight e * G.edgeEnergy v f e

omit [Fintype S] [Fintype R] in
theorem edgeEnergy_nonneg (v : Space n) (f : Virtual n) (e : S ⊕ R) : 0 ≤ G.edgeEnergy v f e := by
  cases e with
  | inl s => exact intervalIntegral.integral_nonneg (G.ordered s) (fun t _ => sq_nonneg _)
  | inr r => exact integral_nonneg (fun _ => sq_nonneg _)

theorem dirichlet_nonneg (v : Space n) (f : Virtual n) : 0 ≤ G.dirichlet v f :=
  Finset.sum_nonneg fun e _ => mul_nonneg (G.weight_pos e).le (G.edgeEnergy_nonneg v f e)

theorem single_edge_le (v : Space n) (f : Virtual n) (e : S ⊕ R) : G.weight e*G.edgeEnergy v f e ≤ G.dirichlet v f :=
  Finset.single_le_sum (fun j _ => mul_nonneg (G.weight_pos j).le (G.edgeEnergy_nonneg v f j)) (Finset.mem_univ e)

theorem adjacent_energy (v : Space n) (f : Virtual n) {m : ℝ} (lower : ∀ e, m ≤ G.weight e)
    {i j : V} (adj : G.vertices.Adj i j) :
    m*(chordEdge f v (G.pos i) (G.pos j)).energy ≤ G.dirichlet v f := by
  obtain ⟨ne,e,hi,hj⟩ := adj
  apply le_trans _ (G.single_edge_le v f e)
  cases e with
  | inr r => exact (ne (hi.trans hj.symm)).elim
  | inl s =>
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (ne rfl).elim
    · rw [←G.initial (.inl s),←G.final s,ChartLine.chord_energy _ _ _ (G.ordered s)]
      exact mul_le_mul_of_nonneg_right (lower _) (G.edgeEnergy_nonneg v f (.inl s))
    · rw [←G.initial (.inl s),←G.final s,ChartLine.reverse_chord_energy _ _ _ (G.ordered s)]
      exact mul_le_mul_of_nonneg_right (lower _) (G.edgeEnergy_nonneg v f (.inl s))
    · exact (ne rfl).elim

theorem partial_energy (v : Space n) (f : Virtual n) {m : ℝ} (lower : ∀ e, m ≤ G.weight e)
    (zr : ∀ r : R, homogeneousEval f (G.line (.inr r)).axis = 0) (e : S ⊕ R) {t : ℝ}
    (ht : G.lo e ≤ t) (top : ∀ s, e = .inl s → t ≤ G.hi s) :
    m * (chordEdge f v (G.pos (G.start e)) ((G.line e).point t)).energy ≤ G.dirichlet v f := by
  rw [←G.initial e,ChartLine.chord_energy _ _ _ ht]
  apply le_trans _ (G.single_edge_le v f e)
  apply mul_le_mul (lower e) _ (intervalIntegral.integral_nonneg ht (fun x _ => sq_nonneg _)) (G.weight_pos e).le
  cases e with
  | inl s =>
    rw [intervalIntegral.integral_of_le ht,edgeEnergy,intervalIntegral.integral_of_le (G.ordered s)]
    exact setIntegral_mono_set (((G.line (.inl s)).profile_integrable v f _ _).1)
      (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun _ h => ⟨h.1,h.2.trans (top s rfl)⟩))
  | inr r =>
    rw [intervalIntegral.integral_of_le ht,edgeEnergy]
    exact setIntegral_mono_set ((G.line (.inr r)).ray_profile_integrable v f _ (zr r))
      (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun _ h => h.1))

end ChartNetwork
end AFStability.Graph
