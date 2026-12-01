import AFStability.GraphNetworkFibers
import AFStability.GraphPieceRows

/-! Locally constant transverse profiles have zero global mixed-volume energy. -/
noncomputable section
namespace AFStability.Graph
open AFPart2 AFPart2.Geometry Set MeasureTheory Filter Topology
variable {n k : ℕ}

namespace ChartNetwork
variable {V S R : Type*} (G : ChartNetwork n V S R)

theorem straight_start (e : S ⊕ R) : G.pos (G.start e) ∈ (G.straight e).carrier := by
  cases e with
  | inl s => exact ⟨0,⟨le_rfl,sub_nonneg.mpr (G.ordered s)⟩,by simp⟩
  | inr r => exact ⟨(0:ℝ),show 0 ≤ (0:ℝ) from le_rfl,by simp⟩

theorem point_in_straight (e : S ⊕ R) {t : ℝ} (low : G.lo e ≤ t)
    (hi : ∀ s, e = .inl s → t ≤ G.hi s) : (G.line e).point t ∈ (G.straight e).carrier := by
  have pos : G.pos (G.start e) + (t-G.lo e) • (G.line e).axis = (G.line e).point t := by
    rw [←G.initial]; unfold ChartLine.point; module
  cases e with
  | inl s => exact ⟨_,⟨sub_nonneg.mpr low,sub_le_sub_right (hi s rfl) _⟩,pos⟩
  | inr r => exact ⟨_,sub_nonneg.mpr low,pos⟩

theorem edgeEnergy_eq_zero_of_constant (v : Space n) (z : Virtual n) (e : S ⊕ R)
    {c : ℝ} (const : ∀ x ∈ (G.straight e).carrier, homogeneousEval z (v+x) = c) :
    G.edgeEnergy v z e = 0 := by
  have integral {U : Set ℝ} (hU : IsOpen U)
      (mem : ∀ t ∈ U, (G.line e).point t ∈ (G.straight e).carrier) :
      (∫ t in U, deriv ((G.line e).profile v z) t^2) = 0 := by
    trans ∫ _ : ℝ in U, (0:ℝ)
    · apply setIntegral_congr_fun hU.measurableSet
      intro t ht
      have hh : (G.line e).profile v z =ᶠ[𝓝 t] fun _ => c :=
        Filter.mem_of_superset (hU.mem_nhds ht) (fun y hy => const _ (mem y hy))
      simp [hh.deriv_eq]
    · simp
  cases e with
  | inl s =>
    rw [edgeEnergy,intervalIntegral.integral_of_le (G.ordered s),
      ←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume))]
    exact integral isOpen_Ioo fun t ht => G.point_in_straight _ ht.1.le (by rintro _ ⟨⟩;exact ht.2.le)
  | inr r =>
    exact integral (isOpen_Ioi (a:=G.lo (.inr r))) fun t ht =>
      G.point_in_straight _ (le_of_lt ht) (by intro s h;cases h)
end ChartNetwork

namespace AffineFiberNetworks
variable {E : Submodule ℝ (Space (k+2))} {atoms : Finset (Dir (k+2))} (N : AffineFiberNetworks E atoms)
variable {I : Type*} [Fintype I]

theorem straight_perp (i : atoms) (e : N.S i ⊕ N.R i) :
    ((N.net i).straight e).carrier ⊆ (Eᗮ : Set (Space (k+2))) := by
  have start := (N.start_coords (0 : Area _) ⟨i,e⟩).1
  cases e with
  | inl s =>
    rintro _ ⟨t,_,rfl⟩;exact Eᗮ.add_mem start (Eᗮ.smul_mem t (N.axis i (.inl s)))
  | inr r =>
    rintro _ ⟨t,_,rfl⟩;exact Eᗮ.add_mem start (Eᗮ.smul_mem t (N.axis i (.inr r)))

theorem form_eq_zero_of_constant [∀ i, DecidableEq (N.V i)] (T : Refs k) (Q : Directions (k+2) I)
    (equator : ∀ j t, (Q.unitArc j t).val ∈ Eᗮ) (ξ : Area (k+2))
    (realized : (Q.append (N.directions ξ)).PolyhedralRefinements T) (balanced : ∀ i, (N.net i).Balanced)
    (z : Virtual (k+2)) (zero : ∀ x∈Eᗮ, homogeneousEval z x = 0)
    (constant : ∀ i e, ∃ c : ℝ, ∀ x∈((N.net i).straight e).carrier, homogeneousEval z (i.val.val+x)=c) :
    form T z z = 0 := by
  let B := N.directions ξ
  let f (i : N.Ind) (t : ℝ) := homogeneousEval z (B.arc i t)
  let F (i : I) (t : ℝ) := homogeneousEval z (Q.arc i t)
  have he := (Q.append B).mixedVolume_pairing T realized (PartI.exists_area T) z z
  rw [Fintype.sum_sum_type] at he
  change _ = (∑ i, Q.weight i * ∫ t in (0:ℝ)..Q.len i, F i t*F i t-deriv (F i) t*deriv (F i) t) +
    ∑ i, B.weight i * ∫ t in (0:ℝ)..B.len i, f i t*f i t-deriv (f i) t*deriv (f i) t at he
  have eqF (j : I) : F j = fun _ => 0 := funext (fun t => zero _ (equator j t))
  simp only [eqF,deriv_const',mul_zero,sub_self,intervalIntegral.integral_zero,
    Finset.sum_const_zero,zero_add,←sq] at he
  have ang := network_angular_sum N.net (fun i => i.val) (fun i => (ξ : Measure _).real {i.val}) N.perp N.strict
    balanced z (fun i r => zero _ (N.axis i (.inr r)))
  have null (i) : (N.net i).dirichlet i.val.val z = 0 := by
    unfold ChartNetwork.dirichlet
    apply Finset.sum_eq_zero
    intro e _
    obtain ⟨c,hc⟩ := constant i e
    rw [(N.net i).edgeEnergy_eq_zero_of_constant _ _ e hc,mul_zero]
  dsimp only at ang
  change (∑ i, B.weight i * ∫ t in (0:ℝ)..B.len i, deriv (f i) t ^ 2-f i t ^ 2) = _ at ang
  simp only [null,mul_zero,Finset.sum_const_zero] at ang
  have neg (i : N.Ind) : (∫ t in (0:ℝ)..B.len i, f i t^2-deriv (f i) t^2) =
      -(∫ t in (0:ℝ)..B.len i, deriv (f i) t^2-f i t^2) := by
    rw [←intervalIntegral.integral_neg];simp only [neg_sub]
  simp only [neg,mul_neg,Finset.sum_neg_distrib,ang,neg_zero] at he
  have hk : (k+1:ℝ) ≠ 0 := by positivity
  have hn : (k+2:ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk)).resolve_left hn
end AffineFiberNetworks
end AFStability.Graph
