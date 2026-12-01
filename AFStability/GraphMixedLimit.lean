import AFStability.GraphDensity

/-! Continuity of the mixed-volume pairing in a moving genuine body,
derived directly from finite mixed-area measures and their representation
on support functions. -/
noncomputable section
open AFPart2.Geometry Filter Set MeasureTheory
open scoped Topology
namespace AFStability.Graph
variable {k n : ℕ}

theorem mixedVolume_support_limit (D : Refs k) (areas : ∀ Y : Body (k+2), ∃ μ, IsArea D Y μ)
    (P : ℕ → Body (k+2)) (X : Body (k+2)) (R : ℝ)
    (bound : ∀ j u, |supportFn (P j) u| ≤ R)
    (lim : ∀ u, Tendsto (fun j => supportFn (P j) u) atTop (𝓝 (supportFn X u))) (f : Virtual (k+2)) :
    Tendsto (fun j => (k+2:ℝ) * form D f (atom (P j))) atTop (𝓝 ((k+2:ℝ)*form D f (atom X))) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add g h hg hh =>
    simpa only [map_add,LinearMap.add_apply,mul_add] using hg.add hh
  | single Y c =>
    obtain ⟨μ,hμ⟩ := areas Y
    have H := tendsto_integral_of_dominated_convergence (μ := (μ : Measure (Dir (k+2))))
      (F := fun j u => supportFn (P j) u) (f := supportFn X) (fun _ => R)
      (fun j => (continuous_supportFn (P j)).aestronglyMeasurable) (integrable_const R)
      (fun j => Eventually.of_forall (fun u => bound j u)) (Eventually.of_forall lim)
    have he (B : Body (k+2)) : (k+2:ℝ)*form D (Finsupp.single Y c) (atom B) =
        c*(∫ u, supportFn B u ∂(μ : Measure (Dir (k+2)))) := by
      have hs : Finsupp.single Y c = c • atom Y := by simp [atom]
      rw [hs,map_smul,LinearMap.smul_apply,smul_eq_mul,form_atom,hμ B,mv_symm D B Y]
      push_cast
      ring
    simp only [he]
    exact H.const_mul c

theorem form_congr_eval (D : Refs k) (areas : ∀ Y : Body (k+2), ∃ μ, IsArea D Y μ)
    (f g h : Virtual (k+2)) (eq : eval g = eval h) : form D f g = form D f h := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | single Y c =>
    obtain ⟨μ,hμ⟩ := areas Y
    have H := (virtual_area_representation D Y μ hμ g).symm.trans
      (eq ▸ virtual_area_representation D Y μ hμ h)
    have hs : Finsupp.single Y c = c • atom Y := by simp [atom]
    rw [hs,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,form_symm D (atom Y) g,form_symm D (atom Y) h]
    congr 1
    exact mul_left_cancel₀ (by positivity : ((k+2:ℕ):ℝ) ≠ 0) H

end AFStability.Graph
