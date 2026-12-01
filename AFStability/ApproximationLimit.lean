import AFStability.Limit
import AFStability.PartI
import AFStability.Statement
import AFStability.NormalizationAlgebra
import AFStability.QuantitativeStep
import AFPart2.BlockTransport

open MeasureTheory Filter Set Topology
noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry
variable {k : ℕ}

namespace PartI
-- Equality §2.1, weak continuity after (2.2); the test body stays fixed.
axiom weak_area {C : Refs k} (D : ℕ → Refs k) (h : refsTendsto D C) (X : Body (k+2)) :
  Tendsto (fun j => area (D j) X) atTop (𝓝 (area C X))

/-- Continuity of the mixed energy for two fixed virtual bodies follows by
testing weak convergence and then extending over the finite linear sum. -/
theorem tendsto_form {C : Refs k} (D : ℕ → Refs k) (h : refsTendsto D C)
    (f g : Virtual (k+2)) :
    Tendsto (fun j => form (D j) f g) atTop (𝓝 (form C f g)) := by
  have hatom (X : Body (k+2)) :
      Tendsto (fun j => form (D j) f (atom X)) atTop (𝓝 (form C f (atom X))) := by
    let n : ℝ := ((k+2 : ℕ) : ℝ)
    have hn : n ≠ 0 := by dsimp [n]; positivity
    have hh := (FiniteMeasure.continuous_integral_continuousMap (virtualTrace _ f)).continuousAt.tendsto.comp
      (weak_area D h X)
    have hi (A : Refs k) : (∫ u, virtualTrace _ f u ∂(area A X : Measure _)) / n =
        form A f (atom X) := by
      change (∫ u, eval f u ∂(area A X : Measure _)) / n = _
      rw [virtual_area_representation A X _ (area_spec A X) f]
      exact mul_div_cancel_left₀ _ hn
    simpa only [Function.comp_def,hi] using hh.div_const n
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simpa only [map_add] using hv.add hw
  | single X t =>
    rw [show Finsupp.single X t = t • atom X by simp [atom]]
    simpa only [map_smul,smul_eq_mul] using (hatom X).const_mul t
end PartI

theorem sameBlocks_reverse {C D : Refs k} (h : sameBlocks C D) : sameBlocks D C := by
  refine ⟨h.2.1,h.1,fun b i hi => ?_⟩
  obtain ⟨a,ha⟩ := h.2.1 b
  exact (h.2.2 a i (ha ▸ hi)).symm

/-- Equality §7.3. A single subsequence is chosen using only the ball. It
then works for every X. Thus the original constant K survives this passage to
the limit exactly, including in the zero-deficit case. -/
theorem holdsWith_of_uniform_approximants {C : Refs k} (hc : Critical C)
    (S : FixedBlockSpace C (PartI.area C (ball _)))
    (D : ℕ → Refs k) (hD : ∀ j, Critical (D j)) (hs : ∀ j, sameBlocks C (D j))
    (hlim : refsTendsto D C) {K : ℝ} (hstab : ∀ j, HoldsWith (D j) K) :
    HoldsWith C K := by
  classical
  intro f hf
  let B := ball (k+2)
  let A (j : ℕ) := form (D j)
  let v := atom B
  let a (j : ℕ) := A j f v / A j v v
  let p (j : ℕ) := f - a j • v
  have hpos (j) : 0 < A j v v := by simpa [A,v,B] using PartI.ball_positive _ (hD j)
  have hcpos : 0 < form C v v := by simpa [v,B] using PartI.ball_positive C hc
  have hc0 : form C f v = 0 := hf
  have hpair := PartI.tendsto_form D hlim f v
  have hvol := PartI.tendsto_form D hlim v v
  have hzero : Tendsto a atTop (𝓝 0) := by simpa only [hc0,zero_div] using hpair.div hvol hcpos.ne'
  have hn (j) := Quantitative.normalize (A j) (form_symm (D j)) f v (hpos j)
  have hE : Tendsto (fun j => -A j (p j) (p j)) atTop (𝓝 (-form C f f)) := by
    have hh := (((hpair.pow 2).div hvol hcpos.ne').sub (PartI.tendsto_form D hlim f f))
    simp only [hc0,zero_pow (by decide : 2 ≠ 0),zero_div,zero_sub] at hh
    exact hh.congr fun j => (hn j).2.symm
  let d (j : ℕ) := K * Real.sqrt (-A j (p j) (p j))
  have hd : Tendsto d atTop (𝓝 (K * Real.sqrt (-form C f f))) := hE.sqrt.const_mul K
  choose s χ hχ eh using fun j => hstab j (p j) (hn j).1
  let r (j : ℕ) : Sph k := fun u => linearFn (s j) u + ∑ b, χ j b u
  have hex (j) : exactExpression C (r j) :=
    exactExpression_of_sameBlocks (sameBlocks_reverse (hs j)) ⟨s j,χ j,hχ j,fun _ => rfl⟩
  letI := S.finite
  choose w hw using fun j => S.interpolate (D j) (PartI.area (D j) B) (hs j)
    (PartI.area_spec _ _) (r j) (hex j)
  let F := virtualTrace (k+2)
  have hp : Tendsto (fun j => F (p j)) atTop (𝓝 (F f)) := by
    simpa only [p,map_sub,map_smul,zero_smul,sub_zero] using
      (tendsto_const_nhds (x := F f)).sub (hzero.smul (tendsto_const_nhds (x := F v)))
  have err (X : TestBody (k+2)) (j : ℕ) :
      absIntegral (PartI.area (D j) X.val) (F (p j) - (w j).val) ≤ d j := by
    apply le_of_eq_of_le _ (eh j X _ (PartI.area_spec _ _))
    apply integral_congr_ae
    filter_upwards [ae_mem_supp (PartI.area (D j) X.val)] with u hu
    change |eval (p j) u - (w j).val u| = _
    rw [← hw j (PartI.maximal_support _ _ hu)]
    dsimp [r]
    congr 1
    ring
  obtain ⟨w₀,φ,hφ,hw₀,_⟩ := limit_error_subseq S.space (PartI.area C B)
    (fun j => PartI.area (D j) B) (PartI.weak_area D hlim B) (F f) (fun j => F (p j)) hp w
    S.faithful d hd (err ⟨B,Subset.rfl⟩)
  obtain ⟨s₀,χ₀,hχ₀,rep⟩ := S.expression w₀
  refine ⟨s₀,χ₀,hχ₀,fun X μ hμ => ?_⟩
  rw [isArea_unique hμ (PartI.area_spec C X.val)]
  have he := tendsto_absIntegral ((PartI.weak_area D hlim X.val).comp hφ.tendsto_atTop)
    ((hp.comp hφ.tendsto_atTop).sub (continuous_subtype_val.continuousAt.tendsto.comp hw₀))
  have bound := le_of_tendsto_of_tendsto' he (hd.comp hφ.tendsto_atTop) (fun j => err X (φ j))
  apply le_of_eq_of_le _ bound
  apply integral_congr_ae
  filter_upwards with u
  change _ = |eval f u - w₀.val u|
  rw [rep u]
  congr 1
  ring

end AFStability
