import AFStability.BlockMeasureSpan
import AFPart2.AreaCentering
import AFPart2.BlockPositivity

/-! A one-dimensional transverse sphere has two points. The trace measure
has positive mass on each, by centering and its positive total mass. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
variable {k : ℕ}

theorem line_trace_direction {C : Refs k} (crit : Critical C) (b : MaxBlock C)
    (rank : Module.finrank ℝ (blockSpace C b.val)ᗮ = 1)
    (a : Dir (k+2)) (ha : a.val ∈ (blockSpace C b.val)ᗮ) :
    a ∈ supp (PartI.area C (subspaceBall (blockSpace C b.val))) := by
  let E := blockSpace C b.val
  let W := Eᗮ
  let B := subspaceBall E
  let μ := PartI.area C B
  by_contra absent
  have hn : ‖a.val‖ = 1 := by simp
  have ane : (⟨a.val,ha⟩ : W) ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    change a.val=0 at hh
    simp [hh] at hn
  have onlyNeg (u : Dir (k+2)) (hu : u ∈ supp μ) : u.val = -a.val := by
    have huW : u.val ∈ W := by
      change u.val ∈ (blockSpace C b.val)ᗮ
      rw [← block_measure_span crit b]
      exact Submodule.subset_span ⟨u,hu,rfl⟩
    obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one rank ane (⟨u.val,huW⟩ : W)
    have htu : t • a.val = u.val := congrArg Subtype.val ht
    have hh := congrArg norm htu
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,show ‖u.val‖ = 1 by simp] at hh
    by_cases nonnegative : 0 ≤ t
    · have h1 := (abs_of_nonneg nonnegative).symm.trans hh
      have eq : a = u := Subtype.ext (by simpa [h1] using htu)
      exact (absent (eq ▸ hu)).elim
    · have h1 : t = -1 := by rw [abs_of_neg (lt_of_not_ge nonnegative)] at hh; linarith
      simpa [h1] using htu.symm
  have cent := area_centered_point C B μ (PartI.area_spec _ _) a.val
  have test : (∫ u, linearFn a.val u ∂(μ : Measure (Dir (k+2)))) =
      - ∫ u, supportFn (ball _) u ∂(μ : Measure (Dir (k+2))) := by
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_mem_supp μ] with u hu
    change inner ℝ a.val u.val = _
    rw [onlyNeg u hu,inner_neg_right,real_inner_self_eq_norm_sq,hn]
    simp
  have pos : 0 < form C (atom B) (atom (ball _)) :=
    (blockBall_tests_of_spaces (T:=C) crit (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 b
  rw [cent,show μ = PartI.area C B from rfl,PartI.area_spec,mv_symm C _ B] at test
  rw [form_atom] at pos
  have : 0 < ((k+2:ℕ):ℝ)*mv C B (ball _) := by positivity
  linarith

end AFStability.Graph
