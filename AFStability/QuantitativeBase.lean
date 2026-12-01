import AFStability.FixedBlocks
import AFStability.ReferenceTranslations
import AFPart2.Collections

/-! The zero-exceptional-block case. A reference body outside the maximal
blocks need not be polytopal or contain the origin in the original coordinates. -/
noncomputable section
namespace AFStability
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages Quantitative
variable {k : ℕ}

/-- Choose the fixed critical lower tuple before applying the quantitative
replacement theorem, retaining every already-polytopal index. -/
theorem inner_base_for_blocks (C : Refs k) (crit : Critical C) (center : centeredRefs C)
    (blocks : allBlocksPoly C) :
    ∃ P : Refs k, Critical P ∧ (∀ i, isPoly (P i)) ∧ centeredRefs P ∧ Enlarges P C := by
  obtain ⟨H⟩ := innerFamily_exists C (fun i _ => center i) (ε:=fun _ => 1) (fun _ => zero_lt_one)
  have he (s : Finset (Fin k)) : blockSpace H.P s = blockSpace C s := by simp [blockSpace,H.dir]
  have rankEq (s) : Module.finrank ℝ (blockSpace H.P s) = Module.finrank ℝ (blockSpace C s) :=
    congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (he s)
  have hc : Critical H.P := fun s hs => (crit s hs).trans_eq (rankEq s).symm
  have hh (s) : IsCriticalSet H.P s ↔ IsCriticalSet C s :=
    ⟨fun ⟨hn,h⟩ => ⟨hn,(rankEq s).symm.trans h⟩,fun ⟨hn,h⟩ => ⟨hn,(rankEq s).trans h⟩⟩
  refine ⟨H.P,hc,H.polyP,?_,fun i => (H.inner 0 i).trans (H.outer 0 i),?_⟩
  · intro i
    by_cases h : isPoly (C i)
    · rw [H.fixed i h]; exact center i
    · exact H.zero i h
  · intro a i hi
    let a' : MaxBlock C := ⟨a.val,(hh _).mp a.property.1,
      fun b hb => a.property.2 b ((hh _).mpr hb)⟩
    exact (H.fixed i (blocks a' i hi)).symm

theorem finite_outer_radius (C : Refs k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, C i ≤ M • ball _ := by
  classical
  choose r hr using fun i => (C i).isCompact'.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let M := 1 + ∑ i, |r i|
  have hm : 1 ≤ M := by dsimp [M]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => abs_nonneg (r i))]
  have pos : 0 < M := lt_of_lt_of_le zero_lt_one hm
  refine ⟨M,hm,?_⟩
  intro i x hx
  have hx' : ‖x‖ ≤ M := by
    have hh := Finset.single_le_sum (f:=fun i => |r i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [M]; linarith [le_abs_self (r i),show ‖x‖ ≤ r i from hr i x hx]
  refine ⟨M⁻¹ • x,?_,by simp [pos.ne']⟩
  change M⁻¹ • x ∈ Metric.closedBall (0 : Space (k+2)) 1
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←div_eq_inv_mul]
  exact (div_le_one pos).mpr hx'

/-- The nonpolytopal slots outside every maximal critical block are handled
by equality §7.1 with the exact constants. -/
theorem stable_centered_polytopal_blocks (C : Refs k) (hc : Critical C) (center : centeredRefs C)
    (hp : allBlocksPoly C) (S : FixedBlockSpace C (PartI.area C (ball _))) : Stable C := by
  obtain ⟨P,hP,hpoly,hzero,henl⟩ := inner_base_for_blocks C hc center hp
  obtain ⟨M,hm,hM⟩ := finite_outer_radius C
  obtain ⟨K,hK,base⟩ := polytopal_stability P hP hpoly
  obtain ⟨d,hd,floor⟩ := lowerFloor_exists P hP
  let Z := (M+1) • ball (k+2)
  let U := Q (fun _ : Fin k => Z) (atom Z) (atom Z)
  have hu : 0 ≤ U := mul_nonneg (by positivity) (by simpa using PartI.nonnegative (fun _ : Fin k => Z) Z Z)
  have hfac := (patch_constants_nonneg hd hu (show 0 ≤ M+1 by linarith)).2.2
  have pos : 0 ≤ replacementFactor k M d := by
    change 0 ≤ patchFactor d U (M+1)^k * Real.sqrt (k+2 : ℝ)
    positivity
  exact ⟨_,mul_nonneg pos (by linarith : 0 ≤ 1+K),uniform_replacements P C hP hpoly hzero henl hm
    hd floor hM (regular_refinements _) S hK base⟩

theorem allBlocksPoly_iff_no_exceptional (C : Refs k) :
    allBlocksPoly C ↔ exceptional C = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨⟨a,rfl⟩,i,hi,hbad⟩ := (mem_exceptional C s).mp hs
    exact hbad (h a i hi)
  · intro he a i hi
    by_contra hn
    have h := (mem_exceptional C a.val).mpr ⟨⟨a,rfl⟩,i,hi,hn⟩
    simp [he] at h

/-- Stability in the original, arbitrary reference coordinates. -/
theorem stable_polytopal_blocks_of_trace (C : Refs k) (hc : Critical C) (hp : allBlocksPoly C)
    (S : FixedBlockSpace (recenteredRefs C) (PartI.area (recenteredRefs C) (ball _))) : Stable C :=
  (stable_recentered C).mpr (stable_centered_polytopal_blocks _ ((critical_recentered C).mp hc)
    (centered_recentered C) ((allBlocksPoly_recentered C).mp hp) S)

/-- The induction base of stability Theorem 1 in the original coordinates. -/
theorem stable_of_polytopal_blocks (C : Refs k) (hc : Critical C) (hp : allBlocksPoly C) : Stable C :=
  stable_polytopal_blocks_of_trace C hc hp (polytopal_block_space _
    ((critical_recentered C).mp hc) ((allBlocksPoly_recentered C).mp hp))

theorem stable_of_zero_exceptional (C : Refs k) (hc : Critical C) (hz : (exceptional C).card = 0) :
    Stable C := stable_of_polytopal_blocks C hc
  ((allBlocksPoly_iff_no_exceptional C).mpr (Finset.card_eq_zero.mp hz))

end AFStability
