import AFStability.OneBlockNormal
import AFStability.GluingSplit
import AFStability.GluingCoordinateLaw

/-! Common primitive conditions, unchanged correction spaces and uniform
pairing bounds for all full-dimensional single-block replacements. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Gluing Set MeasureTheory
variable {k d : ℕ}

def repeats (C : Refs k) (a : MaxBlock C) : Submodule ℝ (Virtual (k+2)) where
  carrier := {g | ∀ J : LocalBody C a, form (overwriteBlock C a J.val) g (atom (ball _)) = 0 ∧
    form (overwriteBlock C a J.val) g (criticalBall C a) = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j; simp [(hx j).1,(hx j).2,(hy j).1,(hy j).2]
  smul_mem' := by intro t z hz i; simp [(hz i).1,(hz i).2]

theorem unchanged_outside {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (h : b ≠ a)
    (J : LocalBody C a) (i) (hi : i ∈ b.val) : overwriteBlock C a J.val i = C i := by
  have ha : i ∉ a.val := fun ha => h (maxBlock_eq_of_common_index hc b a hi ha)
  simp [overwriteBlock,ha]

theorem unchanged_le_repeats {C : Refs k} (hc : Critical C) (a : MaxBlock C) :
    unchangedVirtuals C a ≤ repeats C a := by
  intro w hw J
  have h := unchanged_radical a _ (fun b hb => unchanged_outside hc a b hb J) hw
  exact ⟨h _,h _⟩

def replaceLabel {C : Refs k} (hc : Critical C) (a : MaxBlock C) (J : LocalBody C a) :
    MaxBlock C ≃ MaxBlock (overwriteBlock C a J.val) :=
  (pairBlocks_equiv hc a a (some J) none).choose

theorem label_val {C : Refs k} (hc : Critical C) (a : MaxBlock C) (J : LocalBody C a) (b : MaxBlock C) :
    (replaceLabel hc a J b).val = b.val := (pairBlocks_equiv hc a a (some J) none).choose_spec b

theorem label_space {C : Refs k} (hc : Critical C) (a : MaxBlock C) (J : LocalBody C a) (b : MaxBlock C) :
    blockSpace (overwriteBlock C a J.val) (replaceLabel hc a J b).val = blockSpace C b.val := by
  rw [label_val]
  exact (overwrite_geometry hc (D:=C) (fun _ => le_rfl) (fun _ => rfl) a J.property.2).2 b

theorem label_critical {C : Refs k} (hc : Critical C) (a : MaxBlock C) (J : LocalBody C a) :
    Critical (overwriteBlock C a J.val) := by
  have h := (overwrite_geometry hc (D:=C) (fun _ => le_rfl) (fun _ => rfl) a J.property.2).1
  exact critical_of_blockDimensions_le hc fun _ => Submodule.finrank_mono (iSup₂_mono fun j _ => h j)

theorem unchanged_under_replacement {C : Refs k} (hc : Critical C) (a : MaxBlock C) (J : LocalBody C a) :
    unchangedVirtuals (overwriteBlock C a J.val) (replaceLabel hc a J a) = unchangedVirtuals C a := by
  let T := overwriteBlock C a J.val
  let p := replaceLabel hc a J
  have eqd (b : MaxBlock C) (hb : b ≠ a) (f : Dir (k+2) → ℝ) :
      Degenerate T (p b) f ↔ Degenerate C b f := by
    have pair (Y) : intrinsic T (p b) Y = intrinsic C b Y := by
      unfold intrinsic
      rw [label_space,label_val,intrinsicFor_congr (unchanged_outside hc a b hb J)]
    have sp : blockSpace T (p b).val = blockSpace C b.val := label_space hc a J b
    simp only [Degenerate,sp,pair]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w (h | ⟨j,hj,hχ⟩)
    · exact Submodule.subset_span (Or.inl h)
    · let b := p.symm j
      have hh : p b = j := p.apply_symm_apply j
      have hb : b ≠ a := fun e => hj (hh.symm.trans (congrArg p e))
      exact Submodule.subset_span (Or.inr ⟨b,hb,(eqd b hb _).mp (hh ▸ hχ)⟩)
  · apply Submodule.span_le.mpr
    rintro w (h | ⟨b,hb,hχ⟩)
    · exact Submodule.subset_span (Or.inl h)
    · exact Submodule.subset_span (Or.inr ⟨p b,fun h => hb (p.injective h),(eqd b hb _).mpr hχ⟩)

set_option maxHeartbeats 1500000 in
theorem primitive_after_replacement {C : Refs k} (hc : Critical C) (a : MaxBlock C) (J : LocalBody C a) :
    commonPrimitives (overwriteBlock C a J.val) (replaceLabel hc a J a) ≤ repeats C a := by
  let T := overwriteBlock C a J.val
  let b := replaceLabel hc a J a
  intro g hg L
  let L' : LocalBody T b := ⟨L.val,(label_space hc a J a).symm ▸ L.property.1,
    L.property.2.trans (label_space hc a J a).symm⟩
  have he : oneRef T b (some L') = overwriteBlock C a L.val := by
    funext j
    by_cases hj : j ∈ a.val <;> simp [oneRef,T,b,L',overwriteBlock,label_val,hj]
  have hb : criticalBall T b = criticalBall C a := by simp only [criticalBall,T,b,label_space]
  have h : form (oneRef T b (some L')) g (atom (ball _)) = 0 ∧ form (oneRef T b (some L')) g (criticalBall T b) = 0 := hg (some L')
  rw [he,hb] at h
  exact h

theorem repeated_area_eq {C : Refs k} {a : MaxBlock C} (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val)
    {ξ ν : Area d} (source : PartI.IsCoordinateArea C a e ξ) (A : Body d)
    (full : direction A = ⊤) (surf : IsSurfaceArea A ν) (mass : ν.mass = ξ.mass) :
    PartI.area (intrinsicReplacement C a e A) (subspaceBall (blockSpace C a.val)) =
    PartI.area C (subspaceBall (blockSpace C a.val)) := by
  let T := intrinsicReplacement C a e A
  have inside (i) (hi : i ∈ a.val) : direction (T i) ≤ blockSpace C a.val := by
    simpa [T,intrinsicReplacement,hi,embeddedBody_full e A full]
  apply area_blockBall_eq_of_mass a.val _ a.property.1.2 inside (fun i hi => le_iSup₂_of_le i hi le_rfl)
    (fun i hi => by simp [T,intrinsicReplacement,hi])
    (ambient_repeated (e:=e) a A surf (fun i hi => by simp [T,intrinsicReplacement,hi])) (ambient_original a source)
  simpa [measure_map_mass] using mass

theorem fixed_mass_pair_bound {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (x y : Virtual (k+2)) :
    ∃ M : ℝ, ∀ (A : Body d) (ν : Area d), direction A = ⊤ → IsSurfaceArea A ν → ν.mass = ξ.mass →
      |form (intrinsicReplacement C a e A) x y| ≤ M := by
  obtain ⟨r,hr⟩ := critical_pair_density hc a e x y
  let f := virtualTrace d r
  refine ⟨‖f‖ * ξ.mass,fun A ν full surf mass => ?_⟩
  have meas : PartI.HasBlockMeasure C a e (intrinsicReplacement C a e A) ν :=
    .repeated A full (fun i hi => by simp [intrinsicReplacement,hi]) surf
  rw [hr _ (fun i hi => by simp [intrinsicReplacement,hi]) _ meas]
  change ‖∫ u, f u ∂(ν : Measure _)‖ ≤ _
  have bound := norm_integral_le_of_norm_le_const (μ := (ν : Measure _)) (C := ‖f‖)
    (Filter.Eventually.of_forall fun u => f.norm_coe_le_norm u)
  have hm : (ν : Measure (Dir d)).real univ = (ξ.mass : ℝ) := congrArg NNReal.toReal mass
  simpa [hm,mul_comm] using bound

end AFStability.OneBlock
