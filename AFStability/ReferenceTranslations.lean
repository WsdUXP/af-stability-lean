import AFStability.BlockInduction
import AFPart2.Recentering
import AFPart2.CommonFan
import AFPart2.FaceDescent

/-! Simultaneously translating the references so that they contain the origin
preserves the numerical stability constant, every test measure, the block
corrections and the exact exceptional-block count. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry
variable {k n : ℕ}

theorem form_recentered (C : Refs k) : form C = form (recenteredRefs C) := by
  have hm : mv C = mv (recenteredRefs C) := funext (fun K => funext (mv_recentered C K))
  simp only [form,hm]

theorem isArea_recentered (C : Refs k) (X : Body (k+2)) (μ : Area (k+2)) :
    IsArea C X μ ↔ IsArea (recenteredRefs C) X μ := by
  unfold IsArea
  simp only [← mv_recentered C]

private theorem rank_recentered (C : Refs k) (s : Finset (Fin k)) :
    Module.finrank ℝ (blockSpace C s) = Module.finrank ℝ (blockSpace (recenteredRefs C) s) :=
  congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (blockSpace_recentered C s)

theorem critical_recentered (C : Refs k) : Critical C ↔ Critical (recenteredRefs C) :=
  ⟨fun h s hs => (h s hs).trans_eq (rank_recentered C s),
    fun h s hs => (h s hs).trans_eq (rank_recentered C s).symm⟩

private theorem isCriticalSet_recentered (C : Refs k) (s : Finset (Fin k)) :
    IsCriticalSet C s ↔ IsCriticalSet (recenteredRefs C) s :=
  ⟨fun ⟨hn,h⟩ => ⟨hn,(rank_recentered C s).symm.trans h⟩,
    fun ⟨hn,h⟩ => ⟨hn,(rank_recentered C s).trans h⟩⟩

def recenteredBlockEquiv (C : Refs k) : MaxBlock C ≃ MaxBlock (recenteredRefs C) where
  toFun a := ⟨a.val,(isCriticalSet_recentered C _).mp a.property.1,
    fun b hb => a.property.2 b ((isCriticalSet_recentered C _).mpr hb)⟩
  invFun a := ⟨a.val,(isCriticalSet_recentered C _).mpr a.property.1,
    fun b hb => a.property.2 b ((isCriticalSet_recentered C _).mp hb)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem recenteredBlock_val (C : Refs k) (a : MaxBlock C) :
    (recenteredBlockEquiv C a).val = a.val := by cases a; rfl

theorem recenteredBlock_symm_val (C : Refs k) (a : MaxBlock (recenteredRefs C)) :
    ((recenteredBlockEquiv C).symm a).val = a.val := by cases a; rfl

private theorem transport_degenerate {C D : Refs k} (a : MaxBlock C) (b : MaxBlock D)
    (E : blockSpace C a.val = blockSpace D b.val)
    (h : ∀ X, intrinsic C a X = intrinsic D b X) (χ : Sph k) :
    Degenerate C a χ ↔ Degenerate D b χ := by
  simp only [Degenerate,E,h]

theorem degenerate_recentered (C : Refs k) (a : MaxBlock C) (χ : Sph k) :
    Degenerate C a χ ↔ Degenerate (recenteredRefs C) (recenteredBlockEquiv C a) χ := by
  apply transport_degenerate
  · rw [recenteredBlock_val]; exact blockSpace_recentered C a.val
  · intro X
    unfold intrinsic
    rw [recenteredBlock_val]
    exact (intrinsicFor_recentered C a.val X).trans
      (congrArg (fun E => intrinsicFor (recenteredRefs C) a.val E X) (blockSpace_recentered C a.val))

theorem holdsWith_recentered (C : Refs k) (K : ℝ) :
    HoldsWith C K ↔ HoldsWith (recenteredRefs C) K := by
  let e := recenteredBlockEquiv C
  have he (a : MaxBlock C) (χ) : Degenerate C a χ ↔ Degenerate (recenteredRefs C) (e a) χ :=
    degenerate_recentered C a χ
  constructor
  · intro h f hf
    obtain ⟨s,χ,hd,hbound⟩ := h f (by simpa only [form_recentered C] using hf)
    refine ⟨s,χ ∘ e.symm,fun b => ?_,fun X μ hμ => ?_⟩
    · simpa only [Equiv.apply_symm_apply,Function.comp_apply] using (he (e.symm b) _).mp (hd _)
    · have hh := hbound X μ ((isArea_recentered C X.val μ).mpr hμ)
      rw [form_recentered C] at hh
      have hsum (u : Dir (k+2)) : (∑ b, (χ ∘ e.symm) b u) = ∑ a, χ a u := e.symm.sum_comp (fun a => χ a u)
      simpa only [hsum] using hh
  · intro h f hf
    obtain ⟨s,χ,hd,hbound⟩ := h f (form_recentered C ▸ hf)
    refine ⟨s,χ ∘ e,fun a => (he a _).mpr (hd _),fun X μ hμ => ?_⟩
    have hh := hbound X μ ((isArea_recentered C X.val μ).mp hμ)
    rw [form_recentered C]
    have hsum (u : Dir (k+2)) : (∑ a, (χ ∘ e) a u) = ∑ b, χ b u := e.sum_comp (fun b => χ b u)
    simpa only [hsum] using hh

theorem stable_recentered (C : Refs k) : Stable C ↔ Stable (recenteredRefs C) := by
  simp only [Stable,← holdsWith_recentered C]

theorem poly_recentered (K : Body n) : isPoly K ↔ isPoly (recenteredBody K) := by
  have pt (x : Space n) : isPoly (pointBody x) := ⟨{x},by simp [pointBody]⟩
  constructor
  · intro h
    exact poly_add h (pt _)
  · intro h
    have hh := poly_add h (pt K.nonempty'.choose)
    have e : recenteredBody K + pointBody K.nonempty'.choose = K := by
      apply supportFn_injective
      ext u
      simp [recenteredBody,linearFn]
    exact e ▸ hh

theorem allBlocksPoly_recentered (C : Refs k) :
    allBlocksPoly C ↔ allBlocksPoly (recenteredRefs C) := by
  constructor
  · intro h a i hi
    apply (poly_recentered (C i)).mp
    exact h ((recenteredBlockEquiv C).symm a) i (by rwa [recenteredBlock_symm_val])
  · intro h a i hi
    exact (poly_recentered (C i)).mpr (h (recenteredBlockEquiv C a) i (by rwa [recenteredBlock_val]))

theorem exceptional_recentered (C : Refs k) : exceptional C = exceptional (recenteredRefs C) := by
  classical
  ext s
  rw [mem_exceptional,mem_exceptional]
  have hmax : (∃ a : MaxBlock C, a.val = s) ↔ (∃ a : MaxBlock (recenteredRefs C), a.val = s) :=
    ⟨fun ⟨a,h⟩ => ⟨recenteredBlockEquiv C a,(recenteredBlock_val C a).trans h⟩,
      fun ⟨a,h⟩ => ⟨(recenteredBlockEquiv C).symm a,(recenteredBlock_symm_val C a).trans h⟩⟩
  constructor
  · rintro ⟨hb,i,hi,hn⟩
    exact ⟨hmax.mp hb,i,hi,fun p => hn ((poly_recentered (C i)).mpr p)⟩
  · rintro ⟨hb,i,hi,hn⟩
    exact ⟨hmax.mpr hb,i,hi,fun p => hn ((poly_recentered (C i)).mp p)⟩

/-- It suffices to prove Theorem 1 for tuples containing the origin.
The transported estimate has the original constant K. -/
theorem theoremOne_of_centered (h : ∀ k (C : Refs k), centeredRefs C → Critical C → Stable C) :
    TheoremOne := by
  intro k C hC
  exact (stable_recentered C).mpr (h _ _ (centered_recentered C) ((critical_recentered C).mp hC))

theorem stable_polytopal_blocks_of_centered
    (h : ∀ k (C : Refs k), centeredRefs C → Critical C → allBlocksPoly C → Stable C)
    (C : Refs k) (hc : Critical C) (hp : allBlocksPoly C) : Stable C :=
  (stable_recentered C).mpr (h _ _ (centered_recentered C)
    ((critical_recentered C).mp hc) ((allBlocksPoly_recentered C).mp hp))

/-- The same normalization can be used at every fixed exceptional-block count. -/
theorem stable_at_count_of_centered (m : ℕ)
    (h : ∀ k (C : Refs k), centeredRefs C → Critical C → (exceptional C).card ≤ m → Stable C)
    (C : Refs k) (hc : Critical C) (hp : (exceptional C).card ≤ m) : Stable C :=
  (stable_recentered C).mpr (h _ _ (centered_recentered C)
    ((critical_recentered C).mp hc) (exceptional_recentered C ▸ hp))

end AFStability
