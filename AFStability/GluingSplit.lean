import AFStability.GluingRawGeometry
import AFStability.GluingSample

/-! Track maximal-block labels and all components of an equality correction
through the actual two-block replacements. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
variable {k : ℕ}

theorem pairBlocks_equiv {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    ∃ e : MaxBlock C ≃ MaxBlock (pairRefs C a b i j), ∀ z, (e z).val = z.val := by
  let D := pairRefs C a b i j
  obtain ⟨hg,hf⟩ := pairRefs_spaces hc a b i j
  have hd (s : Finset (Fin k)) : Module.finrank ℝ (blockSpace C s) ≤ Module.finrank ℝ (blockSpace D s) :=
    Submodule.finrank_mono (iSup₂_mono (fun m _ => hg m))
  have eqd (c : MaxBlock C) := congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (hf c)
  have forward (c : MaxBlock C) : ∃ t : MaxBlock D, t.val = c.val := maximalBlock_survives hc hd c (eqd c)
  choose e he using forward
  have inj : Function.Injective e := by
    intro x y heq
    exact Subtype.ext ((he x).symm.trans ((congrArg Subtype.val heq).trans (he y)))
  have sur : Function.Surjective e := by
    intro t
    obtain ⟨z,hz⟩ := maximalBlock_of_enlargement hc hd eqd t
    exact ⟨z,Subtype.ext ((he z).trans hz)⟩
  exact ⟨Equiv.ofBijective e ⟨inj,sur⟩,he⟩

theorem pairRefs_unchanged {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (z : Unchanged a b)
    {t : Fin k} (ht : t ∈ z.val.val) : pairRefs C a b i j t = C t := by
  have ha : t ∉ a.val := fun h => z.property.1 (maxBlock_eq_of_common_index hc z.val a ht h)
  have hb : t ∉ b.val := fun h => z.property.2 (maxBlock_eq_of_common_index hc z.val b ht h)
  cases i <;> cases j <;> simp [pairRefs,overwriteBlock,ha,hb]

structure Decomposition (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (r : Virtual (k+2)) where
  s : Space (k+2)
  z : MaxBlock C → Virtual (k+2)
  local_mem : ∀ j, z j ∈ blockVirtual (blockSpace C j.val)
  zero_moment : ∀ j : Unchanged a b, blockIntegral (ξ j) (z j.val) = 0
  expansion : virtualTrace _ r = lin _ s + ∑ j, virtualTrace _ (z j)

theorem split_replacement {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (ξ : Unchanged a b → Area (k+2))
    (hin : ∀ i, IsIntrinsicArea C i.val.val (blockSpace C i.val.val) (ξ i))
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) (r : Virtual (k+2))
    (hr : exactExpression (pairRefs C a b i j) (eval r)) : Nonempty (Decomposition C a b ξ r) := by
  classical
  let D := pairRefs C a b i j
  obtain ⟨e,he⟩ := pairBlocks_equiv hc a b i j
  obtain ⟨s,χ,hχ,hf⟩ := hr
  let E := blockSpace C
  have spaces (t : MaxBlock C) : blockSpace D (e t).val = E t.val := by
    rw [he]; exact (pairRefs_spaces hc a b i j).2 t
  have old (t : Unchanged a b) : Degenerate C t.val (χ (e t.val)) := by
    have ip (K : Body (k+2)) : intrinsic D (e t.val) K = intrinsic C t.val K := by
      unfold intrinsic
      rw [spaces,he]
      exact intrinsicFor_congr (fun _ hm => pairRefs_unchanged hc a b i j t hm) _ _
    obtain ⟨K,L,hK,hL,hKL,hfun⟩ := hχ (e t.val)
    rw [spaces t.val] at hK hL
    exact ⟨K,L,hK,hL,(ip K).symm.trans (hKL.trans (ip L)),hfun⟩
  have step (t : MaxBlock C) : ∃ z ∈ blockVirtual (E t.val), eval z = χ (e t) ∧
      ∀ h : t ≠ a ∧ t ≠ b, blockIntegral (ξ ⟨t,h⟩) z = 0 := by
    obtain ⟨z,hz,eq⟩ := degenerate_lift (hχ (e t))
    refine ⟨z,spaces t ▸ hz,eq,?_⟩
    intro h
    let ψ := virtualTrace _ z
    have hh : Degenerate C t ψ := by
      change Degenerate C t (eval z)
      rw [eq]
      exact old ⟨t,h⟩
    obtain ⟨v,hv,heval⟩ := (mem_component_iff (hin ⟨t,h⟩) ψ).mpr hh
    have ze : eval v = eval z := congrArg DFunLike.coe heval
    change (∫ x, eval z x ∂(ξ ⟨t,h⟩ : Measure _)) = 0
    rw [← ze]
    exact hv.2
  choose z hz heval hm using step
  refine ⟨⟨s,z,hz,fun t => hm t.val t.property,?_⟩⟩
  ext u
  change eval r u = _
  rw [hf]
  simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply]
  change linearFn s u + _ = linearFn s u + ∑ t, eval (z t) u
  simp only [heval]
  rw [Equiv.sum_comp e (fun t => χ t u)]

end AFStability.Gluing
