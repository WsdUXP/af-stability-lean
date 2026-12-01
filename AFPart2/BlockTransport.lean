import AFPart2.Endgame
import AFPart2.Stages

/-! Exact expressions transfer across reference collections with unchanged
maximal blocks. This discharges the kernel assumption in the backward stage. -/
noncomputable section
open Set
namespace AFPart2.Geometry
variable {k : ℕ} {C D : Refs k}

def maxBlockEquiv (h : sameBlocks C D) : MaxBlock C ≃ MaxBlock D where
  toFun a := (h.1 a).choose
  invFun b := (h.2.1 b).choose
  left_inv a := Subtype.ext (((h.2.1 ((h.1 a).choose)).choose_spec).trans (h.1 a).choose_spec)
  right_inv b := Subtype.ext (((h.1 ((h.2.1 b).choose)).choose_spec).trans (h.2.1 b).choose_spec)

@[simp] theorem maxBlockEquiv_val (h : sameBlocks C D) (a : MaxBlock C) :
    (maxBlockEquiv h a).val = a.val := (h.1 a).choose_spec

theorem fixed_blockSpace_eq (h : sameBlocks C D) (a : MaxBlock C) :
    blockSpace D (maxBlockEquiv h a).val = blockSpace C a.val := by
  rw [maxBlockEquiv_val]
  apply iSup_congr
  intro i
  exact iSup_congr fun hi => congrArg direction (h.2.2 a i hi).symm

theorem intrinsicFor_eq_on_block {s : Finset (Fin k)} (h : ∀ i ∈ s, C i = D i)
    (E : Submodule ℝ (Space (k+2))) (K : Body (k+2)) :
    intrinsicFor C s E K = intrinsicFor D s E K :=
  intrinsicFor_congr h E K

theorem degenerate_equiv (h : sameBlocks C D) (a : MaxBlock C) (f : Sph k) :
    Degenerate C a f ↔ Degenerate D (maxBlockEquiv h a) f := by
  have hin (K) : intrinsic D (maxBlockEquiv h a) K = intrinsic C a K := by
    unfold intrinsic
    rw [fixed_blockSpace_eq h a, maxBlockEquiv_val]
    exact (intrinsicFor_eq_on_block (h.2.2 a) _ _).symm
  simp only [Degenerate, fixed_blockSpace_eq h a, hin]

theorem exactExpression_of_sameBlocks (h : sameBlocks C D) {f : Sph k} (hf : exactExpression C f) :
    exactExpression D f := by
  obtain ⟨s,χ,hd,he⟩ := hf
  let e := maxBlockEquiv h
  refine ⟨s, fun b => χ (e.symm b), ?_, ?_⟩
  · intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    simpa using (degenerate_equiv h a _).mp (hd a)
  · intro u
    rw [he u]
    exact congrArg _ (Equiv.sum_comp e.symm (fun a => χ a u)).symm

/-- Every representative used in every backward step lies in the new radical. -/
theorem exactExpression_radical_of_sameBlocks (h : sameBlocks C D) {μ : Area (k+2)}
    (bg : Background D μ) (r : Virtual (k+2)) (hr : exactExpression C (eval r)) :
    AFPart2.inRadical (form D) r := by
  obtain ⟨s,χ,hχ,he⟩ := exactExpression_of_sameBlocks h hr
  exact radical_of_represented bg ⟨s, χ, hχ, fun u _ => he u⟩

end AFPart2.Geometry
