import AFStability.QuantitativeBase
import AFStability.GluingCase

/-! Choosing inner polytopes outside the exceptional block and applying
Proposition 1.9 after inserting an arbitrary bounded centered polytope. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Quantitative Set
variable {k : ℕ}

theorem one_block_inner_family {C : Refs k} (hc : Critical C) (a : MaxBlock C) (center : centeredRefs C)
    (others : ∀ b : MaxBlock C, b ≠ a → ∀ i ∈ b.val, isPoly (C i)) :
    ∃ P : Refs k, Critical P ∧ centeredRefs P ∧
      (∀ i, P i ≤ C i ∧ direction (P i) = direction (C i)) ∧
      (∀ i ∉ a.val, isPoly (P i)) ∧ (∀ b : MaxBlock C, ∀ i ∈ b.val, P i = C i) := by
  obtain ⟨H⟩ := innerFamily_exists C (fun i _ => center i) (ε := fun _ => 1) (fun _ => zero_lt_one)
  let P (i : Fin k) := if i ∈ a.val then C i else H.P i
  have same (i) : direction (P i) = direction (C i) := by
    by_cases h : i ∈ a.val <;> simp [P,h,H.dir]
  have pc : Critical P := by
    intro s hs
    have e : blockSpace P s = blockSpace C s := by simp [blockSpace,same]
    rw [e]; exact hc s hs
  refine ⟨P,pc,fun i => ?_,fun i => ⟨?_,same i⟩,fun i hi => by simpa [P,hi] using H.polyP i,?_⟩
  · by_cases hi : i ∈ a.val
    · simpa [P,hi] using center i
    · by_cases hp : isPoly (C i)
      · simpa [P,hi,H.fixed i hp] using center i
      · simpa [P,hi] using H.zero i hp
  · by_cases hi : i ∈ a.val
    · simp [P,hi]
    · simpa [P,hi] using (H.inner 0 i).trans (H.outer 0 i)
  · intro b i hi
    by_cases ha : i ∈ a.val
    · simp [P,ha]
    · have hba : b ≠ a := fun e => ha (e ▸ hi)
      simp [P,ha,H.fixed i (others b hba i hi)]

theorem inserted_stability {C P : Refs k} (hc : Critical C) (a : MaxBlock C)
    (center : centeredRefs P) (inner : ∀ i, P i ≤ C i ∧ direction (P i) = direction (C i))
    (poly : ∀ i ∉ a.val, isPoly (P i)) (blocks : ∀ b : MaxBlock C, ∀ i ∈ b.val, P i = C i)
    (A : Body (k+2)) (full : direction A = blockSpace C a.val) (hA : isPoly A)
    (h0 : (0 : Space (k+2)) ∈ A.carrier) {M D K : ℝ} (hM : 1 ≤ M)
    (hC : ∀ i, C i ≤ M • ball _) (bound : A ≤ M • ball _)
    (hD : 0 < D) (floor : LowerFloor (overwriteBlock P a A) D)
    (hK : 0 ≤ K) (base : HoldsWith (overwriteBlock P a A) K) :
    HoldsWith (overwriteBlock C a A) (replacementFactor k M D * (1+K)) := by
  let T := overwriteBlock P a A
  let U := overwriteBlock C a A
  have g : ∀ i, direction (C i) ≤ direction (P i) := fun i => (inner i).2.ge
  have fx (b : MaxBlock C) : blockSpace P b.val = blockSpace C b.val := by
    apply iSup_congr
    intro i
    apply iSup_congr
    intro hi
    rw [blocks b i hi]
  have geom := overwrite_geometry hc g fx a full
  have grow (s) : Module.finrank ℝ (blockSpace C s) ≤ Module.finrank ℝ (blockSpace T s) :=
    Submodule.finrank_mono (iSup₂_mono fun i _ => geom.1 i)
  have hcT := critical_of_blockDimensions_le hc grow
  have inc : Enlarges T U := by
    constructor
    · intro i
      by_cases hi : i ∈ a.val <;> simp [T,U,overwriteBlock,hi,(inner i).1]
    · intro b i hi
      obtain ⟨b₀,hb⟩ := maximalBlock_of_enlargement hc grow (fun j =>
        congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (geom.2 j)) b
      by_cases ha : i ∈ a.val <;> simp [T,U,overwriteBlock,ha,blocks b₀ i (hb ▸ hi)]
  apply propositionOneNine T U hcT _ _ inc hM hD floor _ hK base
  · intro i; by_cases h : i ∈ a.val <;> simp [T,overwriteBlock,h,hA,poly i]
  · intro i; by_cases h : i ∈ a.val <;> simp [T,overwriteBlock,h,h0,center i]
  · intro i
    by_cases h : i ∈ a.val
    · simpa [U,overwriteBlock,h] using bound
    · simpa [U,overwriteBlock,h] using hC i

end AFStability.OneBlock
