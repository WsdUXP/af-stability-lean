import AFStability.Statement
import AFPart2.BlockVariation

noncomputable section
namespace AFStability
open AFPart2.Geometry
variable {k : ℕ}

noncomputable def exceptional (C : Refs k) : Finset (Finset (Fin k)) := by
  classical
  exact Finset.univ.filter fun s => (∃ a : MaxBlock C, a.val = s) ∧ ∃ i ∈ s, ¬ isPoly (C i)

theorem mem_exceptional (C : Refs k) (s : Finset (Fin k)) :
    s ∈ exceptional C ↔ (∃ a : MaxBlock C, a.val = s) ∧ ∃ i ∈ s, ¬ isPoly (C i) := by
  classical
  simp [exceptional]

theorem overwrite_geometry {C D : Refs k} (hc : Critical C)
    (grow : ∀ i, direction (C i) ≤ direction (D i))
    (fixed : ∀ b : MaxBlock C, blockSpace D b.val = blockSpace C b.val)
    (a : MaxBlock C) {A : Body (k+2)} (hA : direction A = blockSpace C a.val) :
    (∀ i, direction (C i) ≤ direction (overwriteBlock D a A i)) ∧
    (∀ b : MaxBlock C, blockSpace (overwriteBlock D a A) b.val = blockSpace C b.val) := by
  classical
  have grow' (i) : direction (C i) ≤ direction (overwriteBlock D a A i) := by
    by_cases hi : i ∈ a.val
    · rw [overwriteBlock, if_pos hi, hA]
      exact le_iSup₂_of_le i hi le_rfl
    · simpa [overwriteBlock,hi] using grow i
  refine ⟨grow', fun b => le_antisymm ?_ (iSup₂_mono fun i _ => grow' i)⟩
  apply iSup₂_le
  intro i hi
  by_cases ha : i ∈ a.val
  · have hab := maxBlock_eq_of_common_index hc a b ha hi
    subst b
    rw [overwriteBlock,if_pos ha,hA]
  · rw [overwriteBlock,if_neg ha,←fixed]
    exact le_iSup₂_of_le i hi le_rfl

theorem exceptional_subset {C D : Refs k} (hc : Critical C)
    (grow : ∀ i, direction (C i) ≤ direction (D i))
    (fixed : ∀ b : MaxBlock C, blockSpace D b.val = blockSpace C b.val)
    (hp : ∀ i, isPoly (C i) → isPoly (D i)) :
    Critical D ∧ exceptional D ⊆ exceptional C := by
  have dim (t) := Submodule.finrank_mono (iSup₂_mono (fun i (_ : i ∈ t) => grow i) :
    blockSpace C t ≤ blockSpace D t)
  refine ⟨critical_of_blockDimensions_le hc dim, ?_⟩
  intro s hs
  obtain ⟨⟨b,rfl⟩,i,hi,hn⟩ := (mem_exceptional D s).mp hs
  obtain ⟨a,ha⟩ := maximalBlock_of_enlargement hc dim
    (fun c => congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (fixed c)) b
  exact (mem_exceptional C _).mpr ⟨⟨a,ha⟩,i,hi,fun h => hn (hp i h)⟩

private theorem poly_overwrite (D : Refs k) {C : Refs k} (a : MaxBlock C)
    {A : Body (k+2)} (hA : isPoly A) (i : Fin k) (hi : isPoly (D i)) :
    isPoly (overwriteBlock D a A i) := by
  by_cases h : i ∈ a.val
  · simpa only [overwriteBlock,if_pos h] using hA
  · simpa only [overwriteBlock,if_neg h] using hi

theorem count_decreases {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (ha : a.val ∈ exceptional C) (A : Body (k+2)) (hA : isPoly A)
    (hd : direction A = blockSpace C a.val) :
    Critical (overwriteBlock C a A) ∧
    (exceptional (overwriteBlock C a A)).card < (exceptional C).card := by
  have h := overwrite_geometry hc (fun _ => le_rfl) (fun _ => rfl) a hd
  obtain ⟨hc',hsub⟩ := exceptional_subset hc h.1 h.2 (poly_overwrite C a hA)
  refine ⟨hc', Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => ?_⟩)⟩
  have hm' : a.val ∈ exceptional (overwriteBlock C a A) := he.symm ▸ ha
  obtain ⟨_,i,hi,hn⟩ := (mem_exceptional _ _).mp hm'
  exact hn (by simpa [overwriteBlock,hi] using hA)

theorem double_count_decreases {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (ha : a.val ∈ exceptional C) (A B : Body (k+2)) (hA : isPoly A) (hB : isPoly B)
    (hdA : direction A = blockSpace C a.val) (hdB : direction B = blockSpace C b.val) :
    let D := overwriteBlock (overwriteBlock C a A) b B
    Critical D ∧ (exceptional D).card < (exceptional C).card := by
  dsimp only
  have h := overwrite_geometry hc (fun _ => le_rfl) (fun _ => rfl) a hdA
  have hh := overwrite_geometry hc h.1 h.2 b hdB
  obtain ⟨hc',hs⟩ := exceptional_subset hc hh.1 hh.2 (fun i hi =>
    poly_overwrite _ b hB i (poly_overwrite _ a hA i hi))
  refine ⟨hc', Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun he => ?_⟩)⟩
  obtain ⟨_,i,hi,hn⟩ := (mem_exceptional _ _).mp (he.symm ▸ ha)
  exact hn (poly_overwrite _ b hB i (by simpa [overwriteBlock,hi] using hA))

/-- Strong induction in the final paragraph of §2. The induction hypothesis
is available at each individual full-dimensional polytopal replacement. -/
theorem theoremOne_of_replacement_step
    (base : ∀ k (C : Refs k), Critical C → (exceptional C).card ≤ 1 → Stable C)
    (step : ∀ k (C : Refs k), Critical C → ∀ a b : MaxBlock C,
      a ≠ b → a.val ∈ exceptional C → b.val ∈ exceptional C →
      (∀ D : Refs k, Critical D → (exceptional D).card < (exceptional C).card → Stable D) →
      Stable C) : TheoremOne := by
  classical
  intro k C hC
  generalize he : (exceptional C).card = m
  induction m using Nat.strong_induction_on generalizing C with
  | h m ih =>
    by_cases hm : m ≤ 1
    · exact base k C hC (he ▸ hm)
    have hcard : 1 < (exceptional C).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨⟨a,rfl⟩,_⟩ := (mem_exceptional C _).mp hx
    obtain ⟨⟨b,rfl⟩,_⟩ := (mem_exceptional C _).mp hy
    exact step k C hC a b (fun h => hxy (congrArg Subtype.val h)) hx hy
      (fun D hD hlt => ih _ (hlt.trans_le he.le) D hD rfl)

end AFStability
