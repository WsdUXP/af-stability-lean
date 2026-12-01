import AFStability.GraphSortedCuts

noncomputable section
namespace AFStability.Graph
open Set
namespace SortedCuts
variable {S : Finset ℝ} {L : ℝ} (c : SortedCuts S L)

theorem indexStrict {i j : ℕ} (h : i < j) (hj : j ≤ c.count) : c.cut i < c.cut j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · exact e ▸ c.strict j (by omega)
    · exact (ih (by omega) (by omega)).trans (c.strict j (by omega))

theorem indexInjective {i j : ℕ} (hi : i ≤ c.count) (hj : j ≤ c.count) (eq : c.cut i = c.cut j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((c.indexStrict h hj).ne eq).elim
  · exact h
  · exact ((c.indexStrict h hi).ne eq.symm).elim

theorem covers {t : ℝ} (ht : t ∈ Icc 0 L) (notNode : t ∉ S) :
    ∃ i : Fin c.count, c.cut i.val < t ∧ t < c.cut (i.val+1) := by
  classical
  have tL : t < L := lt_of_le_of_ne ht.2 (fun h => notNode (h.symm ▸ (c.last ▸ (c.node c.count le_rfl))))
  have ex : ∃ j : ℕ, j ≤ c.count ∧ t < c.cut j := ⟨c.count,le_rfl,c.last.symm ▸ tL⟩
  let j := Nat.find ex
  have hj : j ≤ c.count ∧ t < c.cut j := Nat.find_spec ex
  have jpos : j ≠ 0 := by
    intro e
    simpa [e,c.initial,not_lt.mpr ht.1] using hj.2
  obtain ⟨i,ei⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have hi : i < c.count := by omega
  refine ⟨⟨i,hi⟩,?_,ei ▸ hj.2⟩
  have notLess : ¬ t < c.cut i := fun h =>
    (Nat.find_min ex (show i < j by omega)) ⟨hi.le,h⟩
  exact lt_of_le_of_ne (le_of_not_gt notLess) (fun e => notNode (e ▸ c.node i hi.le))

end SortedCuts
end AFStability.Graph
