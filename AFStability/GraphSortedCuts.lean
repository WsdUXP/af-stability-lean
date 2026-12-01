import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Consecutive cuts of a finite set of angular parameters in a closed arc. -/
noncomputable section
namespace AFStability.Graph
open Set

structure SortedCuts (S : Finset ℝ) (L : ℝ) where
  count : ℕ
  cut : ℕ → ℝ
  initial : cut 0 = 0
  last : cut count = L
  node : ∀ i ≤ count, cut i ∈ S
  strict : ∀ i < count, cut i < cut (i+1)
  gap : ∀ i < count, ∀ t ∈ S, cut i < t → t < cut (i+1) → False

theorem sortedCuts_exists (S : Finset ℝ) {L : ℝ} (hz : 0 ∈ S) (hl : L ∈ S)
    (bounds : ∀ t ∈ S, t ∈ Icc 0 L) : Nonempty (SortedCuts S L) := by
  classical
  let N := S.card-1
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨0,hz⟩
  have top : N+1 = S.card := by dsimp [N]; omega
  let f := S.orderIsoOfFin (rfl : S.card=S.card)
  let c (i : ℕ) := if h : i < S.card then (f ⟨i,h⟩).val else L
  have atNode (i : Fin S.card) : c i.val = (f i).val := dif_pos i.isLt
  have cover (t : ℝ) (ht : t ∈ S) : ∃ i : Fin S.card, c i.val = t := ⟨f.symm ⟨t,ht⟩,by simp [atNode]⟩
  have inc (i j : Fin S.card) : c i.val < c j.val ↔ i < j := by
    rw [atNode,atNode]
    exact f.lt_iff_lt
  have le (i j : Fin S.card) : c i.val ≤ c j.val ↔ i ≤ j := by
    rw [atNode,atNode]
    exact f.le_iff_le
  have mem (i : ℕ) (h : i ≤ N) : c i ∈ S := by
    let j : Fin S.card := ⟨i,by omega⟩
    exact (atNode j).symm ▸ (f j).property
  refine ⟨⟨N,c,?_,?_,mem,?_,?_⟩⟩
  · obtain ⟨j,hj⟩ := cover 0 hz
    exact le_antisymm (hj ▸ (le ⟨0,pos⟩ j).mpr (Nat.zero_le _)) (bounds _ (mem 0 (Nat.zero_le _))).1
  · obtain ⟨j,hj⟩ := cover L hl
    let q : Fin S.card := ⟨N,by omega⟩
    have hjq : j ≤ q := by change j.val ≤ N; have := j.isLt; omega
    exact le_antisymm (bounds _ (mem N le_rfl)).2 (hj ▸ (le j q).mpr hjq)
  · intro i hi
    exact (inc ⟨i,by omega⟩ ⟨i+1,by omega⟩).mpr (Nat.lt_succ_self _)
  · intro i hi t ht ha hb
    obtain ⟨j,rfl⟩ := cover t ht
    have p := (inc ⟨i,by omega⟩ j).mp ha
    have q := (inc j ⟨i+1,by omega⟩).mp hb
    change i < j.val at p
    change j.val < i+1 at q
    omega

/-- If the midpoint of a gap lies inside another edge with no third node,
the endpoints of that edge are exactly the endpoints of the gap. -/
theorem endpoints_of_gap {S : Finset ℝ} {a b p q : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hp : p ∈ S) (hq : q ∈ S) (ab : a < b) (gap : ∀ t ∈ S, a < t → t < b → False)
    (left : p < (a+b)/2) (right : (a+b)/2 < q)
    (noThird : ∀ t ∈ S, p ≤ t → t ≤ q → t = p ∨ t = q) : p = a ∧ q = b := by
  have pa : p ≤ a := le_of_not_gt (fun h => gap _ hp h (by linarith))
  have bq : b ≤ q := le_of_not_gt (fun h => gap _ hq (by linarith) h)
  obtain h|h := noThird _ ha pa (ab.le.trans bq)
  · obtain h'|h' := noThird _ hb (pa.trans ab.le) bq
    · linarith
    · exact ⟨h.symm,h'.symm⟩
  · linarith

end AFStability.Graph
