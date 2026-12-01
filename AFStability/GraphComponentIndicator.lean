import AFStability.GraphComponentCells

/-! Simultaneous interpolation of a connected-component indicator in one
fiber while vanishing on the equator and on every other fiber. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

/-- Relative to a distinguished chart, a face is cut out by its homogeneous
normal-fan inequalities. The input `exactCell` is an equality of geometric
sets, not an interpolation or a connectivity hypothesis. -/
theorem component_indicator {I : Type*} [Fintype I] (E : Submodule ℝ (Space n))
    (atoms : Finset (Dir n)) (intrinsic : ∀ u ∈ atoms, (u : Space n) ∈ E)
    (v : Dir n) (hv : v ∈ atoms) (piece : I → StraightPiece n) (rows : I → Finset (Space n))
    (perp : ∀ i, (piece i).carrier ⊆ (Eᗮ : Set (Space n)))
    (exactCell : ∀ i x, x ∈ Eᗮ → (x ∈ (piece i).carrier ↔ rowLoss (rows i) (v.val+x) = 0))
    (selected : Finset I) (separate : ∀ i ∈ selected, ∀ j ∉ selected, Disjoint (piece i).carrier (piece j).carrier) :
    ∃ z : Virtual n,
      (∀ i ∈ selected, ∀ x ∈ (piece i).carrier, homogeneousEval z (v.val+x) = 1) ∧
      (∀ i ∉ selected, ∀ x ∈ (piece i).carrier, homogeneousEval z (v.val+x) = 0) ∧
      (∀ u ∈ atoms, u ≠ v → ∀ x ∈ Eᗮ, homogeneousEval z (u.val+x) = 0) ∧
      (∀ x ∈ Eᗮ, homogeneousEval z x = 0) := by
  classical
  obtain ⟨cap,_,hcap,heq⟩ := intrinsic_chart_interpolation E atoms intrinsic
    (fun u => if u = v then (1:ℝ) else 0)
  have cap_one (i) (x) (hx : x ∈ (piece i).carrier) : homogeneousEval cap (v.val+x) = 1 := by
    simpa using hcap v hv x (perp i hx)
  let J := {j : I // j ∉ selected}
  have positive (i : ↥selected) (j : J) : ∃ δ > 0, ∀ x ∈ (piece j.val).carrier,
      δ ≤ rowLoss (rows i.val) (v.val+x) := by
    apply StraightPiece.positive_loss
    intro x hx hzero
    exact Set.disjoint_left.mp (separate _ i.property _ j.property)
      ((exactCell i.val _ (perp _ hx)).mpr hzero) hx
  choose δ hδ hbound using positive
  let K (i : ↥selected) := ∑ j : J, (δ i j)⁻¹
  have Kpos i : 0 ≤ K i := Finset.sum_nonneg (fun j _ => (inv_pos.mpr (hδ i j)).le)
  choose f hf using fun i : ↥selected => rowLoss_virtual (rows i.val)
  choose cutoff cut using fun i : ↥selected => homogeneous_positive_part (cap-K i • f i)
  let s : Virtual n := ∑ i : ↥selected, cutoff i
  have hs (x : Space n) : homogeneousEval s x = ∑ i : ↥selected,
      max (homogeneousEval cap x - K i * rowLoss (rows i.val) x) 0 := by
    simp only [s,map_sum,Finset.sum_apply,cut,map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,smul_eq_mul,hf]
  obtain ⟨surplus,hplus⟩ := homogeneous_positive_part (cap-s)
  let z := cap-surplus
  have hz (x : Space n) : homogeneousEval z x = min (homogeneousEval cap x) (homogeneousEval s x) := by
    simp only [z,map_sub,Pi.sub_apply,hplus]
    rw [min_def,max_def]
    split <;> split <;> linarith
  have vanished (x : Space n) (hc : homogeneousEval cap x = 0) : homogeneousEval z x = 0 := by
    rw [hz,hc,min_eq_left]
    rw [hs]
    exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨z,?_,?_,?_,fun x hx => vanished _ (heq x hx)⟩
  · intro j hj x hx
    let i : ↥selected := ⟨j,hj⟩
    have he := (exactCell j x (perp j hx)).mp hx
    rw [hz,cap_one _ _ hx,min_eq_left]
    rw [hs]
    have hi := Finset.single_le_sum (s := Finset.univ)
      (f := fun i : ↥selected => max (homogeneousEval cap (v.val+x) - K i * rowLoss (rows i.val) (v.val+x)) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    simpa only [i,he,mul_zero,sub_zero,cap_one _ _ hx,max_eq_left zero_le_one] using hi
  · intro j hj x hx
    let j' : J := ⟨j,hj⟩
    have he (i : ↥selected) : 1 ≤ K i * rowLoss (rows i.val) (v.val+x) := by
      have hb : (δ i j')⁻¹ ≤ K i := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun a : J => (δ i a)⁻¹) (fun a _ => (inv_pos.mpr (hδ i a)).le) (Finset.mem_univ j')
      have h := mul_le_mul hb (hbound i j' x hx) (hδ i j').le (Kpos i)
      simpa only [inv_mul_cancel₀ (hδ i j').ne'] using h
    have H : homogeneousEval s (v.val+x) = 0 := by
      rw [hs]
      apply Finset.sum_eq_zero
      intro i _
      rw [cap_one _ _ hx,max_eq_right (sub_nonpos.mpr (he i))]
    rw [hz,H,cap_one _ _ hx,min_eq_right zero_le_one]
  · intro u hu huv x hx
    exact vanished _ (by simpa [huv] using hcap u hu x hx)

end AFStability.Graph
