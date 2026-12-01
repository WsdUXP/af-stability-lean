import AFPart2.Geometry
import Mathlib.Tactic.Ring

/-! Swapping two body arguments of the polarized volume simply permutes the
subsets in its defining sum. This gives symmetry on all formal virtual bodies. -/

open Set Finset MeasureTheory
open scoped Pointwise BigOperators
noncomputable section

namespace AFPart2.Geometry

theorem polarization_swap {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (K L : Set E) (r : List (Set E)) :
    polarization μ (K :: L :: r) = polarization μ (L :: K :: r) := by
  classical
  let I := Fin (r.length+2)
  let e : Equiv.Perm I := Equiv.swap 0 (0 : Fin (r.length+1)).succ
  have hget (i : I) : (K :: L :: r).get (e i) = (L :: K :: r).get i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (K :: L :: r).get (Equiv.swap _ _ 0) = _
      rw [Equiv.swap_apply_left]
      rfl
    · refine Fin.cases ?_ (fun i => ?_) j
      · change (K :: L :: r).get (Equiv.swap _ _ (0 : Fin (r.length+1)).succ) = _
        rw [Equiv.swap_apply_right]
        rfl
      · have hn : i.succ.succ ≠ (0 : Fin (r.length+1)).succ := fun h => i.succ_ne_zero (Fin.succ_inj.mp h)
        change (K :: L :: r).get (Equiv.swap _ _ i.succ.succ) = _
        rw [Equiv.swap_apply_of_ne_of_ne i.succ.succ_ne_zero hn]
        rfl
  let w := fun (a : List (Set E)) (s : Finset (Fin a.length)) =>
    (-1 : ℝ) ^ (a.length - s.card) * (μ (∑ i ∈ s, a.get i)).toReal
  unfold polarization
  simp only [Finset.powerset_univ]
  congr 1
  change (∑ s : Finset I, w (K::L::r) s) = ∑ s : Finset I, w (L::K::r) s
  calc
    _ = ∑ s : Finset I, w (K::L::r) (e.finsetCongr s) := (e.finsetCongr.sum_comp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      change w (K::L::r) (s.map e.toEmbedding) = w (L::K::r) s
      simp only [w, Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding, hget, List.length_cons]
      rfl

/-- Symmetry of the ordinary mixed volume in its first two positions. -/
theorem mv_symm {k : ℕ} (C : Refs k) (K L : Body (k+2)) : mv C K L = mv C L K :=
  polarization_swap _ _ _ _

/-- Symmetry of the pairing on the entire free space, including combinations
that have different support-function representatives. -/
theorem form_symm {k : ℕ} (C : Refs k) (f g : Virtual (k+2)) : form C f g = form C g f := by
  have hf : form C = (form C).flip := by
    apply Finsupp.lhom_ext
    intro x a
    apply Finsupp.lhom_ext
    intro y b
    change form C (Finsupp.single x a) (Finsupp.single y b) =
      form C (Finsupp.single y b) (Finsupp.single x a)
    simp [form, mv_symm C x y]
    ring
  exact congrArg (fun q : LinearMap.BilinForm ℝ _ => q f g) hf

end AFPart2.Geometry
