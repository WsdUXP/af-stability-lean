import AFPart2.HausdorffError
import AFPart2.ClassicalReduction

/-! # Symmetry and monotonicity in reference arguments

All slot laws in the initial Hausdorff estimate follow from the ordinary
mixed-area representation on convex bodies. The finite-difference definition
of volume is used to move a reference argument into the first position. -/

open Set Finset MeasureTheory
open scoped Pointwise BigOperators
noncomputable section

namespace AFPart2.Geometry
variable {k : ℕ}

def indexPolar {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype I]
    (μ : Measure E) (m : ℕ) (f : I → Set E) : ℝ := by
  classical
  exact (∑ s : Finset I, (-1 : ℝ)^(m-s.card)*(μ (∑ i ∈ s, f i)).toReal)/(m.factorial:ℝ)

theorem indexPolar_congr {E I J : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype I] [Fintype J] (μ : Measure E) (m : ℕ) (e : J ≃ I) (f : I → Set E) (g : J → Set E)
    (h : ∀ i, f (e i) = g i) : indexPolar μ m f = indexPolar μ m g := by
  classical
  let w (s : Finset I) := (-1:ℝ)^(m-s.card)*(μ (∑ i ∈ s, f i)).toReal
  unfold indexPolar
  congr 1
  change (∑ s, w s) = _
  rw [← e.finsetCongr.sum_comp w]
  apply Finset.sum_congr rfl
  intro s _
  change w (s.map e.toEmbedding) = _
  simp [w,Finset.sum_map,h]

theorem ofFn_indexPolar {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (m : ℕ) (f : Fin m → Set E) :
    polarization μ (List.ofFn f) = indexPolar μ m f := by
  classical
  let a := List.ofFn f
  have hl : a.length = m := List.length_ofFn
  let e : Fin m ≃ Fin a.length := finCongr hl.symm
  have he (i : Fin m) : a.get (e i) = f i := by simp [a,e]
  calc
    _ = indexPolar μ a.length a.get := by simp [polarization,indexPolar,a]
    _ = indexPolar μ a.length f := indexPolar_congr μ a.length e a.get f he
    _ = _ := by rw [hl]

private def referenceTuple (C : Refs k) (X Y : Body (k+2)) : Fin (k+2) → Set (Space (k+2)) :=
  Fin.cons X.carrier (Fin.cons Y.carrier (fun i => (C i).carrier))

private theorem mv_index (C : Refs k) (X Y : Body (k+2)) :
    mv C X Y = indexPolar volume (k+2) (referenceTuple C X Y) := by
  rw [← ofFn_indexPolar]
  simp [mv,referenceTuple]

/-- Exchange a chosen reference body with the first free argument. -/
theorem mv_exchange_ref (C : Refs k) (X Y : Body (k+2)) (i : Fin k) :
    mv C X Y = mv (Function.update C i X) (C i) Y := by
  classical
  rw [mv_index, mv_index]
  let e : Equiv.Perm (Fin (k+2)) := Equiv.swap 0 i.succ.succ
  apply indexPolar_congr _ _ e
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · change referenceTuple C X Y (Equiv.swap _ _ 0) = _
    rw [Equiv.swap_apply_left]
    simp [referenceTuple]
  · refine Fin.cases ?_ (fun j => ?_) l
    · have hn : (0 : Fin (k+1)).succ ≠ i.succ.succ := fun h => i.succ_ne_zero (Fin.succ_inj.mp h.symm)
      change referenceTuple C X Y (Equiv.swap _ _ (0 : Fin (k+1)).succ) = _
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hn]
      simp [referenceTuple]
    · by_cases hh : j=i
      · subst j
        change referenceTuple C X Y (Equiv.swap _ _ i.succ.succ) = _
        rw [Equiv.swap_apply_right]
        simp [referenceTuple]
      · have hn : j.succ.succ ≠ i.succ.succ := fun h => hh (Fin.succ_inj.mp (Fin.succ_inj.mp h))
        change referenceTuple C X Y (Equiv.swap _ _ j.succ.succ) = _
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hn]
        simp [referenceTuple,Function.update_of_ne hh]

private theorem exchange_update (C : Refs k) (i : Fin k) (Z X Y : Body (k+2)) :
    mv (Function.update C i Z) X Y = mv (Function.update C i X) Z Y := by
  simpa using mv_exchange_ref (Function.update C i Z) X Y i

private theorem first_mono {C : Refs k} {Y : Body (k+2)} {ν : Area (k+2)}
    (hν : IsArea C Y ν) {X X' : Body (k+2)} (h : X ≤ X') : mv C X Y ≤ mv C X' Y := by
  have hh (u : Dir (k+2)) : supportFn X u ≤ supportFn X' u := by
    obtain ⟨x,hx,he⟩ := exists_supportPoint X u
    rw [← he]
    exact inner_le_supportFn X' u (h hx)
  have hX : Integrable (supportFn X) (ν : Measure (Dir (k+2))) := by simpa using integrable_eval (atom X) ν
  have hY : Integrable (supportFn X') (ν : Measure (Dir (k+2))) := by simpa using integrable_eval (atom X') ν
  have hi := integral_mono hX hY hh
  rw [hν X,hν X'] at hi
  exact le_of_mul_le_mul_left hi (by positivity)

theorem referenceSlotLaws_of_areas (areas : ∀ (C : Refs k) (Y : Body (k+2)), ∃ ν, IsArea C Y ν) :
    ReferenceSlotLaws k := by
  classical
  have mono1 (C : Refs k) (Y : Body (k+2)) {X X'} (h : X ≤ X') : mv C X Y ≤ mv C X' Y := by
    obtain ⟨ν,hν⟩ := areas C Y
    exact first_mono hν h
  constructor
  · intro C D X Y X' Y' hCD hX hY
    let mix (s : Finset (Fin k)) := fun j => if j ∈ s then D j else C j
    have increasing (s : Finset (Fin k)) : mv C X Y ≤ mv (mix s) X Y := by
      induction s using Finset.induction_on with
      | empty => simp [mix]
      | @insert i s hi ih =>
        have hc : Function.update (mix s) i (C i) = mix s := by
          funext j
          by_cases h : j=i
          · subst j; simp [mix,hi]
          · simp [mix,h,Function.update_of_ne]
        have hd : Function.update (mix s) i (D i) = mix (insert i s) := by
          funext j
          by_cases h : j=i
          · subst j; simp [mix]
          · simp [mix,h,Function.update_of_ne]
        apply ih.trans
        have hstep : mv (Function.update (mix s) i (C i)) X Y ≤ mv (Function.update (mix s) i (D i)) X Y := by
          rw [exchange_update (mix s) i (C i) X Y, exchange_update (mix s) i (D i) X Y]
          exact mono1 (Function.update (mix s) i X) Y (hCD i)
        simpa only [hc,hd] using hstep
    have h₁ : mv C X Y ≤ mv D X Y := by simpa [mix] using increasing Finset.univ
    refine h₁.trans ((mono1 D Y hX).trans ?_)
    rw [mv_symm D X' Y,mv_symm D X' Y']
    exact mono1 D X' hY
  · intro C i Z X Y t ht
    obtain ⟨ν,hν⟩ := areas (Function.update C i X) Y
    rw [exchange_update C i (Z+t•ball _) X Y, exchange_update C i Z X Y,
      exchange_update C i (ball _) X Y, mv_add_of_area hν, mv_smul_of_area hν ht.le]

end AFPart2.Geometry
