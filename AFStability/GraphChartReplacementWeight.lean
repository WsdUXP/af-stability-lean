import AFStability.GraphChartWeight
import AFStability.GraphChartReindex

/-! The chart-weight formula for the actual repeated critical-block replacement
in the original indexing of its ambient mixed-volume slots. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set MeasureTheory
variable {r d : ℕ}

def tailBlock (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2))) : Finset (Fin r) :=
  Finset.univ.filter (fun j => o j.succ.succ ∈ I)

theorem tailBlock_card (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2)))
    (first : o 0 ∈ I) (second : o (0 : Fin (r+1)).succ ∉ I) : I.card = (tailBlock I o).card + 1 := by
  classical
  have H := Equiv.sum_comp o (fun i => (if i ∈ I then 1 else 0 : ℕ))
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i : Fin (r+1) => if o i.succ ∈ I then 1 else 0)] at H
  simp only [first,second,if_true,if_false,zero_add] at H
  have rhs : (∑ i, (if i ∈ I then 1 else 0 : ℕ)) = I.card := by simp
  rw [rhs] at H
  rw [tailBlock,Finset.card_filter]
  omega

/-- Any two distinct indicated slots can be displayed first, in either order. -/
theorem exists_chart_order (i j : Fin (r+2)) (h : i ≠ j) :
    ∃ o : Equiv.Perm (Fin (r+2)), o 0 = i ∧ o (0 : Fin (r+1)).succ = j := by
  classical
  let a := Equiv.swap 0 i
  let b := Equiv.swap (0 : Fin (r+1)).succ (a.symm j)
  have hz : (0 : Fin (r+2)) ≠ a.symm j := by
    intro he
    have hh := congrArg a he
    rw [a.apply_symm_apply] at hh
    exact h ((Equiv.swap_apply_left _ _).symm.trans hh)
  refine ⟨b.trans a,?_,?_⟩
  · rw [Equiv.trans_apply,show b 0 = 0 from Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hz]
    exact Equiv.swap_apply_left _ _
  · rw [Equiv.trans_apply,show b (0 : Fin (r+1)).succ = a.symm j from Equiv.swap_apply_left _ _,a.apply_symm_apply]

def orderedOutside (C : Refs (r+2)) (I : Finset (Fin (r+2))) (o : Equiv.Perm (Fin (r+2)))
    (u : Dir (r+2+2)) : List (Body (r+2+2)) :=
  exposedBody (C (o (0 : Fin (r+1)).succ)) u ::
    ((Finset.univ \ tailBlock I o).sort (· ≤ ·)).map (fun i => exposedBody (C (o i.succ.succ)) u)

/-- The density of the actual spherical edge, in the slot order of
`intrinsicReplacement`. The chosen permutation only labels the exterior
faces in the finite family that defines the transverse mixed volume. -/
theorem replacement_chart_weight (C : Refs (r+2)) (b : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C b.val) (A : Body d) (poly : isPoly A)
    (ξ : Area d) (area : IsSurfaceArea A ξ) (v : Dir d)
    (o : Equiv.Perm (Fin (r+2))) (first : o 0 ∈ b.val) (second : o (0 : Fin (r+1)).succ ∉ b.val)
    (a : Space (r+2+2)) (axis : a ∈ (blockSpace C b.val)ᗮ) (unit : ‖a‖ = 1)
    (x₀ : ↥((blockSpace C b.val)ᗮ ⊓ (ℝ ∙ a)ᗮ))
    (u : Dir (r+2+2)) (t c : ℝ) (hc : 0 < c)
    (chart : u.val = c • ((e v.val : Space (r+2+2)) + (x₀ : Space (r+2+2)) + t • a))
    (parallel : ∀ i ∉ b.val, ∀ x ∈ (exposedBody (C i) u).carrier, ∀ y ∈ (exposedBody (C i) u).carrier,
        inner ℝ (x-y) a = 0) :
    let M := lineFacePlane ((e v.val : Space (r+2+2)) + (x₀ : Space (r+2+2))) a
    projectedEdgeVolume Mᗮ (fun i => exposedBody (intrinsicReplacement C b e A i) u) / (r+3 : ℝ) =
      (ξ : Measure (Dir d)).real {v} * fiberEdgeWeight (blockSpace C b.val)ᗮ a (orderedOutside C b.val o u).get *
        Real.sqrt (1 + ‖x₀‖^2) / ((r+3 : ℝ) * (Nat.choose (r+2) b.val.card : ℝ)) := by
  classical
  intro M
  let s := tailBlock b.val o
  have hs : b.val.card = s.card+1 := tailBlock_card _ o first second
  have dd : d = b.val.card+1 := by rw [← b.property.1.2,← e.toLinearEquiv.finrank_eq,finrank_euclideanSpace_fin]
  let F (i : Fin r) := C (o i.succ.succ)
  let Z := C (o (0 : Fin (r+1)).succ)
  let G (i : Fin (r+2)) := exposedBody (intrinsicReplacement C b e A i) u
  let P (K : Body (r+2+2)) := M.orthogonalProjection '' K.carrier
  have rhs := chart_weight_with_outside (n := r+2+2) (k := r) rfl _ e A poly ξ area v s (by omega)
    a axis unit x₀ u t c hc chart Z F (parallel _ second)
    (fun i hi => parallel _ (by simpa [s,tailBlock] using hi))
  dsimp only at rhs
  have order : projectedEdgeVolume Mᗮ G = polarization volume (List.ofFn (fun i => P (G (o i)))) := by
    rw [projectedEdgeVolume_perp]
    change polarization volume (List.ofFn fun i => P (G i)) = _
    rw [ofFn_indexPolar,ofFn_indexPolar]
    exact indexPolar_congr volume _ o _ _ (fun _ => rfl)
  have slots : List.ofFn (fun i => P (G (o i))) =
      (exposedBody (embeddedBody e A) u :: exposedBody Z u ::
        List.ofFn (fun i => exposedBody (if i ∈ s then embeddedBody e A else F i) u)).map P := by
    rw [List.ofFn_succ,List.ofFn_succ]
    have h1 : o 1 ∉ b.val := second
    simp [G,intrinsicReplacement,first,h1,Z,s,tailBlock,F,List.map_ofFn,Function.comp_def]
  change projectedEdgeVolume Mᗮ G / _ = _
  rw [order,slots]
  have dims : d-1 = b.val.card := by omega
  have nr : ((r+2+2 : ℕ):ℝ)-1 = r+3 := by push_cast; ring
  simpa only [nr,dims,show r+2+2-2=r+2 by omega] using rhs

/-- Constancy of an exposed body at two distinct parameters of a line implies the
orthogonality of its differences used by the chart-weight formula. -/
theorem parallel_of_equal_chart_faces {n : ℕ} (K : Body n) (p a : Space n)
    (u w : Dir n) (t s c b : ℝ) (hc : 0 < c) (hb : 0 < b) (ht : t ≠ s)
    (hu : u.val = c • (p + t•a)) (hw : w.val = b • (p + s•a))
    (faces : exposedBody K u = exposedBody K w) :
    ∀ x ∈ (exposedBody K u).carrier, ∀ y ∈ (exposedBody K u).carrier, inner ℝ (x-y) a = 0 := by
  intro x hx y hy
  have h (z : Dir n) (hx : x ∈ (exposedBody K z).carrier) (hy : y ∈ (exposedBody K z).carrier)
      (g j : ℝ) (positive : 0 < g) (expression : z.val = g • (p+j•a)) :
      inner ℝ (x-y) p + j * inner ℝ (x-y) a = 0 := by
    have eq : inner ℝ (x-y) z.val = 0 := by rw [inner_sub_left,sub_eq_zero]; exact hx.2.trans hy.2.symm
    rw [expression,real_inner_smul_right,inner_add_right,real_inner_smul_right] at eq
    exact (mul_eq_zero.mp eq).resolve_left positive.ne'
  have one := h u hx hy c t hc hu
  rw [faces] at hx hy
  have two := h w hx hy b s hb hw
  have mul : (t-s) * inner ℝ (x-y) a = 0 := by linear_combination one-two
  exact (mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr ht)

end AFStability.Graph
