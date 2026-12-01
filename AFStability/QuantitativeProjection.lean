import AFPart2.FaceTransition

/-! Equality Lemma 7.5, the variational argument at a fixed fan.
Taking the penalty coefficient one controls the two energies without a
constant depending on the fan or any individual facet mass. -/
noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages
variable {k : ℕ}

/-- The diagonal face law on a common fan, ordinary face AF on positive
masses, and its zero-mass case. No approximation or energy estimate for
the minimizer enters this record. -/
structure FacetForms (F : Fan k) (j : ℕ) (C D : Refs k) (P : Body (k+2)) where
  w : Fin (F.N j) → ℝ
  pos : ∀ i, 0 ≤ w i
  signed : (Fin (F.N j) → ℝ) → Fin (F.N j) → ℝ
  eulerAtom : ∀ v i, 0 < w i → signed v i * w i ≤
    Q C (F.L j v) (F.L j (Pi.single i 1)) ^ 2
  zeroAtom : ∀ v i, w i = 0 → signed v i ≤ 0
  Cfaces : ∀ v, ∑ i, F.h j i * signed v i = Q C (F.L j v) (F.L j v)
  Dfaces : ∀ v, ∑ i, supportFn P (F.u j i) * signed v i = Q D (F.L j v) (F.L j v)
  area : ∀ x, Q C x (atom (F.R j)) = ∑ i, w i * F.ev j x i
  paired : ∀ x v, Q C x (F.L j v) = Q C (F.L j (F.ev j x)) (F.L j v)

/-- Positive penalty, orthogonal primitive energy, and control after one
slot change. Both right-hand energy constants are exactly one. -/
theorem patch_projection {F : Fan k} {j : ℕ} {C D : Refs k} {P : Body (k+2)}
    (H : FacetForms F j C D P) (hP : 0 ∈ P.carrier) (hPR : P ≤ F.R j)
    (hvol : 0 < Q C (atom (F.R j)) (atom (F.R j)))
    (haf : Stability.PrimitiveAF (Q C) (atom (F.R j)))
    (f : V k) (hf : Q C f (atom (F.R j)) = 0) :
    ∃ v : V k, Q C v (atom (F.R j)) = 0 ∧
      |Q C v v| ≤ -Q C f f ∧ |Q D v v| ≤ -Q C f f ∧
      |Q C (f-v) (f-v)| ≤ -Q C f f ∧
      ∀ z : V k, (∀ u, eval z u = |eval (f-v) u|) →
        Q C z (atom (F.R j)) ^ 2 ≤ (-Q C f f) * Q C (atom (F.R j)) (atom (F.R j)) := by
  classical
  let L := F.L j
  let h := F.h j
  let g := F.ev j f
  let w := H.w
  let A := -(Q C).compl₁₂ L L
  let B := Diagonal.facetPenalty w h
  have href : L h = atom (F.R j) := F.reference j
  have nodal v : F.ev j (L v) = v := funext (F.interpolates j v)
  have anchor (x : V k) : Q C x (atom (F.R j)) = B (F.ev j x) h := by
    rw [H.area, Diagonal.facetPenalty_apply]
    apply Finset.sum_congr rfl
    intro i _
    change w i * (F.ev j x) i = w i / h i * ((F.ev j x) i * h i)
    field_simp [show h i ≠ 0 from (F.positive j i).ne']
  have av (x y) : A x y = -Q C (L x) (L y) := rfl
  have hB (x) : B x h = Q C (L x) (atom (F.R j)) := by
    rw [anchor,nodal]
  have orth (x) (hx : B x h = 0) : 0 ≤ A x x := by
    rw [hB] at hx
    exact neg_nonneg.mpr (haf (L x) hx)
  obtain ⟨v,hv,hmin,heu⟩ := Diagonal.finite_facet_projection A w h g H.pos (F.positive j)
    (fun x y => by simp only [av,Q_symm C (L x) (L y)])
    (fun x => by rw [av,href,← hB])
    (by change B h h ≠ 0; rw [hB,href]; exact hvol.ne') orth
    (by change B (F.ev j f) h = 0; rw [← anchor,hf]) (t := 1) zero_lt_one
  have vprim : Q C (L v) (atom (F.R j)) = 0 := (hB v).symm.trans hv
  have vneg := haf (L v) vprim
  have gprim : Q C (L g) (atom (F.R j)) = 0 := by rw [← hB,← anchor]; exact hf
  have residual : Q C (f-L g) (atom (F.R j)) = 0 := by simp [hf,gprim]
  have ortho : Q C f (L g) = Q C (L g) (L g) := H.paired f g
  have resneg := haf (f-L g) residual
  simp only [map_sub,LinearMap.sub_apply,Q_symm C (L g) f,ortho] at resneg
  let d := fun i => (v i - g i) / h i
  let pen := B (g-v) (g-v)
  have hp0 : 0 ≤ pen := Diagonal.facetPenalty_nonneg w h H.pos (F.positive j) _
  have bound : -Q C (L v) (L v) + pen ≤ -Q C f f := by
    simp only [av,one_mul] at hmin
    change -Q C (L v) (L v) + pen ≤ -Q C (L g) (L g) at hmin
    linarith
  have eu i : Q C (L v) (L (Pi.single i 1)) = d i * w i := by
    simpa only [av,neg_neg,one_mul] using heu i
  have face i : H.signed v i ≤ d i ^ 2 * w i := by
    simpa using Transfer.faceBound (ε:=1) (t:=1) (s:=1) (b:=w i) zero_lt_one
      zero_le_one (H.pos i) (by norm_num) (by simp [w]) (by simpa using eu i)
      (H.eulerAtom v i) (H.zeroAtom v i)
  have pn i : 0 ≤ supportFn P (F.u j i) := by simpa using inner_le_supportFn P (F.u j i) hP
  have pc i : supportFn P (F.u j i) ≤ F.h j i := by
    obtain ⟨x,hx,he⟩ := exists_supportPoint P (F.u j i)
    rw [← he]
    exact inner_le_supportFn _ _ (hPR hx)
  have pe : (∑ i, d i ^ 2 * h i * w i) = pen := by
    dsimp only [pen,B]
    rw [Diagonal.facetPenalty_apply]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d,Pi.sub_apply]
    field_simp [show h i ≠ 0 from (F.positive j i).ne']
    ring
  have changeD := Transfer.oldEnergyBound (s:=1) (K:=1) (h:=h) zero_le_one H.pos
    (fun i => by simpa using face i) pn pc (fun i => by simpa using pc i)
    (fun i => by simpa only [one_mul] using sub_le_self (h i) (pn i))
  rw [H.Dfaces,H.Cfaces,pe,abs_of_nonpos vneg] at changeD
  simp only [one_mul] at changeD
  have cross : Q C (L v) (f-L v) = -pen := by
    rw [Q_symm C (L v) (f-L v),H.paired]
    have he : F.ev j (f-L v) = g-v := by simp [nodal,g]
    rw [he, Q_symm C (L (g-v)) (L v)]
    have expand : g-v = ∑ i, (g i-v i) • (Pi.single i (1:ℝ) : Fin (F.N j) → ℝ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    rw [expand,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,eu]
    rw [← pe,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    field_simp [show h i ≠ 0 from (F.positive j i).ne']
    ring
  have eneg : Q C (f-L v) (f-L v) ≤ 0 := haf _ (by simp [hf,vprim])
  have split := cross
  simp only [map_sub,Q_symm C (L v) f] at split
  have energy : |Q C (f-L v) (f-L v)| ≤ -Q C f f := by
    rw [abs_of_nonpos eneg]
    simp only [map_sub,LinearMap.sub_apply,Q_symm C (L v) f]
    linarith
  refine ⟨L v,vprim,by rw [abs_of_nonpos vneg]; linarith,changeD.trans bound,energy,?_⟩
  intro z hz
  have evz i : F.ev j z i = |g i-v i| := by
    change eval z (F.u j i) = |eval f (F.u j i)-v i|
    simpa only [map_sub,Pi.sub_apply,L,F.interpolates] using hz (F.u j i)
  have hh i : F.ev j (atom (F.R j)) i = h i := by simp [Fan.ev,h,Fan.h]
  rw [H.area,H.area]
  simp only [evz,hh]
  have hcs := Diagonal.facet_L1_sq_le Finset.univ w h (g-v) (fun i _ => H.pos i)
    (fun i _ => F.positive j i)
  have hp : (∑ i, w i * (g i-v i)^2 / h i) = pen := by
    dsimp only [pen,B]
    rw [Diagonal.facetPenalty_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  simp only [Pi.sub_apply] at hcs
  rw [hp] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (by linarith : pen ≤ -Q C f f)
    (Finset.sum_nonneg fun i _ => mul_nonneg (H.pos i) (F.positive j i).le))

end AFStability.Quantitative
