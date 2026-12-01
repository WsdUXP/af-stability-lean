import AFStability.OneBlockSamples
import AFStability.GluingFinish
import AFStability.Normalization

/-! Uniform conversion of the common-primitive estimate into full stability for
the selected one-block polytopes, including (19) for arbitrary test bodies. -/
noncomputable section
open Set MeasureTheory Topology
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFPart2.Stability AFStability.Quantitative
variable {k : ℕ}

private theorem body_norm_le_one {n : ℕ} (X : TestBody n) (h0 : (0 : Space n) ∈ X.val.carrier) :
    ‖virtualTrace n (atom X.val)‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro u
  simp only [virtualTrace,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,eval_atom]
  have hn := inner_le_supportFn X.val u h0
  have hn' : 0 ≤ supportFn X.val u := by simpa using hn
  obtain ⟨y,hy,he⟩ := exists_supportPoint X.val u
  have hu : ‖y‖ ≤ 1 := by simpa [ball,Metric.mem_closedBall] using X.property hy
  rw [Real.norm_eq_abs,abs_of_nonneg hn',← he]
  exact (real_inner_le_norm y u.val).trans (by simpa using hu)

private theorem projected_bound {C : Refs k} (a : MaxBlock C) {d M : ℝ} (hd : 0 < d)
    (lower : d ≤ form C (atom (ball _)) (criticalBall C a))
    (bounds : d ≤ mv C (ball _) (ball _) ∧ mv C (ball _) (ball _) ≤ M)
    (hzero : form C (criticalBall C a) (criticalBall C a) = 0)
    (f : Virtual (k+2)) (hf : form C f (atom (ball _)) = 0) :
    ‖virtualTrace _ (f - oneProjection (form C) (atom (ball _)) (criticalBall C a) f)‖ ≤
      (2 / min 1 d * (1+M/d)) * Real.sqrt (-form C f f) := by
  let B : Virtual (k+2) := atom (ball _)
  let A := criticalBall C a
  let q := form C B A
  let b := form C B B
  have hq : 0 < q := hd.trans_le lower
  have hbEq : b = mv C (ball _) (ball _) := form_atom _ _ _
  have hbBounds : d ≤ b ∧ b ≤ M := hbEq.symm ▸ bounds
  have hb : 0 < b := hd.trans_le hbBounds.1
  have hm : 0 < min 1 d := lt_min zero_lt_one hd
  have hnormA : ‖virtualTrace _ A‖ ≤ 1 :=
    body_norm_le_one ⟨subspaceBall _,fun _ hx => hx.1⟩ ⟨Metric.mem_closedBall_self zero_le_one,Submodule.zero_mem _⟩
  have hnormB : ‖virtualTrace _ B‖ ≤ 1 := body_norm_le_one ⟨ball _,Subset.rfl⟩ (Metric.mem_closedBall_self zero_le_one)
  have hc : |form C f A| ≤ (2*q/min 1 b)*Real.sqrt (-form C f f) := by
    simpa [q,b,form_symm C A B] using af_estimate_primitive (form C) B A f (form_symm C) hb
      (PartI.primitive C (hd.trans_le bounds.1)) (show 0 ≤ form C A B by rw [form_symm];exact hq.le) hzero.ge hf
  have hcoeff : |form C f A/q| ≤ (2/min 1 d)*Real.sqrt (-form C f f) := by
    rw [abs_div,abs_of_pos hq,div_le_iff₀ hq]
    apply hc.trans
    have hh := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ) by norm_num) hm (min_le_min_left 1 hbBounds.1)
    have hraw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (-form C f f))) hq.le
    convert hraw using 1 <;> dsimp only [b,B,q,A] <;> ring
  have ratio : b/q ≤ M/d := div_le_div₀ (hb.le.trans hbBounds.2) hbBounds.2 hd lower
  have hv : ‖virtualTrace _ (B-(b/q) • A)‖ ≤ 1+M/d := by
    rw [map_sub,map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hb.le hq.le)]
    exact add_le_add hnormB ((mul_le_mul_of_nonneg_left hnormA (div_nonneg hb.le hq.le)).trans
      ((mul_one _).le.trans ratio))
  change ‖virtualTrace _ (f-oneProjection (form C) B A f)‖ ≤ _
  rw [show f-oneProjection (form C) B A f = (form C f A/q) • (B-(b/q) • A) by simp [oneProjection,q,b],
    map_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul hcoeff hv (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Geometric projection data for the normalization at a single replacement.
All projection and density identities are body-level inputs from Part I. -/
structure NormalFamily (C : Refs k) (a : MaxBlock C) (P : Submodule ℝ (Virtual (k+2)))
    (J : Type*) where
  tuples : J → Refs k
  original : J
  base : tuples original = C
  moments : BlockMoments C a (atom (ball _)) tuples
  projection : OriginalBlockProjection C a (moments.μ original)
  varies : ∀ i, ∃ t : ℝ, ∀ z, form (tuples i) z (criticalBall C a) = t * form C z (criticalBall C a)
  inside : ∀ i, blockSpace (tuples i) a.val ≤ blockSpace C a.val
  common : ∀ g, (∀ i, form (tuples i) g (atom (ball _)) = 0 ∧ form (tuples i) g (criticalBall C a) = 0) → g ∈ P

theorem NormalFamily.normalize {C : Refs k} {a : MaxBlock C} {P : Submodule ℝ (Virtual (k+2))}
    {J : Type*} (H : NormalFamily C a P J) {d M : ℝ} (hd : 0 < d)
    (lower : d ≤ form C (atom (ball _)) (criticalBall C a))
    (bounds : d ≤ mv C (ball _) (ball _) ∧ mv C (ball _) (ball _) ≤ M)
    (f : Virtual (k+2)) (hf : form C f (atom (ball _)) = 0) :
    ∃ f₀ χ : Virtual (k+2), Degenerate C a (eval χ) ∧ inRadical (form C) χ ∧ f₀-χ ∈ P ∧
      ‖virtualTrace _ (f-f₀)‖ ≤ (2/min 1 d*(1+M/d))*Real.sqrt (-form C f f) ∧
      0 ≤ -form C (f₀-χ) (f₀-χ) ∧ -form C (f₀-χ) (f₀-χ) ≤ -form C f f := by
  let B : Virtual (k+2) := atom (ball _)
  let A := criticalBall C a
  let f₀ := oneProjection (form C) B A f
  have hc : 0 < form C B A := hd.trans_le lower
  have hAA : form C A A = 0 := local_pairing_zero a (PartI.dimension_criterion _) le_rfl A
    (atom_mem_blockVirtual fun _ hx => hx.2)
  obtain ⟨hB,hA⟩ := oneProjection_pair (form C) B A f (form_symm C) hc.ne' hAA hf
  obtain ⟨χ,hχ,deg,rad,hcommon⟩ := H.moments.correct H.original H.base H.projection f₀ hB
  have hz := sub_radical_square _ (form_symm C) f₀ χ rad
  have hb : 0 < mv C (ball _) (ball _) := hd.trans_le bounds.1
  have he := oneProjection_square (form C) B A f (form_symm C) hc.ne' hAA hf
  refine ⟨f₀,χ,deg,rad,H.common _ (fun i => ⟨hcommon i,?_⟩),
    projected_bound a hd lower bounds hAA f hf,?_,?_⟩
  · obtain ⟨t,ht⟩ := H.varies i
    rw [map_sub,LinearMap.sub_apply,ht f₀,local_pairing_zero a (PartI.dimension_criterion _) (H.inside i) χ hχ,hA,mul_zero,sub_zero]
  · rw [hz]; exact neg_nonneg.mpr (PartI.primitive C hb f₀ hB)
  · rw [hz]; exact he.le.trans (sub_le_self _ (div_nonneg (mul_nonneg (by simpa [B] using hb.le) (sq_nonneg _)) (sq_nonneg _)))

/-- Virtual representatives of the full linear-plus-degenerate correction space. -/
def fullCorrections (C : Refs k) (ξ : MaxBlock C → Area (k+2)) : Submodule ℝ (Virtual (k+2)) :=
  (Gluing.expressions (fun b => Gluing.component C b (ξ b))).comap (virtualTrace _)

theorem degenerate_mem_fullCorrections {C : Refs k} {ξ : MaxBlock C → Area (k+2)}
    (hi : ∀ b, IsIntrinsicArea C b.val (blockSpace C b.val) (ξ b)) (b : MaxBlock C)
    (w : Virtual (k+2)) (hw : Degenerate C b (eval w)) : w ∈ fullCorrections C ξ := by
  classical
  let χ (j : MaxBlock C) := if j = b then virtualTrace _ w else 0
  refine ⟨0,χ,by simp [χ],fun j => ?_⟩
  by_cases hj : j = b
  · subst j
    simpa [χ] using (Gluing.mem_component_iff (hi b) (virtualTrace _ w)).mpr hw
  · simpa [χ,hj] using (Gluing.component C j (ξ j)).zero_mem

theorem unchanged_le_full {C : Refs k} (a : MaxBlock C) {ξ : MaxBlock C → Area (k+2)}
    (hi : ∀ b, IsIntrinsicArea C b.val (blockSpace C b.val) (ξ b)) :
    unchangedVirtuals C a ≤ fullCorrections C ξ := by
  apply Submodule.span_le.mpr
  rintro _ (⟨s,rfl⟩ | ⟨b,_,h⟩)
  · change virtualTrace _ (atom (pointBody s)) ∈ Gluing.expressions (fun b => Gluing.component C b (ξ b))
    have ht : virtualTrace _ (atom (pointBody s)) = Gluing.lin _ s := by ext u; simp [virtualTrace,Gluing.lin]
    rw [ht]
    exact Gluing.lin_mem_expressions _ s
  · exact degenerate_mem_fullCorrections hi b _ h

theorem fullCorrections_exact {C : Refs k} {ξ : MaxBlock C → Area (k+2)}
    (hi : ∀ b, IsIntrinsicArea C b.val (blockSpace C b.val) (ξ b)) (w : Virtual (k+2))
    (hw : w ∈ fullCorrections C ξ) : exactExpression C (eval w) := by
  obtain ⟨s,χ,he,hχ⟩ := hw
  refine ⟨s,fun b => χ b,fun b => (Gluing.mem_component_iff (hi b) _).mp (hχ b),fun u => ?_⟩
  simpa [Gluing.lin,virtualTrace,ContinuousMap.sum_apply] using congrArg (fun h : Gluing.Fn (k+2) => h u) he

/-- A common numerical constant for the entire conclusion of Lemma 1.8.
Only d, the upper mixed-volume bound M, the dimension and the common
primitive estimate K appear. -/
def fullConstant (k : ℕ) (d M K : ℝ) :=
  (2*M/min 1 d) * (((k+2:ℕ):ℝ)*M*(2/min 1 d*(1+M/d)) + K + (k+2:ℕ))

theorem fullConstant_nonneg {d M K : ℝ} (hd : 0 < d) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 ≤ fullConstant k d M K := by
  unfold fullConstant
  have hh : 0 < min 1 d := lt_min zero_lt_one hd
  positivity

theorem holdsWith_of_commonPrimitive {C : Refs k} (a : MaxBlock C)
    (P W : Submodule ℝ (Virtual (k+2))) {J : Type*} (H : NormalFamily C a P J)
    {ξ : MaxBlock C → Area (k+2)} (hi : ∀ b, IsIntrinsicArea C b.val (blockSpace C b.val) (ξ b))
    (listed : W ≤ fullCorrections C ξ) (rad : ∀ w ∈ W, inRadical (form C) w)
    {d M K : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (lower : d ≤ form C (atom (ball _)) (criticalBall C a))
    (bounds : d ≤ mv C (ball _) (ball _) ∧ mv C (ball _) (ball _) ≤ M)
    (common : ∀ g ∈ P, ∃ w ∈ W, absIntegral (PartI.area C (ball _)) (virtualTrace _ (g-w)) ≤
      K*Real.sqrt (-form C g g)) : HoldsWith C (fullConstant k d M K) := by
  intro f hf
  let N := 2/min 1 d*(1+M/d)
  let δ := -form C f f
  let n' : ℝ := k+2
  have hM : 0 ≤ M := hd.le.trans (bounds.1.trans bounds.2)
  have hc : 0 < mv C (ball _) (ball _) := hd.trans_le bounds.1
  have hm : 0 < min 1 d := lt_min zero_lt_one hd
  have hn : 0 ≤ n' := by dsimp [n']; positivity
  obtain ⟨f₀,χ,hχ,rχ,hP,hdiff,hg0,hg⟩ := H.normalize hd lower bounds f hf
  let g := f₀-χ
  obtain ⟨w,hw,hclose⟩ := common g hP
  let r := χ+w
  have hr : inRadical (form C) r := by intro z; simp [r,rχ z,rad w hw z]
  have hrep := fullCorrections_exact hi r ((fullCorrections C ξ).add_mem
    (degenerate_mem_fullCorrections hi a χ hχ) (listed hw))
  obtain ⟨s,ψ,hψ,he⟩ := hrep
  refine ⟨s,ψ,hψ,fun X μ hμ => ?_⟩
  let ν := PartI.area C (ball _)
  have hν := PartI.area_spec C (ball _)
  have h1 : absMass ν (f-f₀) ≤ (n'*M*N)*Real.sqrt δ := by
    let B : TestBody (k+2) := ⟨ball _,Subset.rfl⟩
    have est := areaError_le_sup_bound (fun _ => ν) (f-f₀) B ‖virtualTrace _ (f-f₀)‖
      (fun u => (virtualTrace _ (f-f₀)).norm_coe_le_norm u)
    change absMass ν (f-f₀) ≤ _ at est
    rw [area_mass hν] at est
    have hn' : (((k+2 : ℕ):ℝ)) = n' := by simp [n']
    rw [hn'] at est
    exact est.trans ((mul_le_mul (mul_le_mul_of_nonneg_left bounds.2 hn) hdiff
      (norm_nonneg _) (mul_nonneg hn hM)).trans_eq (by ring))
  have h2 : absMass ν (g-w) ≤ K*Real.sqrt δ :=
    hclose.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hK)
  have h3 : absMass ν (f-r) ≤ (n'*M*N+K)*Real.sqrt δ := by
    have eq : f-r = (f-f₀)+(g-w) := by dsimp [g,r]; abel
    change absIntegral ν (virtualTrace _ (f-r)) ≤ _
    rw [eq,map_add]
    exact (Gluing.l1_add ν _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have t := uniform_transfer C (ball _) hc f r hr ν hν X μ hμ
  have ht : 2*mv C (ball _) (ball _)/min 1 (mv C (ball _) (ball _)) ≤ 2*M/min 1 d :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left bounds.2 (by norm_num)) hm (min_le_min_left 1 bounds.1)
  have hδ : form C f f ≤ 0 := PartI.primitive C hc f hf
  rw [abs_of_nonpos hδ] at t
  have hh : (∫ u, |eval f u-linearFn s u-∑ b,ψ b u| ∂(μ : Measure (Dir (k+2)))) = absMass μ (f-r) := by
    apply integral_congr_ae
    filter_upwards with u
    simp [he u,sub_add_eq_sub_sub]
  rw [hh]
  apply t.trans
  calc
    _ ≤ (2*M/min 1 d)*((n'*M*N+K)*Real.sqrt δ + ((k+2 : ℕ):ℝ)*Real.sqrt δ) :=
      mul_le_mul ht (add_le_add h3 (le_refl _)) (add_nonneg (absMass_nonneg _ _) (by positivity)) (by positivity)
    _ = _ := by unfold fullConstant; dsimp [N,n',δ]; push_cast; ring

/-- Converts the moment-preserving common-primitive estimate into full
stability for each selected replacement, with the quantifier over extra
moments inside a single bound. -/
theorem finishCriticalPolytopes {d p : ℕ} (ξ₀ : Area d) (fixed : Fin p → C(Dir d,ℝ))
    (T : Area d → Refs k) (P W : Submodule ℝ (Virtual (k+2))) {J : Type*}
    {v M : ℝ} (hv : 0 < v) (hM : 0 ≤ M)
    (data : ∀ ν, Eligible ξ₀ fixed ν →
      ∃ (a : MaxBlock (T ν)) (_ : NormalFamily (T ν) a P J) (ξ : MaxBlock (T ν) → Area (k+2)),
        (∀ b, IsIntrinsicArea (T ν) b.val (blockSpace (T ν) b.val) (ξ b)) ∧
        W ≤ fullCorrections (T ν) ξ ∧ (∀ w ∈ W, inRadical (form (T ν)) w) ∧
        v ≤ form (T ν) (atom (ball _)) (criticalBall (T ν) a) ∧
        v ≤ mv (T ν) (ball _) (ball _) ∧ mv (T ν) (ball _) (ball _) ≤ M)
    (common : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (f : Fin m → C(Dir d,ℝ)),
      ∃ ν : Area d, Eligible ξ₀ fixed ν ∧
        (∀ i, (∫ u, f i u ∂(ν : Measure (Dir d))) = ∫ u, f i u ∂(ξ₀ : Measure (Dir d))) ∧
        ∀ g ∈ P, ∃ w ∈ W, absIntegral (PartI.area (T ν) (ball _)) (virtualTrace _ (g-w)) ≤
          K*Real.sqrt (-form (T ν) g g)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : ℕ) (f : Fin m → C(Dir d,ℝ)), ∃ ν : Area d,
      Eligible ξ₀ fixed ν ∧
      (∀ i, (∫ u, f i u ∂(ν : Measure (Dir d))) = ∫ u, f i u ∂(ξ₀ : Measure (Dir d))) ∧
      HoldsWith (T ν) L := by
  obtain ⟨K,hK,hs⟩ := common
  refine ⟨fullConstant k v M K,fullConstant_nonneg hv hM hK,fun m f => ?_⟩
  obtain ⟨ν,hν,hf,hg⟩ := hs m f
  obtain ⟨a,H,ξ,hi,hlist,hvar,hl,hlo,hhi⟩ := data ν hν
  exact ⟨ν,hν,hf,holdsWith_of_commonPrimitive a P W H hi hlist hvar hv hK hl ⟨hlo,hhi⟩ hg⟩

end AFStability.OneBlock

