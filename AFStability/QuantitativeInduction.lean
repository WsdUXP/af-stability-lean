import AFStability.QuantitativeStep
import AFStability.PartI
import AFStability.Statement
import AFPart2.BlockTransport

/-! The polytopal induction in equality Corollary 7.7 and the linear
dependence on the initial constant in stability Proposition 1.9. -/
noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages MeasureTheory
variable {k : ℕ}

def CorrectionBound (P C : Refs k) (K : ℝ) : Prop :=
  ∀ f : V k, Q C f (atom (ball _)) = 0 →
    ∃ r : V k, exactExpression P (eval r) ∧ ∀ X : TestBody (k+2), ∀ μ, IsArea C X.val μ →
      absMass μ (f-r) ≤ K * Real.sqrt (-Q C f f)

theorem CorrectionBound.mono {P C : Refs k} {a b : ℝ}
    (h : CorrectionBound P C a) (hab : a ≤ b) : CorrectionBound P C b := by
  intro f hf
  obtain ⟨r,hr,he⟩ := h f hf
  exact ⟨r,hr,fun X μ hm => (he X μ hm).trans (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))⟩

theorem correctionBound_of_holdsWith (C : Refs k) {K : ℝ} (h : HoldsWith C K) :
    CorrectionBound C C (K/Real.sqrt (k+2 : ℝ)) := by
  intro f hf
  have hn : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
  change ((k+2 : ℕ) : ℝ) * form C f (atom (ball _)) = 0 at hf
  obtain ⟨s,χ,hd,he⟩ := h f ((mul_eq_zero.mp hf).resolve_left hn.ne')
  have hd' := hd
  choose M N hm hn' hi eq using hd'
  let r := atom (pointBody s) + ∑ a, (atom (M a)-atom (N a))
  have hr (u : Dir (k+2)) : eval r u = linearFn s u + ∑ a, χ a u := by
    simp [r,Finset.sum_apply,eq]
  refine ⟨r,⟨s,χ,hd,hr⟩,?_⟩
  intro X μ hμ
  have hh := he X μ hμ
  have id (u : Dir (k+2)) : eval (f-r) u = eval f u-linearFn s u-∑ a, χ a u := by
    simp only [map_sub,Pi.sub_apply,hr]; ring
  rw [absMass]
  simp only [id]
  apply hh.trans_eq
  change _ = _ * Real.sqrt (-(((k+2 : ℕ) : ℝ) * form C f f))
  rw [← mul_neg,Real.sqrt_mul hn.le]
  push_cast
  field_simp [Real.sqrt_ne_zero'.mpr (show (0:ℝ) < k+2 by positivity)]

theorem holdsWith_of_correctionBound {P C : Refs k} {K : ℝ} (same : sameBlocks P C)
    (h : CorrectionBound P C K) : HoldsWith C (K * Real.sqrt (k+2 : ℝ)) := by
  intro f hf
  have hn : (0 : ℝ) ≤ ((k+2 : ℕ) : ℝ) := by positivity
  have hp : Q C f (atom (ball _)) = 0 := by simp [Q,hf]
  obtain ⟨r,hr,he⟩ := h f hp
  obtain ⟨s,χ,hd,hrep⟩ := exactExpression_of_sameBlocks same hr
  refine ⟨s,χ,hd,?_⟩
  intro X μ hμ
  have id (u : Dir (k+2)) : eval f u-linearFn s u-∑ a, χ a u = eval (f-r) u := by
    simp only [map_sub,Pi.sub_apply,hrep]; ring
  simp only [id]
  apply (he X μ hμ).trans_eq
  change K*Real.sqrt (-(((k+2 : ℕ) : ℝ) * form C f f)) = _
  rw [← mul_neg,Real.sqrt_mul hn]
  push_cast
  ring

/-- All the termwise scalar bounds are produced from a single enclosing
body and the standard monotonicity on all reference slots. -/
theorem geometricVolumeControl (C : Refs k) (Z : Body (k+2)) (d : ℝ) (hw : ∀ i, C i ≤ Z) :
    VolumeControl C Z d (Q (fun _ => Z) (atom Z) (atom Z)) := by
  have hn : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
  refine ⟨fun X Y => ?_,fun X Y hX hY => ?_,fun T ht => ?_⟩
  · simpa only [Q,LinearMap.smul_apply,form_atom,smul_eq_mul] using
      mul_nonneg hn.le (PartI.nonnegative C X Y)
  · simpa only [Q,LinearMap.smul_apply,form_atom,smul_eq_mul] using
      mul_le_mul_of_nonneg_left ((referenceSlotLaws_of_areas PartI.exists_area).mono hw hX hY) hn.le
  · apply primitive_Q_of_body
    apply PartI.primitive
    change 0 < ((k+2 : ℕ) : ℝ)*form C (atom T) (atom T) at ht
    simpa using pos_of_mul_pos_right ht hn.le

theorem lower_body {P C : Refs k} {T A : Body (k+2)} {d : ℝ}
    (low : ∀ j, P j ≤ C j) (h : T ≤ A) (base : d ≤ Q P (atom T) (atom T)) :
    d ≤ Q C (atom A) (atom A) := by
  apply base.trans
  simpa only [Q,LinearMap.smul_apply,form_atom,smul_eq_mul] using
    mul_le_mul_of_nonneg_left ((referenceSlotLaws_of_areas PartI.exists_area).mono low h h)
      (show 0 ≤ ((k+2 : ℕ) : ℝ) by positivity)

theorem scaledTest (R : Body (k+2)) {M : ℝ} (hM : 0 < M) (hR : R ≤ M • ball _) :
    ∃ X : TestBody (k+2), R = M • X.val := by
  let X := M⁻¹ • R
  have hx : X ≤ ball _ := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := h
    obtain ⟨z,hz,he⟩ := hR hy
    rw [← he]
    change M⁻¹ • (M • z) ∈ (ball (k+2)).carrier
    rw [inv_smul_smul₀ hM.ne']
    exact hz
  exact ⟨⟨X,hx⟩,by simp [X,smul_smul,hM.ne']⟩

private theorem scalePair (D : Refs k) (z : V k) (X : Body (k+2)) {M : ℝ} (hM : 0 < M) :
    Q D z (atom (M • X)) = M * Q D z (atom X) := by
  have he : eval (atom (M • X)-M • atom X) = 0 := by simp [supportFn_pos_smul hM.le]
  have h := PartI.zero_eval D _ he z
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    form_symm D (atom (M • X)) z,form_symm D (atom X) z] at h
  change ((k+2 : ℕ) : ℝ)*form D z (atom (M • X)) = M*(((k+2 : ℕ) : ℝ)*form D z (atom X))
  rw [sub_eq_zero.mp h]
  ring

/-- One step of the polytopal induction. The information retained about
the correction consists solely of its representation and its radical
property in the enlarged tuple. -/
theorem correction_step {P C D : Refs k} {R T Z : Body (k+2)} {d U M K A B : ℝ}
    (hd : 0 < d) (hM : 0 < M) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (cc : VolumeControl C Z d U) (tC : d ≤ Q C (atom T) (atom T))
    (hTZ : T ≤ Z) (hBZ : ball _ ≤ Z) (hR : R ≤ M • ball _)
    (swap : ∀ x, Q C x (atom T) = Q D x (atom R))
    (kernel : ∀ r, exactExpression P (eval r) → inRadical (form C) r)
    (patch : ∀ f : V k, Q C f (atom (ball _)) = 0 → ∃ g : V k,
      Q D g (atom (ball _)) = 0 ∧ |Q C g g|+|Q D g g| ≤ A*(-Q C f f) ∧
      ∀ X : TestBody (k+2), ∀ μ, IsArea C X.val μ → absMass μ (f-g) ≤ B*Real.sqrt (-Q C f f))
    (base : CorrectionBound P D K) :
    CorrectionBound P C (B + comparisonConstant d U * (M*K+1)*Real.sqrt A) := by
  intro f hf
  obtain ⟨g,hg,hE,hgap⟩ := patch f hf
  obtain ⟨r,hr,happrox⟩ := base g hg
  have hk := kernel r hr
  let s := Real.sqrt (-Q C f f)
  let t := Real.sqrt A*s
  let L := comparisonConstant d U
  have hU : 0 ≤ U := (cc.positive _ _).trans (cc.upper _ _ hBZ hBZ)
  have hl : 0 ≤ L := div_nonneg (by positivity) (lt_min zero_lt_one hd).le
  have sc : Real.sqrt |Q C g g| ≤ t := by
    dsimp only [t,s]
    rw [← Real.sqrt_mul hA]
    apply Real.sqrt_le_sqrt
    linarith only [hE,abs_nonneg (Q D g g)]
  have sd : Real.sqrt (-Q D g g) ≤ t := by
    dsimp only [t,s]
    rw [← Real.sqrt_mul hA]
    apply Real.sqrt_le_sqrt
    linarith only [hE,abs_nonneg (Q C g g),neg_le_abs (Q D g g)]
  obtain ⟨z,hz,hself⟩ := virtual_abs_self C (PartI.locality C) (PartI.zero_eval C) (g-r)
  have ez : Q C z z = Q C g g := by
    simp only [map_sub,LinearMap.sub_apply,hk g,hk r,form_symm C g r,sub_zero,sub_self] at hself
    simp [Q,hself]
  obtain ⟨Y,hY⟩ := scaledTest R hM hR
  let ν := PartI.area D Y.val
  have mass : Q D z (atom Y.val) = absMass ν (g-r) := by
    simpa only [absMass,hz] using (virtual_area_representation D _ ν (PartI.area_spec _ _) z).symm
  have anchor : |Q C z (atom T)| ≤ M*K*t := by
    rw [swap,hY,scalePair _ _ _ hM,mass,abs_mul,abs_of_pos hM,abs_of_nonneg (absMass_nonneg _ _)]
    apply (mul_le_mul_of_nonneg_left (happrox Y ν (PartI.area_spec _ _)) hM.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sd hK) hM.le
  refine ⟨r,hr,?_⟩
  intro X μ hμ
  have hcompare := cc.compare hd tC hTZ ((show X.val ≤ ball _ from X.property).trans hBZ) z
  rw [ez] at hcompare
  have hmass : absMass μ (g-r) = Q C z (atom X.val) := by
    simpa only [absMass,hz] using virtual_area_representation C _ μ hμ z
  have hgr : absMass μ (g-r) ≤ L*(M*K+1)*t := by
    rw [hmass]
    exact ((le_abs_self _).trans hcompare).trans
      ((mul_le_mul_of_nonneg_left (add_le_add anchor sc) hl).trans_eq (by ring))
  have htri := areaError_triangle (fun _ : TestBody (k+2) => μ) (f-g) (g-r) X
  rw [sub_add_sub_cancel] at htri
  change absMass μ (f-r) ≤ absMass μ (f-g)+absMass μ (g-r) at htri
  exact (htri.trans (add_le_add (hgap X μ hμ) hgr)).trans_eq (by dsimp only [s,t,L]; ring)

/-- At most m changes multiply 1+K by J^m. Fixed indices can be included
as identity steps. The induction neither counts facets nor takes their
minimum positive weight. -/
theorem iterate_corrections (P : Refs k) (C : ℕ → Refs k) (m : ℕ) {J K : ℝ}
    (hJ : 1 ≤ J) (hK : 0 ≤ K) (base : CorrectionBound P (C 0) K)
    (step : ∀ i < m, ∀ T, 0 ≤ T → CorrectionBound P (C i) T →
      CorrectionBound P (C (i+1)) (J*(1+T)-1)) :
    CorrectionBound P (C m) (J^m*(1+K)-1) := by
  have go i (hi : i ≤ m) : CorrectionBound P (C i) (J^i*(1+K)-1) := by
    induction i with
    | zero => simpa using base
    | succ i ih =>
      have pp : 1 ≤ J^i := one_le_pow₀ hJ
      have hh : 0 ≤ J^i*(1+K)-1 := by nlinarith [mul_nonneg (show 0 ≤ J^i by positivity) hK]
      have h := step i (by omega) _ hh (ih (by omega))
      convert h using 1; ring
  exact go m le_rfl

end AFStability.Quantitative
