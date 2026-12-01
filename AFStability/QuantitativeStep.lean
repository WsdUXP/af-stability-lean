import AFStability.QuantitativeFaces
import AFStability.QuantitativeSlot

/-! Recentring the variational minimizer and recovering all test bodies in
equality Lemma 7.5. All constants are functions of one lower mixed volume
and one upper mixed volume; they do not depend on the simple fan. -/
noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages MeasureTheory
variable {k : ℕ}

def comparisonConstant (d U : ℝ) := 2*U/min 1 d

/-- Uniform body-volume bounds and ordinary primitive AF. -/
structure VolumeControl (C : Refs k) (Z : Body (k+2)) (d U : ℝ) : Prop where
  positive : ∀ X Y : Body (k+2), 0 ≤ Q C (atom X) (atom Y)
  upper : ∀ X Y : Body (k+2), X ≤ Z → Y ≤ Z → Q C (atom X) (atom Y) ≤ U
  primitive : ∀ T : Body (k+2), 0 < Q C (atom T) (atom T) →
    Stability.PrimitiveAF (Q C) (atom T)

theorem VolumeControl.compare {C : Refs k} {Z : Body (k+2)} {d U : ℝ}
    (H : VolumeControl C Z d U) {T X : Body (k+2)} (hd : 0 < d)
    (ht : d ≤ Q C (atom T) (atom T)) (hT : T ≤ Z) (hX : X ≤ Z) (v : V k) :
    |Q C v (atom X)| ≤ comparisonConstant d U *
      (|Q C v (atom T)| + Real.sqrt |Q C v v|) := by
  apply (Stability.af_estimate (Q C) _ _ _ (Q_symm C) (hd.trans_le ht)
    (H.primitive T (hd.trans_le ht)) (H.positive X T) (H.positive X X)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div₀ (by linarith [H.positive X T,H.upper X T hX hT]) (by linarith [H.upper X T hX hT])
    (lt_min zero_lt_one hd) (min_le_min_left 1 ht)

theorem normalize (A : Diagonal.Form (V k)) (symm : ∀ x y, A x y = A y x)
    (f r : V k) (hr : 0 < A r r) :
    let a := A f r / A r r
    A (f-a • r) r = 0 ∧ -A (f-a • r) (f-a • r) = (A f r)^2 / A r r-A f f := by
  dsimp only
  have ha := div_mul_cancel₀ (A f r) hr.ne'
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,symm r f]
  constructor <;> field_simp [hr.ne'] <;> ring

theorem absMass_triangle (μ : Area (k+2)) (f g : V k) :
    absMass μ (f+g) ≤ absMass μ f + absMass μ g := by
  unfold absMass
  rw [← integral_add (integrable_eval f μ).abs (integrable_eval g μ).abs]
  apply integral_mono (integrable_eval _ μ).abs ((integrable_eval _ μ).abs.add (integrable_eval _ μ).abs)
  intro u
  simpa using abs_add_le (eval f u) (eval g u)

theorem absMass_smul_body {C : Refs k} {X T : Body (k+2)} {μ : Area (k+2)}
    (hμ : IsArea C X μ) (zeroT : 0 ∈ T.carrier) (a : ℝ) :
    absMass μ (a • atom T) = |a| * Q C (atom T) (atom X) := by
  have ht (u) : 0 ≤ supportFn T u := by simpa using inner_le_supportFn T u zeroT
  simp only [absMass,map_smul,eval_atom,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (ht _),
    integral_const_mul,hμ T,Q,LinearMap.smul_apply,form_atom]

private theorem bounded_perturbation (A : Diagonal.Form (V k)) (symm : ∀ x y, A x y = A y x)
    (v b : V k) {c s T H U : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (hc : |c| ≤ T*s) (hcross : |A v b| ≤ H*s) (hen : |A v v| ≤ s^2)
    (hBB : |A b b| ≤ U) :
    |A (v-c • b) (v-c • b)| ≤ (1+2*T*H+T^2*U)*s^2 := by
  have he : A (v-c • b) (v-c • b) = A v v - 2*c*A v b + c^2*A b b := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,symm b v]
    ring
  rw [he]
  calc
    _ ≤ |A v v| + |2*c*A v b| + |c^2*A b b| := by
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ = |A v v| + 2 * |c| * |A v b| + |c|^2 * |A b b| := by simp [abs_mul,abs_pow]
    _ ≤ s^2 + 2*(T*s)*(H*s) + (T*s)^2*U := by gcongr
    _ = _ := by ring

/-- Explicit constants for the forward estimate, expressed with square-root
energies. These are valid simultaneously for every simple fan. -/
def patchScale (d U : ℝ) := 1 + (comparisonConstant d U)^2/d
def patchFinalCross (d U : ℝ) := comparisonConstant d U * (comparisonConstant d U + 1)
def patchEnergy (d U : ℝ) :=
  let H := patchFinalCross d U
  2*(1+2*(H/d)*H+(H/d)^2*U)*patchScale d U
def patchError (d U : ℝ) :=
  let L := comparisonConstant d U
  let H := patchFinalCross d U
  (L/d)*U + (L*(Real.sqrt U+1)+(H/d)*U)*Real.sqrt (patchScale d U)

/-- Equality Lemma 7.5. The comparison polytope occupies the changed slot
in the old tuple. Both balls and the common fan polytope use the same outer
bound and lower bound in the two tuples. -/
theorem patch_step {F : Fan k} {j : ℕ} (C D : Refs k) (P : Body (k+2))
    (H : FacetForms F j C D P) (hP : 0 ∈ P.carrier) (hPR : P ≤ F.R j)
    (slotSwap : ∀ x, Q D x (atom (F.R j)) = Q C x (atom P))
    {Z : Body (k+2)} {d U : ℝ} (hd : 0 < d)
    (cc : VolumeControl C Z d U) (dd : VolumeControl D Z d U)
    (hBZ : ball _ ≤ Z) (hRZ : F.R j ≤ Z)
    (rC : d ≤ Q C (atom (F.R j)) (atom (F.R j)))
    (rD : d ≤ Q D (atom (F.R j)) (atom (F.R j)))
    (bC : d ≤ Q C (atom (ball _)) (atom (ball _)))
    (bD : d ≤ Q D (atom (ball _)) (atom (ball _)))
    (loc : DisjointLocality C) (desc : ∀ z, eval z = 0 → inRadical (form C) z)
    (f : V k) (hf : Q C f (atom (ball _)) = 0) :
    ∃ g : V k, Q D g (atom (ball _)) = 0 ∧
      |Q C g g| + |Q D g g| ≤ patchEnergy d U * (-Q C f f) ∧
      ∀ X : TestBody (k+2), ∀ μ, IsArea C X.val μ →
        absMass μ (f-g) ≤ patchError d U * Real.sqrt (-Q C f f) := by
  let b := atom (ball (k+2))
  let r := atom (F.R j)
  let L := comparisonConstant d U
  let H₁ := patchFinalCross d U
  let S := patchScale d U
  have hu : 0 ≤ U := (cc.positive _ _).trans (cc.upper _ _ hBZ hBZ)
  have hl : 0 ≤ L := div_nonneg (by positivity) (lt_min zero_lt_one hd).le
  have hh : 0 ≤ H₁ := mul_nonneg hl (by linarith : 0 ≤ L+1)
  have hs : 0 ≤ S := add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hd.le)
  let t := Real.sqrt (-Q C f f)
  have negf : Q C f f ≤ 0 := cc.primitive _ (hd.trans_le bC) f hf
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = -Q C f f := Real.sq_sqrt (neg_nonneg.mpr negf)
  have hfr : |Q C f r| ≤ L*t := by
    simpa only [hf,abs_zero,zero_add,abs_of_nonpos negf] using cc.compare hd bC hBZ hRZ f
  let a := Q C f r / Q C r r
  let f' := f-a • r
  obtain ⟨hfp,he'⟩ := normalize (Q C) (Q_symm C) f r (hd.trans_le rC)
  have hfp' : Q C f' r = 0 := hfp
  have ha : |a| ≤ (L/d)*t := by
    change |Q C f r / Q C r r| ≤ _
    rw [abs_div,abs_of_pos (hd.trans_le rC)]
    exact (div_le_div₀ (mul_nonneg hl ht) hfr hd rC).trans_eq (by ring)
  have he : -Q C f' f' ≤ S*t^2 := by
    change -Q C (f-a • r) (f-a • r) ≤ _
    rw [he']
    have hsq : (Q C f r)^2 ≤ (L*t)^2 := (sq_abs _).symm.trans_le (by gcongr)
    have hdiv := div_le_div₀ (sq_nonneg _) hsq hd rC
    change (Q C f r)^2 / Q C r r - Q C f f ≤ (1+L^2/d)*t^2
    calc
      _ ≤ (L*t)^2/d + t^2 := by linarith only [hdiv,ht2]
      _ = _ := by ring
  let s := Real.sqrt (-Q C f' f')
  have hfneg := cc.primitive _ (hd.trans_le rC) f' hfp'
  have hsp : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = -Q C f' f' := Real.sq_sqrt (neg_nonneg.mpr hfneg)
  have hst : s ≤ Real.sqrt S*t := by
    have := Real.sqrt_le_sqrt he
    simpa only [Real.sqrt_mul hs,Real.sqrt_sq ht] using this
  obtain ⟨v,hv,vc,vd,ve,vA⟩ := patch_projection H hP hPR (hd.trans_le rC)
    (cc.primitive _ (hd.trans_le rC)) f' hfp'
  rw [← hs2] at vc vd ve vA
  have sqrtle {x : ℝ} (hx : |x| ≤ s^2) : Real.sqrt |x| ≤ s := by
    simpa only [Real.sqrt_sq hsp] using Real.sqrt_le_sqrt hx
  have vcm (X : Body (k+2)) (hX : X ≤ Z) : |Q C v (atom X)| ≤ L*s := by
    apply (cc.compare hd rC hRZ hX v).trans
    rw [hv,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (sqrtle vc) hl
  have vdr : |Q D v r| ≤ L*s := by rw [show Q D v r = _ from slotSwap v]; exact vcm P (hPR.trans hRZ)
  have vdb : |Q D v b| ≤ H₁*s := by
    apply (dd.compare hd rD hRZ hBZ v).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add vdr (sqrtle vd)) hl).trans_eq (by dsimp [H₁,patchFinalCross,L]; ring)
  have vcb : |Q C v b| ≤ H₁*s := (vcm _ hBZ).trans (mul_le_mul_of_nonneg_right (by
    change L ≤ L*(L+1)
    nlinarith [sq_nonneg L]) hsp)
  let c := Q D v b / Q D b b
  let g := v-c • b
  have hc : |c| ≤ (H₁/d)*s := by
    change |Q D v b / Q D b b| ≤ _
    rw [abs_div,abs_of_pos (hd.trans_le bD)]
    exact (div_le_div₀ (mul_nonneg hh hsp) vdb hd bD).trans_eq (by ring)
  have ec := bounded_perturbation (Q C) (Q_symm C) v b hsp (div_nonneg hh hd.le) hc vcb vc
    (U:=U) (by change |Q C (atom (ball _)) (atom (ball _))| ≤ U; rw [abs_of_nonneg (cc.positive _ _)]; exact cc.upper _ _ hBZ hBZ)
  have ed := bounded_perturbation (Q D) (Q_symm D) v b hsp (div_nonneg hh hd.le) hc vdb vd
    (U:=U) (by change |Q D (atom (ball _)) (atom (ball _))| ≤ U; rw [abs_of_nonneg (dd.positive _ _)]; exact dd.upper _ _ hBZ hBZ)
  refine ⟨g,(normalize (Q D) (Q_symm D) v b (hd.trans_le bD)).1,?_,?_⟩
  · have hc₁ : 0 ≤ 1+2*(H₁/d)*H₁+(H₁/d)^2*U := by positivity
    have hn := mul_le_mul_of_nonneg_left (hs2.trans_le he) hc₁
    change |Q C (v-c • b) (v-c • b)| + |Q D (v-c • b) (v-c • b)| ≤ _
    dsimp only [patchEnergy]
    change _ ≤ 2*(1+2*(H₁/d)*H₁+(H₁/d)^2*U)*S*(-Q C f f)
    rw [← ht2]
    linarith only [ec.trans hn,ed.trans hn]
  · intro X μ hμ
    obtain ⟨z,hz,hself⟩ := virtual_abs_self C loc desc (f'-v)
    have ez : Q C z z = Q C (f'-v) (f'-v) := by simp only [Q,LinearMap.smul_apply,hself]
    have hXR := cc.upper _ _ hRZ hRZ
    have vz := vA z hz
    have zr : |Q C z r| ≤ Real.sqrt U*s := by
      have hh' : (Q C z r)^2 ≤ U*s^2 := vz.trans ((mul_le_mul_of_nonneg_left hXR (sq_nonneg s)).trans_eq (mul_comm _ _))
      have := Real.le_sqrt_of_sq_le (show |Q C z r|^2 ≤ U*s^2 by simpa using hh')
      simpa only [Real.sqrt_mul hu,Real.sqrt_sq hsp] using this
    have hx : X.val ≤ Z := (show X.val ≤ ball _ from X.property).trans hBZ
    have gap : absMass μ (f'-v) ≤ L*(Real.sqrt U+1)*s := by
      have hm : absMass μ (f'-v) = Q C z (atom X.val) := by
        simpa only [absMass,hz] using virtual_area_representation C _ μ hμ z
      rw [hm]
      apply (le_abs_self _).trans ((cc.compare hd rC hRZ hx z).trans ?_)
      rw [ez]
      exact (mul_le_mul_of_nonneg_left (add_le_add zr (sqrtle ve)) hl).trans_eq (by ring)
    have h1 : absMass μ (a • r) ≤ ((L/d)*t)*U := by
      rw [absMass_smul_body hμ (hPR hP)]
      exact mul_le_mul ha (cc.upper _ _ hRZ hx) (cc.positive _ _) (mul_nonneg (div_nonneg hl hd.le) ht)
    have h2 : absMass μ (c • b) ≤ ((H₁/d)*s)*U := by
      rw [absMass_smul_body hμ (show 0 ∈ (ball (k+2)).carrier from Metric.mem_closedBall_self zero_le_one)]
      exact mul_le_mul hc (cc.upper _ _ hBZ hx) (cc.positive _ _) (mul_nonneg (div_nonneg hh hd.le) hsp)
    have hid : f-g = (a • r + (f'-v)) + c • b := by dsimp [g,f']; abel
    rw [hid]
    have sum := (absMass_triangle μ (a • r + (f'-v)) (c • b)).trans
      (add_le_add (absMass_triangle μ (a • r) (f'-v)) h2)
    have hconst : 0 ≤ L*(Real.sqrt U+1)+(H₁/d)*U := by positivity
    have hres := mul_le_mul_of_nonneg_left hst hconst
    change _ ≤ ((L/d)*U + (L*(Real.sqrt U+1)+(H₁/d)*U)*Real.sqrt S)*t
    linarith only [sum,h1,gap,hres]

end AFStability.Quantitative
