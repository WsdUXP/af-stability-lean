import AFPart2.Manuscript
import AFPart2.Diagonal
import AFPart2.Transfer
import AFPart2.VirtualLattice

/-! Forward and backward stages of Section 5 on the concrete virtual bodies.
The fan choices, atomic face formulas and the uniform scalar AF bounds used in
the paper are explicit data. No energy or L¹ convergence is part of those data. -/
noncomputable section
open Filter Topology MeasureTheory
namespace AFPart2.Geometry.Stages
open Geometry
variable {k : ℕ}

abbrev V (k : ℕ) := Virtual (k+2)

def Q {k : ℕ} (C : Refs k) : Diagonal.Form (V k) := ((k+2 : ℕ) : ℝ) • form C

theorem Q_symm (C : Refs k) (x y : V k) : Q C x y = Q C y x := by
  simp only [Q,LinearMap.smul_apply,form_symm C x y]

/-- A simple common fan is encoded by its finite normals and a linear PL lift.
The values come from the actual support-function map. -/
structure Fan (k : ℕ) where
  N : ℕ → ℕ
  u : (j : ℕ) → Fin (N j) → Dir (k+2)
  R : ℕ → Body (k+2)
  L : (j : ℕ) → (Fin (N j) → ℝ) →ₗ[ℝ] V k
  interpolates : ∀ j x i, eval (L j x) (u j i) = x i
  reference : ∀ j, L j (fun i => supportFn (R j) (u j i)) = atom (R j)
  positive : ∀ j i, 0 < supportFn (R j) (u j i)

def Fan.ev (F : Fan k) (j : ℕ) : V k →ₗ[ℝ] (Fin (F.N j) → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj (F.u j i)).comp eval

abbrev Fan.h (F : Fan k) (j : ℕ) := fun i => supportFn (F.R j) (F.u j i)

/-- The fixed-stage formulas from the fan and mixed area measure of R. -/
structure Stage (F : Fan k) where
  refs : ℕ → Refs k
  weight : (j : ℕ) → Fin (F.N j) → ℝ
  positive : ∀ j i, 0 ≤ weight j i
  area : ∀ j x, Q (refs j) x (atom (F.R j)) = ∑ i, weight j i * F.ev j x i
  supported : ∀ j x y, Q (refs j) x (F.L j y) =
    Q (refs j) (F.L j (F.ev j x)) (F.L j y)
  primitive : ∀ j, Stability.PrimitiveAF (Q (refs j)) (atom (F.R j))
  volumeLower : ∃ d > (0:ℝ), ∀ j, d ≤ Q (refs j) (atom (F.R j)) (atom (F.R j))
  momentUpper : ∃ M : ℝ, ∀ j, ∑ i, weight j i * F.h j i ≤ M

def Energy {F : Fan k} (S : Stage F) (t : ℕ → ℝ) (f : ℕ → V k) : Prop :=
  Asymptotics.IsLittleO atTop (fun j =>
    |Q (S.refs j) (f j) (atom (F.R j))| ^ 2 + |Q (S.refs j) (f j) (f j)|) t

def Error {F : Fan k} (S : Stage F) (f r : ℕ → V k) : Prop :=
  Tendsto (fun j => ∑ i, S.weight j i * |F.ev j (f j) i - F.ev j (r j) i|) atTop (𝓝 0)

def trial {F : Fan k} (S : Stage F) (f : ℕ → V k) (j : ℕ) :=
  F.ev j (f j) - (Q (S.refs j) (f j) (atom (F.R j)) /
    Q (S.refs j) (atom (F.R j)) (atom (F.R j))) • F.h j

/-- Genuine Q and its facet weights satisfy the projection lemma from the raw
sequence. This is the version used by the adjacent-stage transfer. -/
theorem stage_projection {F : Fan k} (S : Stage F) (f : ℕ → V k) {t : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (ht₁ : ∀ j, t j ≤ 1) (hin : Energy S t f) :
    ∃ v : (j : ℕ) → Fin (F.N j) → ℝ,
      (∀ j, Q (S.refs j) (F.L j (v j)) (atom (F.R j)) = 0) ∧
      Asymptotics.IsLittleO atTop (fun j => -Q (S.refs j) (F.L j (v j)) (F.L j (v j))) t ∧
      Asymptotics.IsLittleO atTop (fun j => Diagonal.facetPenalty (S.weight j) (F.h j)
        (trial S f j - v j) (trial S f j - v j)) (fun _ => (1:ℝ)) ∧
      (∀ j i, Q (S.refs j) (F.L j (v j)) (F.L j (Pi.single i 1)) =
        t j * ((v j i - trial S f j i) / F.h j i) * S.weight j i) ∧
      Error S f (fun j => F.L j (v j)) := by
  obtain ⟨d,hd,hdv⟩ := S.volumeLower
  obtain ⟨M,hM⟩ := S.momentUpper
  have hp j x : F.ev j (F.L j x) = x := funext (F.interpolates j x)
  have ha j x : Q (S.refs j) x (F.L j (F.h j)) =
      Diagonal.facetPenalty (S.weight j) (F.h j) (F.ev j x) (F.h j) := by
    rw [F.reference, S.area, Diagonal.facetPenalty_apply]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(F.positive j i).ne']
  have h := Diagonal.diagonal_projection_original atTop (fun j => Q (S.refs j))
    F.ev F.L S.weight F.h f S.positive F.positive (fun j => Q_symm _) hp S.supported ha
    (fun j => by simpa only [Fan.h,F.reference] using S.primitive j) hd
    (fun j => by simpa only [Fan.h,F.reference] using hdv j) hM ht ht₁
    (by simpa only [Fan.h,F.reference] using hin)
  dsimp only at h
  simp only [show ∀ j, F.L j (F.h j) = _ from F.reference] at h
  obtain ⟨v,hp',hE,hD,hAtom,hGap⟩ := h
  refine ⟨v,hp',hE,hD,hAtom,?_⟩
  unfold Error
  simpa only [hp] using hGap

/-- Face identities and dimension-independent scalar AF estimates relating
two consecutive collections. P is the old body, Cnew its smoothed replacement.
A signed diagonal face mass is recorded for each PL test. -/
structure Step {F : Fan k} (old new : Stage F) (ε : ℕ → ℝ) where
  P : ℕ → Body (k+2)
  Cnew : ℕ → Body (k+2)
  denom : (j : ℕ) → Fin (F.N j) → ℝ
  common : (j : ℕ) → Fin (F.N j) → ℝ
  signed : (j : ℕ) → (Fin (F.N j) → ℝ) → Fin (F.N j) → ℝ
  K : ℝ
  L : ℝ
  nonnegL : 0 ≤ L
  dominated : ∀ j i, ε j * new.weight j i ≤ denom j i
  faceAF : ∀ j v i, 0 < denom j i → signed j v i * denom j i ≤
    Q (new.refs j) (F.L j v) (F.L j (Pi.single i 1)) ^ 2
  vanished : ∀ j v i, new.weight j i = 0 → signed j v i ≤ 0
  Ppos : ∀ j i, 0 ≤ supportFn (P j) (F.u j i)
  PC : ∀ j i, supportFn (P j) (F.u j i) ≤ supportFn (Cnew j) (F.u j i)
  PR : ∀ j i, supportFn (P j) (F.u j i) ≤ K * F.h j i
  CR : ∀ j i, supportFn (Cnew j) (F.u j i) - supportFn (P j) (F.u j i) ≤ K * F.h j i
  oldFaces : ∀ j v, ∑ i, supportFn (P j) (F.u j i) * signed j v i =
    Q (old.refs j) (F.L j v) (F.L j v)
  newFaces : ∀ j v, ∑ i, supportFn (Cnew j) (F.u j i) * signed j v i =
    Q (new.refs j) (F.L j v) (F.L j v)
  swap : ∀ j x, Q (old.refs j) x (atom (Cnew j)) = Q (new.refs j) x (atom (P j))
  firstAF : ∀ j x, Q (new.refs j) x (atom (P j)) ^ 2 ≤ L *
    (Q (new.refs j) x (atom (F.R j)) ^ 2 + |Q (new.refs j) x x|)
  secondAF : ∀ j x, Q (old.refs j) x (atom (F.R j)) ^ 2 ≤ L *
    (Q (old.refs j) x (atom (Cnew j)) ^ 2 + |Q (old.refs j) x x|)
  backwardAF : ∀ j x, Q (new.refs j) x (atom (F.R j)) ^ 2 ≤ L *
    (Q (new.refs j) x (atom (P j)) ^ 2 + |Q (new.refs j) x x|)
  commonPos : ∀ j i, 0 ≤ common j i
  commonNew : ∀ j i, common j i ≤ new.weight j i
  commonOld : ∀ j i, common j i ≤ L * old.weight j i
  commonArea : ∀ j x, Q (new.refs j) x (atom (P j)) = ∑ i, common j i * F.ev j x i


private theorem energy_zero {F : Fan k} {S : Stage F} {t : ℕ → ℝ} {f : ℕ → V k}
    (h : Energy S t f) (ht : ∀ j, 0 < t j) (ht₁ : ∀ j, t j ≤ 1) :
    Tendsto (fun j => |Q (S.refs j) (f j) (f j)|) atTop (𝓝 0) := by
  have ho : Asymptotics.IsBigO atTop t (fun _ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Filter.Eventually.of_forall fun j => by simpa [Real.norm_eq_abs,abs_of_pos (ht j)] using ht₁ j
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => le_add_of_nonneg_left (sq_nonneg _))
    ((Asymptotics.isLittleO_one_iff ℝ).mp (h.trans_isBigO ho))

/-- Transfer-energy lemma. Face AF and the area formulas enter before summing;
the convergence itself follows from the variational output. -/
theorem forward {F : Fan k} {old new : Stage F} {ε t s : ℕ → ℝ} (H : Step old new ε)
    (he : ∀ j, 0 < ε j) (ht : ∀ j, 0 < t j) (hts : ∀ j, t j ≤ s j)
    (hscale : ∀ j, t j ^ 2 = ε j * s j)
    (g v : (j : ℕ) → Fin (F.N j) → ℝ)
    (hprim : ∀ j, Q (new.refs j) (F.L j (v j)) (atom (F.R j)) = 0)
    (hE : Asymptotics.IsLittleO atTop (fun j => -Q (new.refs j) (F.L j (v j)) (F.L j (v j))) t)
    (hD : Asymptotics.IsLittleO atTop (fun j => Diagonal.facetPenalty (new.weight j) (F.h j)
      (g j - v j) (g j - v j)) (fun _ => (1:ℝ)))
    (euler : ∀ j i, Q (new.refs j) (F.L j (v j)) (F.L j (Pi.single i 1)) =
      t j * ((v j i - g j i) / F.h j i) * new.weight j i) :
    Energy old s (fun j => F.L j (v j)) := by
  let x j := F.L j (v j)
  let d := fun j i => (v j i - g j i) / F.h j i
  have hOld : Tendsto (fun j => |∑ i, supportFn (H.Cnew j) (F.u j i) * H.signed j (v j) i| / t j)
      atTop (𝓝 0) := by
    have h := (Asymptotics.isLittleO_iff_tendsto (fun j hz => ((ht j).ne' hz).elim)).mp hE
    simpa only [H.newFaces,abs_div,abs_neg,abs_of_pos (ht _),abs_zero] using h.abs
  have hPen : Tendsto (fun j => ∑ i, d j i ^ 2 * F.h j i * new.weight j i) atTop (𝓝 0) := by
    apply ((Asymptotics.isLittleO_one_iff ℝ).mp hD).congr
    intro j
    rw [Diagonal.facetPenalty_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,d]
    field_simp [(F.positive j i).ne']
    ring
  have hCross j : Q (old.refs j) (x j) (atom (H.Cnew j)) ^ 2 ≤ H.L *
      |∑ i, supportFn (H.Cnew j) (F.u j i) * H.signed j (v j) i| := by
    rw [H.swap,H.newFaces]
    simpa [x,hprim] using H.firstAF j (x j)
  have hAf j : Q (old.refs j) (x j) (atom (F.R j)) ^ 2 ≤ H.L *
      (Q (old.refs j) (x j) (atom (H.Cnew j)) ^ 2 +
      |∑ i, supportFn (H.P j) (F.u j i) * H.signed j (v j) i|) := by
    rw [H.oldFaces]
    exact H.secondAF j (x j)
  have h := Transfer.transferEnergyOfFacets he ht hts hscale H.nonnegL new.positive H.dominated
    euler (fun j i => H.faceAF j (v j) i) (fun j i => H.vanished j (v j) i)
    H.Ppos H.PC H.PR H.CR hCross hAf hOld hPen
  apply (Asymptotics.isLittleO_iff_tendsto (fun j hz => ((ht j).trans_le (hts j)).ne' hz |>.elim)).mpr
  simpa only [Energy,x,sq_abs,H.oldFaces] using h

/-- Transfer-representation lemma for actual virtual bodies. Absolute-value
locality and the kernel property identify the energy of the residual. -/
theorem backward {F : Fan k} {old new : Stage F} {ε t : ℕ → ℝ} (H : Step old new ε)
    (f g r : ℕ → V k) (hker : ∀ j, AFPart2.inRadical (form (new.refs j)) (r j))
    (loc : ∀ j, DisjointLocality (new.refs j))
    (desc : ∀ j z, eval z = 0 → AFPart2.inRadical (form (new.refs j)) z)
    (ht : ∀ j, 0 < t j) (ht₁ : ∀ j, t j ≤ 1) (hf : Energy new t f)
    (hgap : Error new f g) (hprev : Error old g r) : Error new f r := by
  choose b hb hself using fun j => virtual_abs_self (new.refs j) (loc j) (desc j) (f j - r j)
  have hq j : Q (new.refs j) (b j) (b j) = Q (new.refs j) (f j) (f j) := by
    have hz := hself j
    simp only [map_sub,LinearMap.sub_apply,hker j (f j),hker j (r j),form_symm (new.refs j) (f j) (r j),
      sub_zero,sub_self] at hz
    simp only [Q,LinearMap.smul_apply,hz]
  have heval j i : F.ev j (b j) i = |F.ev j (f j) i - F.ev j (r j) i| :=
    by simpa only [map_sub,Pi.sub_apply] using hb j (F.u j i)
  have hAf j : (∑ i, |F.ev j (f j) i - F.ev j (r j) i| * new.weight j i) ^ 2 ≤
      H.L * ((∑ i, |F.ev j (f j) i - F.ev j (r j) i| * H.common j i) ^ 2 +
        abs |Q (new.refs j) (f j) (f j)|) := by
    have h := H.backwardAF j (b j)
    rw [new.area,H.commonArea,hq] at h
    simpa only [heval,abs_abs,mul_comm (new.weight j _),mul_comm (H.common j _)] using h
  have h := Transfer.transferRepresentationOfFacets new.positive H.commonPos H.commonNew H.commonOld
    hAf (by simpa only [Error,mul_comm (new.weight _ _)] using hgap)
    (by simpa only [Error,mul_comm (old.weight _ _)] using hprev) (energy_zero hf ht ht₁)
  simpa only [Error,mul_comm (new.weight _ _)] using h

/-- The terminal bound is a pointwise stability estimate (with uniform
constant), as opposed to a small-o hypothesis on a sequence. -/
def Terminal {F : Fan k} (C : Refs k) (S : Stage F) : Prop :=
  ∃ T ≥ (0:ℝ), ∀ j x, ∃ r : V k, exactExpression C (eval r) ∧
    (∑ i, S.weight j i * |F.ev j x i - F.ev j r i|) ≤
      T * Real.sqrt (|Q (S.refs j) x (atom (F.R j))| ^ 2 + |Q (S.refs j) x x|)

/-- Proposition inductive-approximation on actual Euclidean virtual bodies.
The same representation is used on every return step. Stage and Step require
only per-facet identities, pointwise inequalities and uniform geometric bounds. -/
theorem inductive_approximation {F : Fan k} (C : Refs k) (S : ℕ → Stage F) (ε : ℕ → ℝ)
    (depth : ℕ) (he : ∀ j, 0 < ε j) (hunit : ∀ j, ε j ≤ 1)
    (terminal : Terminal C (S 0))
    (steps : ∀ m, m < depth → Step (S m) (S (m+1)) ε)
    (locality : ∀ m, m < depth → ∀ j, DisjointLocality ((S (m+1)).refs j))
    (desc : ∀ m, m < depth → ∀ j z, eval z = 0 → AFPart2.inRadical (form ((S (m+1)).refs j)) z)
    (kernel : ∀ m, m < depth → ∀ j r, exactExpression C (eval r) →
      AFPart2.inRadical (form ((S (m+1)).refs j)) r)
    (f : ℕ → V k) (hf : Energy (S depth) (fun j => ε j ^ Transfer.exponent depth) f) :
    ∃ r : ℕ → V k, (∀ j, exactExpression C (eval (r j))) ∧ Error (S depth) f r := by
  let scale := fun (a j : ℕ) => ε j ^ Transfer.exponent a
  have hpos m j : 0 < scale m j := Real.rpow_pos_of_pos (he j) _
  have hup (m j) : scale m j ≤ 1 := by
    have hpow : (1/2 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact Real.rpow_le_one (he j).le (hunit j) (sub_nonneg.mpr hpow)
  have hbase (x : ℕ → V k) (h : Energy (S 0) (scale 0) x) :
      ∃ r : ℕ → V k, (∀ j, exactExpression C (eval (r j))) ∧ Error (S 0) x r := by
    obtain ⟨T,hT,hst⟩ := terminal
    choose r hr hbound using fun j => hst j (x j)
    refine ⟨r,hr,?_⟩
    have hraw : Asymptotics.IsLittleO atTop
        (fun j => |Q ((S 0).refs j) (x j) (atom (F.R j))|^2 + |Q ((S 0).refs j) (x j) (x j)|)
        (fun _ => (1:ℝ)) := by simpa [Energy,scale,Transfer.exponent] using h
    exact squeeze_zero (fun j => Finset.sum_nonneg fun i _ =>
      mul_nonneg ((S 0).positive j i) (abs_nonneg _)) hbound
      (by simpa using (((Asymptotics.isLittleO_one_iff ℝ).mp hraw).sqrt.const_mul T))
  have induct (m : ℕ) : m ≤ depth → ∀ x, Energy (S m) (scale m) x →
      ∃ r : ℕ → V k, (∀ j, exactExpression C (eval (r j))) ∧ Error (S m) x r := by
    induction m with
    | zero => exact fun _ => hbase
    | succ m ih =>
      intro hle x h
      have hm : m < depth := hle
      let H := steps m hm
      obtain ⟨v,hprim,hE,hD,hAtom,hGap⟩ := stage_projection (S (m+1)) x (hpos _) (hup _) h
      have hprev := forward H he (hpos (m+1)) (fun j => Transfer.scale_order (he j) (hunit j) m)
        (fun j => Transfer.scale_step (he j) m) (trial (S (m+1)) x) v hprim hE hD hAtom
      obtain ⟨r,hr,her⟩ := ih hm.le _ hprev
      exact ⟨r, hr, backward H x _ r (fun j => kernel m hm j (r j) (hr j)) (locality m hm)
        (desc m hm) (hpos _) (hup _) h hGap her⟩
  exact induct depth le_rfl f hf

/-- The atomic expression is the L¹ integral against every genuine mixed area
measure satisfying its defining identity, including when f is not fan-PL. -/
theorem actual_error {F : Fan k} (S : Stage F) (j : ℕ) (x r : V k)
    (μ : Area (k+2)) (hμ : IsArea (S.refs j) (F.R j) μ) :
    l1 μ (eval x - eval r) = ∑ i, S.weight j i * |F.ev j x i - F.ev j r i| := by
  obtain ⟨p,m,hp,hm⟩ := virtual_parts (x-r)
  have hb (u) : eval (p+m) u = |eval x u - eval r u| := by
    simp only [map_add, Pi.add_apply, hp, hm, map_sub, Pi.sub_apply]
    rcases le_total (eval x u - eval r u) 0 with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
  have hr := virtual_area_representation (S.refs j) (F.R j) μ hμ (p+m)
  have ha := S.area j (p+m)
  calc
    _ = ∫ u, eval (p+m) u ∂(μ : Measure (Dir (k+2))) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => (hb u).symm)
    _ = Q (S.refs j) (p+m) (atom (F.R j)) := hr
    _ = _ := by simpa only [Fan.ev,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,hb]
                  using ha

/-- The fixed factor n in the facet integration formula preserves the energy scale. -/
theorem energy_of_mixedVolume {F : Fan k} (S : Stage F) (t : ℕ → ℝ) (f : ℕ → V k)
    (h : Asymptotics.IsLittleO atTop (fun j =>
      |form (S.refs j) (f j) (atom (F.R j))| ^ 2 + |form (S.refs j) (f j) (f j)|) t) :
    Energy S t f := by
  let n : ℝ := ((k+2 : ℕ) : ℝ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ k+2 by omega)
  have hp : 0 < n^2 := by positivity
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [h.bound (div_pos hc hp)] with j hj
  let a := form (S.refs j) (f j) (atom (F.R j))
  let b := form (S.refs j) (f j) (f j)
  change ‖|n * a|^2 + |n * b|‖ ≤ c * ‖t j‖
  change ‖|a|^2 + |b|‖ ≤ (c / n^2) * ‖t j‖ at hj
  have hn' : n ≤ n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (le_trans (by norm_num : (0:ℝ) ≤ 1) hn)]
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |a|^2+|b| from add_nonneg (sq_nonneg _) (abs_nonneg _))] at hj
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |n*a|^2+|n*b| from add_nonneg (sq_nonneg _) (abs_nonneg _))]
  simp only [Real.norm_eq_abs] at hj ⊢
  rw [abs_mul, abs_mul, abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hn), mul_pow]
  calc
    _ ≤ n^2 * (|a|^2 + |b|) := by
      rw [mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hn' (abs_nonneg b)) _
    _ ≤ n^2 * (c / n^2 * |t j|) := mul_le_mul_of_nonneg_left hj hp.le
    _ = _ := by field_simp

/-- Proposition inductive-approximation in the normalization and L¹ measure of
the manuscript. The base estimate itself follows from primitive polytopal
stability by `terminal_of_primitive_stability` in `Terminal.lean`. -/
theorem inductive_approximation_mixedVolume {F : Fan k} (C : Refs k) (S : ℕ → Stage F)
    (ε : ℕ → ℝ) (depth : ℕ) (he : ∀ j, 0 < ε j) (hunit : ∀ j, ε j ≤ 1)
    (terminal : Terminal C (S 0))
    (steps : ∀ m, m < depth → Step (S m) (S (m+1)) ε)
    (locality : ∀ m, m < depth → ∀ j, DisjointLocality ((S (m+1)).refs j))
    (desc : ∀ m, m < depth → ∀ j z, eval z = 0 → AFPart2.inRadical (form ((S (m+1)).refs j)) z)
    (kernel : ∀ m, m < depth → ∀ j r, exactExpression C (eval r) →
      AFPart2.inRadical (form ((S (m+1)).refs j)) r)
    (μ : ℕ → Area (k+2)) (hμ : ∀ j, IsArea ((S depth).refs j) (F.R j) (μ j))
    (f : ℕ → V k) (hf : Asymptotics.IsLittleO atTop (fun j =>
      |form ((S depth).refs j) (f j) (atom (F.R j))| ^ 2 + |form ((S depth).refs j) (f j) (f j)|)
      (fun j => ε j ^ Transfer.exponent depth)) :
    ∃ r : ℕ → V k, (∀ j, exactExpression C (eval (r j))) ∧
      Tendsto (fun j => l1 (μ j) (eval (f j) - eval (r j))) atTop (𝓝 0) := by
  obtain ⟨r,hr,he'⟩ := inductive_approximation C S ε depth he hunit terminal steps locality desc kernel f
    (energy_of_mixedVolume _ _ _ hf)
  exact ⟨r,hr,he'.congr fun j => (actual_error _ _ _ _ _ (hμ j)).symm⟩

end AFPart2.Geometry.Stages
