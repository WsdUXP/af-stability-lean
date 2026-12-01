import AFPart2.Stability
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The quadratic projection in Section 5

For the geometric application the vector space is the primitive space of fan-PL
functions, `A` is minus the polarized mixed volume times the ambient dimension,
and `B` is integration of the product against the facet measure divided by the
support function of the auxiliary polytope. Both forms may be singular. Their
positive semidefiniteness and symmetry are the only inputs to the variational step.
-/

namespace AFPart2.Diagonal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

/-- Every isotropic vector of a positive semidefinite symmetric form is in its radical. -/
theorem radical_of_self_zero (B : Form V) (symm : ∀ x y, B x y = B y x)
    (psd : ∀ x, 0 ≤ B x x) {x : V} (hx : B x x = 0) (y : V) : B x y = 0 := by
  by_contra hn
  let c : ℝ := -(B y y + 1) / (2 * B x y)
  have hc : c * (2 * B x y) = -(B y y + 1) := by
    dsimp [c]
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have h := psd (y + c • x)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hx, mul_zero, add_zero, symm y x] at h
  linarith only [h, hc]

/-- Finite-dimensional projection, including existence, first variation and the
comparison with the trial function. This applies to semidefinite penalty forms. -/
theorem exists_diagonal_projection [FiniteDimensional ℝ V] (A B : Form V)
    (symA : ∀ x y, A x y = A y x) (symB : ∀ x y, B x y = B y x)
    (posA : ∀ x, 0 ≤ A x x) (posB : ∀ x, 0 ≤ B x x) {t : ℝ} (ht : 0 < t)
    (g : V) :
    ∃ v : V, (∀ u, A v u = t * B (g - v) u) ∧
      (∀ w, A v v + t * B (g - v) (g - v) ≤ A w w + t * B (g - w) (g - w)) ∧
      A v v + t * B (g - v) (g - v) ≤ A g g := by
  let Q : Form V := A + t • B
  have hQ (x y : V) : Q x y = A x y + t * B x y := rfl
  have memAnn : t • B g ∈ (LinearMap.ker Q).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    have hself := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) x
    change Q x x = 0 at hself
    rw [hQ] at hself
    have hB : B x x = 0 := by
      by_contra hz
      have := mul_pos ht (lt_of_le_of_ne (posB x) (Ne.symm hz))
      linarith [posA x]
    have hbg := radical_of_self_zero B symB posB hB g
    change t * B g x = 0
    rw [symB g x, hbg, mul_zero]
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at memAnn
  obtain ⟨v, hv⟩ := memAnn
  have euler (u : V) : A v u = t * B (g - v) u := by
    have e := DFunLike.congr_fun hv u
    change Q u v = t * B g u at e
    rw [hQ, symA u v, symB u v] at e
    simp only [map_sub, LinearMap.sub_apply]
    linarith
  have optimal (w : V) :
      A v v + t * B (g - v) (g - v) ≤ A w w + t * B (g - w) (g - w) := by
    have he := euler (w - v)
    have ha := posA (w - v)
    have hb := mul_nonneg ht.le (posB (w - v))
    simp only [map_sub, LinearMap.sub_apply, symA w v, symB w g, symB v g, symB w v] at *
    linarith only [he, ha, hb]
  exact ⟨v, euler, optimal, by simpa using optimal g⟩

/-- Passing from tests in the primitive space to all fan-PL tests. -/
theorem ext_of_primitive {p a b : V →ₗ[ℝ] ℝ} {r : V} (hr : p r ≠ 0)
    (hker : ∀ x, p x = 0 → a x = b x) (hball : a r = b r) : a = b := by
  ext x
  let c := p x / p r
  have hpr : p (x - c • r) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, c, div_mul_cancel₀ _ hr, sub_self]
  have eqn := hker _ hpr
  simpa only [map_sub, map_smul, smul_eq_mul, hball, sub_left_inj] using eqn

/-- Comparison of energies yields both little-o estimates (42) and (43).
The positive sequence `t` represents the power of the approximation error. -/
theorem projection_rates {J : Type*} (l : Filter J) {energy penalty trial t : J → ℝ}
    (ht : ∀ i, 0 < t i) (he : ∀ i, 0 ≤ energy i) (hp : ∀ i, 0 ≤ penalty i)
    (hcomp : ∀ i, energy i + t i * penalty i ≤ trial i)
    (htrial : Asymptotics.IsLittleO l trial t) :
    Asymptotics.IsLittleO l energy t ∧ Asymptotics.IsLittleO l penalty (fun _ => (1 : ℝ)) := by
  have htrialpos (i : J) : 0 ≤ trial i :=
    (add_nonneg (he i) (mul_nonneg (ht i).le (hp i))).trans (hcomp i)
  constructor
  · apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [htrial.bound hc] with i hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (htrialpos i)] at hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (he i)]
    exact ((le_add_of_nonneg_right (mul_nonneg (ht i).le (hp i))).trans (hcomp i)).trans hi
  · apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [htrial.bound hc] with i hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (htrialpos i), abs_of_pos (ht i)] at hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hp i), abs_one, mul_one]
    apply le_of_mul_le_mul_left (a := t i) _ (ht i)
    calc
      t i * penalty i ≤ trial i := (le_add_of_nonneg_left (he i)).trans (hcomp i)
      _ ≤ t i * c := by simpa only [mul_comm c] using hi

/-- The weighted Cauchy–Schwarz estimate on the finite set of facet normals.
Zero facet weights are allowed. -/
theorem facet_L1_sq_le {ι : Type*} (s : Finset ι) (m h f : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hh : ∀ i ∈ s, 0 < h i) :
    (∑ i ∈ s, m i * |f i|) ^ 2 ≤
      (∑ i ∈ s, m i * f i ^ 2 / h i) * ∑ i ∈ s, m i * h i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro i hi
    exact div_nonneg (mul_nonneg (hm i hi) (sq_nonneg _)) (hh i hi).le
  · intro i hi
    exact mul_nonneg (hm i hi) (hh i hi).le
  · intro i hi
    rw [mul_pow, sq_abs]
    field_simp [ne_of_gt (hh i hi)]

section Facets

variable {ι : Type*} [Fintype ι]

/-- On the facet normals, the penalty form has diagonal weights `mass i / h i`. -/
noncomputable def facetPenalty (mass h : ι → ℝ) : Form (ι → ℝ) :=
  ∑ i, (mass i / h i) • (LinearMap.mul ℝ ℝ).compl₁₂
    (LinearMap.proj i) (LinearMap.proj i)

theorem facetPenalty_apply (mass h x y : ι → ℝ) :
    facetPenalty mass h x y = ∑ i, (mass i / h i) * (x i * y i) := by
  simp [facetPenalty, LinearMap.sum_apply, LinearMap.compl₁₂_apply]

theorem facetPenalty_symm (mass h x y : ι → ℝ) :
    facetPenalty mass h x y = facetPenalty mass h y x := by
  simp only [facetPenalty_apply, mul_comm (x _) (y _)]

theorem facetPenalty_nonneg (mass h : ι → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (hh : ∀ i, 0 < h i) (x : ι → ℝ) : 0 ≤ facetPenalty mass h x x := by
  rw [facetPenalty_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hm i) (hh i).le) (mul_self_nonneg _)

/-- Finite-facet form of the projection lemma. `A` is the negative mixed-volume
matrix, `h` is the vector of support numbers of the auxiliary polytope, and
`mass` gives the atoms of its mixed area measure. Symmetry, the representation
of the mixed volume against `h`, and the primitive AF inequality are explicit
inputs. The atomic Euler equation holds at *every* facet, including zero-mass ones. -/
theorem finite_facet_projection [DecidableEq ι] (A : Form (ι → ℝ)) (mass h g : ι → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hh : ∀ i, 0 < h i)
    (hsym : ∀ x y, A x y = A y x)
    (harea : ∀ x, A x h = -facetPenalty mass h x h)
    (hvol : facetPenalty mass h h h ≠ 0)
    (haf : ∀ x, facetPenalty mass h x h = 0 → 0 ≤ A x x)
    (hg : facetPenalty mass h g h = 0) {t : ℝ} (ht : 0 < t) :
    ∃ v : ι → ℝ, facetPenalty mass h v h = 0 ∧
      A v v + t * facetPenalty mass h (g - v) (g - v) ≤ A g g ∧
      ∀ i, -A v (Pi.single i 1) = t * ((v i - g i) / h i) * mass i := by
  let B := facetPenalty mass h
  let p := B.flip h
  let P := p.ker
  let G : P := ⟨g, hg⟩
  obtain ⟨v, he, -, hc⟩ := exists_diagonal_projection
    (A.compl₁₂ P.subtype P.subtype) (B.compl₁₂ P.subtype P.subtype)
    (fun x y => hsym x y) (fun x y => facetPenalty_symm mass h x y)
    (fun x => haf x x.property) (fun x => facetPenalty_nonneg mass h hm hh x) ht G
  have hv : p v = 0 := v.property
  have hglobal : A v.val = t • B (g - v.val) := by
    apply ext_of_primitive (p := p) (r := h) hvol
    · intro x hx
      exact he ⟨x, hx⟩
    · change A v.val h = t * B (g - v.val) h
      have hv' : B v.val h = 0 := hv
      change B g h = 0 at hg
      rw [harea, show facetPenalty mass h v.val h = 0 from hv', map_sub,
        LinearMap.sub_apply, hg, hv']
      simp
  refine ⟨v.val, hv, hc, ?_⟩
  intro i
  have he' := DFunLike.congr_fun hglobal (Pi.single i 1)
  change A v.val (Pi.single i 1) = t * B (g - v.val) (Pi.single i 1) at he'
  rw [he', facetPenalty_apply]
  simp only [Pi.sub_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

end Facets


/-- Cauchy–Schwarz plus a uniform moment bound gives the last L¹ estimate. -/
theorem facet_l1_vanishes {J : Type*} (l : Filter J) {I : J → Type*} [∀ j, Fintype (I j)]
    (m h x : (j : J) → I j → ℝ) (hm : ∀ j i, 0 ≤ m j i) (hh : ∀ j i, 0 < h j i)
    {M : ℝ} (hM : ∀ j, ∑ i, m j i * h j i ≤ M)
    (hpen : Asymptotics.IsLittleO l (fun j => facetPenalty (m j) (h j) (x j) (x j))
      (fun _ => (1 : ℝ))) :
    Filter.Tendsto (fun j => ∑ i, m j i * |x j i|) l (nhds 0) := by
  let D := fun j => facetPenalty (m j) (h j) (x j) (x j)
  have hD (j) : 0 ≤ D j := facetPenalty_nonneg _ _ (hm j) (hh j) _
  have he := (Asymptotics.isLittleO_one_iff ℝ).mp hpen
  have hlim : Filter.Tendsto (fun j => Real.sqrt (D j * M)) l (nhds 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using (he.mul_const M).sqrt
  apply squeeze_zero (fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hm j i) (abs_nonneg _)) _ hlim
  intro j
  have hw : (∑ i, m j i * x j i ^ 2 / h j i) = D j := by
    unfold D
    rw [facetPenalty_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Real.le_sqrt_of_sq_le
  have hs := facet_L1_sq_le Finset.univ (m j) (h j) (x j) (fun i _ => hm j i)
    (fun i _ => hh j i)
  rw [hw] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (hM j) (hD j))

/-- Equations (42), (43), (44) and L¹ convergence in a single statement. The
reference fan and its number of faces can vary with the index. The input `g` is
the primitive PL interpolant; its small-energy estimate must be derived from
the original virtual body by geometric interpolation. -/
theorem diagonal_projection {J : Type*} (l : Filter J) {I : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (A : (j : J) → Form (I j → ℝ)) (m h g : (j : J) → I j → ℝ)
    (hm : ∀ j i, 0 ≤ m j i) (hh : ∀ j i, 0 < h j i)
    (hsym : ∀ j x y, A j x y = A j y x)
    (harea : ∀ j x, A j x (h j) = -facetPenalty (m j) (h j) x (h j))
    (hvol : ∀ j, facetPenalty (m j) (h j) (h j) (h j) ≠ 0)
    (haf : ∀ j x, facetPenalty (m j) (h j) x (h j) = 0 → 0 ≤ A j x x)
    (hg : ∀ j, facetPenalty (m j) (h j) (g j) (h j) = 0)
    {t : J → ℝ} (ht : ∀ j, 0 < t j)
    (htrial : Asymptotics.IsLittleO l (fun j => A j (g j) (g j)) t)
    {M : ℝ} (hM : ∀ j, ∑ i, m j i * h j i ≤ M) :
    ∃ v : (j : J) → I j → ℝ,
      (∀ j, facetPenalty (m j) (h j) (v j) (h j) = 0) ∧
      Asymptotics.IsLittleO l (fun j => A j (v j) (v j)) t ∧
      Asymptotics.IsLittleO l
        (fun j => facetPenalty (m j) (h j) (g j - v j) (g j - v j)) (fun _ => (1 : ℝ)) ∧
      (∀ j i, -A j (v j) (Pi.single i 1) = t j * ((v j i - g j i) / h j i) * m j i) ∧
      Filter.Tendsto (fun j => ∑ i, m j i * |g j i - v j i|) l (nhds 0) := by
  choose v hprim hcomp hatom using fun j => finite_facet_projection (A j) (m j) (h j) (g j)
    (hm j) (hh j) (hsym j) (harea j) (hvol j) (haf j) (hg j) (ht j)
  have hpenpos j := facetPenalty_nonneg (m j) (h j) (hm j) (hh j) (g j - v j)
  obtain ⟨hE, hP⟩ := projection_rates l ht (fun j => haf j _ (hprim j)) hpenpos hcomp htrial
  exact ⟨v, hprim, hE, hP, hatom, facet_l1_vanishes l m h (fun j => g j - v j) hm hh hM hP⟩


/-- The PL trial function: a facet restriction and a linear lift of facet values
are enough. The support-of-the-mixed-measure input appears exactly as `hpair`.
The resulting estimate is the input energy for `diagonal_projection`. -/
theorem interpolation_input {W : Type*} [AddCommGroup W] [Module ℝ W] {ι : Type*}
    (Q : Form W) (ev : W →ₗ[ℝ] (ι → ℝ)) (lift : (ι → ℝ) →ₗ[ℝ] W)
    (h : ι → ℝ) (f : W) (hsym : ∀ x y, Q x y = Q y x)
    (hP : ∀ x y, ev (lift y) x = y x)
    (hpair : ∀ x y, Q x (lift y) = Q (lift (ev x)) (lift y))
    (hvol : 0 < Q (lift h) (lift h)) (haf : Stability.PrimitiveAF Q (lift h)) :
    let R := lift h
    let a := Q f R / Q R R
    let g := ev f - a • h
    Q (lift g) R = 0 ∧
      0 ≤ -Q (lift g) (lift g) ∧
      -Q (lift g) (lift g) ≤ (Q f R) ^ 2 / Q R R - Q f f ∧
      ∀ i, ev f i - ev (lift g) i = a * h i := by
  let R := lift h
  let p := lift (ev f)
  let a := Q f R / Q R R
  have hnorm : Q (f - p) R = 0 := by
    change Q (f - lift (ev f)) (lift h) = 0
    simp only [map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr (hpair f h)
  have horth : Q (f - p) p = 0 := by
    change Q (f - lift (ev f)) (lift (ev f)) = 0
    simp only [map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr (hpair f (ev f))
  obtain ⟨ht, hres, hpos, hsplit⟩ := Stability.interpolation_split Q R f p hsym hvol haf hnorm horth
  dsimp only
  have hw : lift (ev f - a • h) = p - a • R := by simp [p,R]
  change Q (lift (ev f - a • h)) R = 0 ∧ _
  rw [hw]
  refine ⟨ht, hpos, ?_, ?_⟩
  · linarith only [hres, hsplit]
  · intro i
    change ev f i - ev (p - a • R) i = a * h i
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, p, R, hP]
    ring

/-- A uniform lower bound on the reference volume converts the energy of the
original virtual body into the energy scale needed by the trial function. -/
theorem interpolation_rate {J : Type*} (l : Filter J) {vol cross self trial t : J → ℝ}
    {d : ℝ} (hd : 0 < d) (hdv : ∀ j, d ≤ vol j)
    (hpos : ∀ j, 0 ≤ trial j)
    (hupper : ∀ j, trial j ≤ (cross j)^2 / vol j - self j)
    (hin : Asymptotics.IsLittleO l (fun j => |cross j|^2 + |self j|) t) :
    Asymptotics.IsLittleO l trial t := by
  let K := 1 + d⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [hin.bound (div_pos hc hK)] with j hj
  have hraw : 0 ≤ |cross j| ^ 2 + |self j| := add_nonneg (sq_nonneg _) (abs_nonneg _)
  have hdiv : (cross j)^2 / vol j ≤ (cross j)^2 / d :=
    div_le_div_of_nonneg_left (sq_nonneg _) hd (hdv j)
  have hraw' : trial j ≤ K * (|cross j| ^ 2 + |self j|) := by
    rw [sq_abs]
    dsimp [K]
    have hInv := inv_nonneg.mpr hd.le
    have ha := mul_nonneg hInv (abs_nonneg (self j))
    have haux := hupper j
    simp only [div_eq_mul_inv] at haux hdiv
    linarith only [haux, hdiv, neg_le_abs (self j), sq_nonneg (cross j), ha]
  simp only [Real.norm_eq_abs, abs_of_nonneg (hpos j)]
  simp only [Real.norm_eq_abs, abs_of_nonneg hraw] at hj
  calc
    trial j ≤ K * (|cross j| ^ 2 + |self j|) := hraw'
    _ ≤ K * (c / K * |t j|) := mul_le_mul_of_nonneg_left hj hK.le
    _ = c * |t j| := by field_simp

/-- Transfer the L¹ error from the primitive interpolant back to the original
function using a triangle inequality on the facet normals. -/
theorem transfer_l1_original {J : Type*} (l : Filter J) {I : J → Type*} [∀ j, Fintype (I j)]
    (m f g v : (j : J) → I j → ℝ) (hm : ∀ j i, 0 ≤ m j i)
    (hfg : Filter.Tendsto (fun j => ∑ i, m j i * |f j i - g j i|) l (nhds 0))
    (hgv : Filter.Tendsto (fun j => ∑ i, m j i * |g j i - v j i|) l (nhds 0)) :
    Filter.Tendsto (fun j => ∑ i, m j i * |f j i - v j i|) l (nhds 0) := by
  apply squeeze_zero (fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hm j i) (abs_nonneg _))
    _ (by simpa only [zero_add] using hfg.add hgv)
  intro j
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hm j i)


/-- The normalization of the original virtual body costs little in L¹. The
bound on the scale holds in the application because ε≤1 and its exponent is
nonnegative. The only facet input is the exact difference `(cross/vol)h`. -/
theorem interpolation_l1 {J : Type*} (l : Filter J) {I : J → Type*} [∀ j, Fintype (I j)]
    (m h f g : (j : J) → I j → ℝ) (hm : ∀ j i, 0 ≤ m j i) (hh : ∀ j i, 0 ≤ h j i)
    {vol cross self t : J → ℝ} {d M : ℝ} (hd : 0 < d) (hdv : ∀ j, d ≤ vol j)
    (ht : ∀ j, |t j| ≤ 1) (hM : ∀ j, ∑ i, m j i * h j i ≤ M)
    (hr : ∀ j i, f j i - g j i = (cross j / vol j) * h j i)
    (hin : Asymptotics.IsLittleO l (fun j => |cross j| ^ 2 + |self j|) t) :
    Filter.Tendsto (fun j => ∑ i, m j i * |f j i - g j i|) l (nhds 0) := by
  let raw j := |cross j| ^ 2 + |self j|
  have hbounded : Asymptotics.IsBigO l t (fun _ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Filter.Eventually.of_forall fun j => by simpa [Real.norm_eq_abs] using ht j
  have hraw : Filter.Tendsto raw l (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp (hin.trans_isBigO hbounded)
  have hc : Filter.Tendsto (fun j => |cross j|) l (nhds 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) _ (by simpa using hraw.sqrt)
    intro j
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (abs_nonneg _))
  have hc' : Filter.Tendsto (fun j => |cross j| / d * M) l (nhds 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using (hc.mul_const d⁻¹).mul_const M
  apply squeeze_zero (fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hm j i) (abs_nonneg _)) _ hc'
  intro j
  have hj : 0 < vol j := hd.trans_le (hdv j)
  calc
    ∑ i, m j i * |f j i - g j i| = |cross j| / vol j * ∑ i, m j i * h j i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hr j i, abs_mul, abs_div, abs_of_pos hj, abs_of_nonneg (hh j i)]
      ring
    _ ≤ (|cross j| / d) * ∑ i, m j i * h j i :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hd (hdv j))
        (Finset.sum_nonneg fun i _ => mul_nonneg (hm j i) (hh j i))
    _ ≤ |cross j| / d * M := mul_le_mul_of_nonneg_left (hM j) (div_nonneg (abs_nonneg _) hd.le)


/-- Lemma 5 (diagonal projection) starting with the *original* virtual body.
`Q` includes the dimension factor in the mixed-volume formula. `ev` records
facet values and `L` is interpolation on a simple fan. The four geometric
facts needed are interpolation, support of the interpolant's mixed measure on
the fan, the mixed-volume integral identity for the reference polytope, and AF.
The conclusion proves all three estimates/identities and the final L¹ claim.
No boundedness of the dimensions or numbers of facets is required. -/
theorem diagonal_projection_original {W J : Type*} [AddCommGroup W] [Module ℝ W]
    (l : Filter J) {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : J → Form W) (ev : (j : J) → W →ₗ[ℝ] (I j → ℝ))
    (L : (j : J) → (I j → ℝ) →ₗ[ℝ] W) (m h : (j : J) → I j → ℝ) (f : J → W)
    (hm : ∀ j i, 0 ≤ m j i) (hh : ∀ j i, 0 < h j i)
    (hsym : ∀ j x y, Q j x y = Q j y x)
    (hPL : ∀ j y, ev j (L j y) = y)
    (hpair : ∀ j x y, Q j x (L j y) = Q j (L j (ev j x)) (L j y))
    (harea : ∀ j x, Q j x (L j (h j)) = facetPenalty (m j) (h j) (ev j x) (h j))
    (haf : ∀ j, Stability.PrimitiveAF (Q j) (L j (h j)))
    {d M : ℝ} (hd : 0 < d) (hvol : ∀ j, d ≤ Q j (L j (h j)) (L j (h j)))
    (hM : ∀ j, ∑ i, m j i * h j i ≤ M) {t : J → ℝ} (ht : ∀ j, 0 < t j)
    (ht₁ : ∀ j, t j ≤ 1)
    (hin : Asymptotics.IsLittleO l
      (fun j => |Q j (f j) (L j (h j))| ^ 2 + |Q j (f j) (f j)|) t) :
    let R := fun j => L j (h j)
    let g := fun j => ev j (f j) - (Q j (f j) (R j) / Q j (R j) (R j)) • h j
    ∃ v : (j : J) → I j → ℝ,
      (∀ j, Q j (L j (v j)) (R j) = 0) ∧
      Asymptotics.IsLittleO l (fun j => -Q j (L j (v j)) (L j (v j))) t ∧
      Asymptotics.IsLittleO l
        (fun j => facetPenalty (m j) (h j) (g j - v j) (g j - v j)) (fun _ => (1 : ℝ)) ∧
      (∀ j i, Q j (L j (v j)) (L j (Pi.single i 1)) =
        t j * ((v j i - g j i) / h j i) * m j i) ∧
      Filter.Tendsto (fun j => ∑ i, m j i * |ev j (f j) i - v j i|) l (nhds 0) := by
  let R := fun j => L j (h j)
  let g := fun j => ev j (f j) - (Q j (f j) (R j) / Q j (R j) (R j)) • h j
  let A := fun j => - (Q j).compl₁₂ (L j) (L j)
  have hA (j) (x y : I j → ℝ) : A j x y = -Q j (L j x) (L j y) := rfl
  have hmass (j) x : Q j (L j x) (R j) = facetPenalty (m j) (h j) x (h j) := by
    simpa only [hPL] using harea j (L j x)
  have hp (j) := interpolation_input (Q j) (ev j) (L j) (h j) (f j) (hsym j)
    (fun i x => congrFun (hPL j x) i) (hpair j) (hd.trans_le (hvol j)) (haf j)
  have hraw := interpolation_rate l hd hvol (fun j => (hp j).2.1) (fun j => (hp j).2.2.1) hin
  have hneg (j) x (hx : facetPenalty (m j) (h j) x (h j) = 0) : 0 ≤ A j x x :=
    neg_nonneg.mpr (haf j _ ((hmass j x).trans hx))
  have hcorr (j i) : ev j (f j) i - g j i = (Q j (f j) (R j) / Q j (R j) (R j)) * h j i := by
    simpa only [hPL] using (hp j).2.2.2 i
  obtain ⟨v, hprim, hE, hD, hatom, hgv⟩ := diagonal_projection l A m h g hm hh
    (fun j x y => by simp only [hA, hsym j (L j x) (L j y)])
    (fun j x => congrArg Neg.neg (hmass j x))
    (fun j => by rw [← hmass]; exact (hd.trans_le (hvol j)).ne')
    hneg (fun j => (hmass j (g j)).symm.trans (hp j).1) ht hraw hM
  have hfg := interpolation_l1 l m h (fun j => ev j (f j)) g hm (fun j i => (hh j i).le)
    hd hvol (fun j => by simpa only [abs_of_pos (ht j)] using ht₁ j) hM hcorr hin
  refine ⟨v, fun j => (hmass j _).trans (hprim j), hE, hD, ?_, ?_⟩
  · intro j i
    simpa only [hA, neg_neg] using hatom j i
  · exact transfer_l1_original l m (fun j => ev j (f j)) g v hm hfg hgv

end AFPart2.Diagonal
