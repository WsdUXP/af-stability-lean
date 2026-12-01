import AFPart2.Stages

/-! The terminal stage in the polytopal approximation. The primitive input is
the Section 4 estimate applied to the normalized test polytope, together with
the uniform scalar AF bounds of the manuscript. -/
noncomputable section
namespace AFPart2.Geometry.Stages
open Geometry

variable {k : ℕ} {F : Fan k}

/-- Quantitative bounds for orthogonalization against the ball. -/
private theorem terminal_bounds {d L E b x y : ℝ} (hd : 0 < d) (hb : d ≤ b)
    (hL : 0 ≤ L) (hx : x^2 ≤ L*E) (hy : |y| ≤ E) :
    |x/b| ≤ (Real.sqrt L/d)*Real.sqrt E ∧
    Real.sqrt (x^2/b - y) ≤ Real.sqrt (L/d+1)*Real.sqrt E := by
  have hb' := hd.trans_le hb
  have hx' : |x| ≤ Real.sqrt L * Real.sqrt E := by
    rw [← Real.sqrt_mul hL]
    exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hx)
  constructor
  · rw [abs_div,abs_of_pos hb']
    calc
      |x| / b ≤ |x| / d := div_le_div_of_nonneg_left (abs_nonneg _) hd hb
      _ ≤ (Real.sqrt L * Real.sqrt E)/d := div_le_div_of_nonneg_right hx' hd.le
      _ = _ := by ring
  · rw [← Real.sqrt_mul (by positivity : 0 ≤ L/d+1)]
    apply Real.sqrt_le_sqrt
    have hdv := div_le_div_of_nonneg_left (sq_nonneg x) hd hb
    have hbound := div_le_div_of_nonneg_right hx hd.le
    have hy' := (neg_le_abs y).trans hy
    calc
      x^2/b - y ≤ L*E/d + E := by linarith
      _ = _ := by ring

/-- The manuscript's stage-zero estimate. Orthogonalize x against B, apply
primitive polytopal stability, then restore the constant support function
of B and bound its facet L¹ mass. -/
theorem terminal_of_primitive_stability (C : Refs k) (S : Stage F)
    {d L M T : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (bb : ∀ j, d ≤ Q (S.refs j) (atom (ball _)) (atom (ball _)))
    (mass : ∀ j, ∑ i, S.weight j i ≤ M)
    (cross : ∀ j x, Q (S.refs j) x (atom (ball _)) ^ 2 ≤
      L * (|Q (S.refs j) x (atom (F.R j))| ^ 2 + |Q (S.refs j) x x|))
    (stable : ∀ j x, Q (S.refs j) x (atom (ball _)) = 0 →
      ∃ r : V k, exactExpression C (eval r) ∧
        (∑ i, S.weight j i * |F.ev j x i - F.ev j r i|) ≤ T * Real.sqrt (-Q (S.refs j) x x)) :
    Terminal C S := by
  refine ⟨T * Real.sqrt (L/d+1) + M*(Real.sqrt L/d), by positivity, ?_⟩
  intro j x
  let A := Q (S.refs j)
  let B : V k := atom (ball _)
  let b := A B B
  let c := A x B
  let y := A x x
  let E := |A x (atom (F.R j))|^2 + |y|
  let a := c/b
  let u := x - a • B
  have hb : d ≤ b := bb j
  have hb' := hd.trans_le hb
  have ha : a*b = c := div_mul_cancel₀ _ hb'.ne'
  have hsym : A B x = A x B := Q_symm _ _ _
  have hprim : A u B = 0 := by
    change A (x-a • B) B = 0
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr ha.symm
  have hself : -A u u = c^2/b-y := by
    change -A (x-a • B) (x-a • B) = _
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hsym]
    change -(y - a*c - a*(c-a*b)) = _
    rw [ha,sub_self,mul_zero,sub_zero]
    dsimp [a]
    ring
  obtain ⟨ha',hu'⟩ := terminal_bounds hd hb hL (cross j x) (show |y| ≤ E from le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨r,hr,hst⟩ := stable j u hprim
  refine ⟨r,hr,?_⟩
  change _ ≤ T * Real.sqrt (-A u u) at hst
  rw [hself] at hst
  have hdist (i : Fin (F.N j)) : |F.ev j x i - F.ev j u i| = |a| := by
    change |eval x (F.u j i) - eval (x-a • atom (ball _)) (F.u j i)| = _
    simp [smul_eq_mul]
  calc
    _ ≤ ∑ i, S.weight j i * (|F.ev j u i - F.ev j r i| + |a|) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (S.positive j i)
      simpa only [hdist,add_comm |a|] using abs_sub_le (F.ev j x i) (F.ev j u i) (F.ev j r i)
    _ = (∑ i, S.weight j i * |F.ev j u i - F.ev j r i|) + (∑ i, S.weight j i)*|a| := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    _ ≤ T * (Real.sqrt (L/d+1)*Real.sqrt E) + M*((Real.sqrt L/d)*Real.sqrt E) :=
      add_le_add (hst.trans (mul_le_mul_of_nonneg_left hu' hT))
        (mul_le_mul (mass j) ha' (abs_nonneg _) hM)
    _ = _ := by change _ = (T*Real.sqrt (L/d+1) + M*(Real.sqrt L/d))*Real.sqrt E; ring

/-- The three scalar AF bounds used in `Stages.Step` all follow from this
uniform estimate. Its inputs are the primitive AF inequality and lower/upper
bounds on mixed volumes of the two reference tests. -/
theorem uniform_af_squared (D : ℕ → Refs k) (T X : ℕ → V k) {d M : ℝ}
    (hd : 0 < d) (hTT : ∀ j, d ≤ Q (D j) (T j) (T j))
    (hXT : ∀ j, 0 ≤ Q (D j) (X j) (T j))
    (hM : ∀ j, Q (D j) (X j) (T j) ≤ M)
    (hXX : ∀ j, 0 ≤ Q (D j) (X j) (X j))
    (haf : ∀ j, Stability.PrimitiveAF (Q (D j)) (T j)) :
    ∃ L ≥ (0:ℝ), ∀ j z, Q (D j) z (X j) ^ 2 ≤
      L * (Q (D j) z (T j) ^ 2 + |Q (D j) z z|) := by
  let c := 2 * M / min 1 d
  have hMpos := (hXT 0).trans (hM 0)
  have hmin := lt_min one_pos hd
  have hc : 0 ≤ c := div_nonneg (by positivity) hmin.le
  refine ⟨2*c^2,by positivity,?_⟩
  intro j z
  let A := Q (D j)
  have hcoef : 2*A (X j) (T j) / min 1 (A (T j) (T j)) ≤ c :=
    div_le_div₀ (mul_nonneg (by norm_num) hMpos) (mul_le_mul_of_nonneg_left (hM j) (by norm_num))
      hmin (min_le_min_left _ (hTT j))
  let a := |A z (T j)|
  let b := Real.sqrt |A z z|
  have hbound : |A z (X j)| ≤ c*(a+b) := (Stability.af_estimate A (T j) (X j) z (Q_symm _)
    (hd.trans_le (hTT j)) (haf j) (hXT j) (hXX j)).trans
    (mul_le_mul_of_nonneg_right hcoef (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  have hsq : A z (X j)^2 ≤ c^2*(a+b)^2 := by
    rw [← mul_pow,← sq_abs (A z (X j))]
    exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
  have hsum : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have ha : a^2 = A z (T j)^2 := sq_abs _
  have hb : b^2 = |A z z| := Real.sq_sqrt (abs_nonneg _)
  calc
    _ ≤ c^2 * (2*(a^2+b^2)) := hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg c))
    _ = _ := by rw [ha,hb]; ring

end AFPart2.Geometry.Stages
