import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two transfer arguments of Part II

Each finite index represents a facet normal of the simple polytope at that stage.
Weights are atomic mixed area measures. The face AF inequality, domination of
the weights, the Euler equation and the indicated scalar AF estimates are
explicit hypotheses. Thus the results also apply to arbitrary finite data
satisfying the same hypotheses. Integrals denoting mixed volumes absorb the
factor `n` in the scalar estimates.
-/

open Filter Topology BigOperators

namespace AFPart2.Transfer

/-- The exponent `a_m` of the paper. Each step uses `t² = ε s`. -/
noncomputable def exponent (m : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ m

theorem exponent_lt_one (m : ℕ) : exponent m < 1 := by
  unfold exponent
  have : 0 < (1 / 2 : ℝ) ^ m := by positivity
  linarith

theorem exponent_step (m : ℕ) : 2 * exponent (m+1) = 1 + exponent m := by
  simp only [exponent, pow_succ]
  ring

theorem scale_step {ε : ℝ} (he : 0 < ε) (m : ℕ) :
    (ε ^ exponent (m+1)) ^ 2 = ε * ε ^ exponent m := by
  calc
    (ε ^ exponent (m+1)) ^ 2 = ε ^ (exponent (m+1) + exponent (m+1)) := by
      rw [Real.rpow_add he, pow_two]
    _ = ε ^ (1 + exponent m) := by rw [← two_mul, exponent_step]
    _ = ε * ε ^ exponent m := by rw [Real.rpow_add he, Real.rpow_one]

theorem scale_order {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (m : ℕ) :
    ε ^ exponent (m+1) ≤ ε ^ exponent m := by
  apply Real.rpow_le_rpow_of_exponent_ge he he₁
  linarith [exponent_step m, exponent_lt_one m]

/-- Equation (45) at a single atom, including the zero-weight case.
Here `d = (f - g) / h_R`, `t = ε^a`, and `s = ε^(2*a-1)`. -/
theorem faceBound {ε t s w b d y z : ℝ}
    (he : 0 < ε) (hs : 0 ≤ s) (hw : 0 ≤ w) (hscale : t ^ 2 = ε * s)
    (hdom : ε * w ≤ b) (heuler : z = t * d * w)
    (hAF : 0 < b → y * b ≤ z ^ 2) (hzero : w = 0 → y ≤ 0) :
    y ≤ s * d ^ 2 * w := by
  rcases hw.eq_or_lt with h | h
  · simpa [← h] using hzero h.symm
  · have hεw := mul_pos he h
    have hAF' := hAF (hεw.trans_le hdom)
    rw [heuler] at hAF'
    rcases le_total y 0 with hy | hy
    · exact hy.trans (by positivity)
    apply le_of_mul_le_mul_right (show y * (ε * w) ≤ (s * d ^ 2 * w) * (ε * w) from ?_) hεw
    calc
      y * (ε * w) ≤ y * b := mul_le_mul_of_nonneg_left hdom hy
      _ ≤ (t * d * w) ^ 2 := hAF'
      _ = (s * d ^ 2 * w) * (ε * w) := by rw [mul_pow, mul_pow, hscale]; ring

/-- Sum against a nonnegative test function dominated by a multiple of `h_R`. -/
theorem integrateFaceBound {ι : Type*} [Fintype ι]
    {s K : ℝ} {w d y h p : ι → ℝ} (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (hface : ∀ i, y i ≤ s * d i ^ 2 * w i)
    (hp : ∀ i, 0 ≤ p i) (hdom : ∀ i, p i ≤ K * h i) :
    ∑ i, p i * y i ≤ (K * s) * ∑ i, d i ^ 2 * h i * w i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    p i * y i ≤ p i * (s * d i ^ 2 * w i) := mul_le_mul_of_nonneg_left (hface i) (hp i)
    _ ≤ (K * h i) * (s * d i ^ 2 * w i) :=
      mul_le_mul_of_nonneg_right (hdom i) (by have := hw i; positivity)
    _ = _ := by ring

/-- The signed energy in the preceding collection is controlled by testing the
face inequality against both `h_P` and `h_C - h_P`. -/
theorem oldEnergyBound {ι : Type*} [Fintype ι]
    {s K : ℝ} {w d y h p c : ι → ℝ} (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i)
    (hface : ∀ i, y i ≤ s * d i ^ 2 * w i)
    (hp : ∀ i, 0 ≤ p i) (hpc : ∀ i, p i ≤ c i)
    (hpK : ∀ i, p i ≤ K * h i) (hdK : ∀ i, c i - p i ≤ K * h i) :
    |∑ i, p i * y i| ≤ |∑ i, c i * y i| + (K * s) * ∑ i, d i ^ 2 * h i * w i := by
  have h₁ := integrateFaceBound (h := h) hs hw hface hp hpK
  have h₂ := integrateFaceBound (h := h) hs hw hface (fun i ↦ sub_nonneg.mpr (hpc i)) hdK
  simp_rw [sub_mul] at h₂
  rw [Finset.sum_sub_distrib] at h₂
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (∑ i, c i * y i)]
  · linarith [abs_nonneg (∑ i, c i * y i)]

/-- The scalar conclusion of the two consecutive applications of the AF estimate.
The input `upper` is the integrated face bound and `old` is the signed energy
in the new collection. -/
theorem energyComparison {x b q old upper L : ℝ} (hL : 0 ≤ L)
    (hcross : b ^ 2 ≤ L * |old|) (hAF : x ^ 2 ≤ L * (b ^ 2 + |q|))
    (hq : |q| ≤ |old| + upper) :
    x ^ 2 + |q| ≤ (L * (L + 1) + 1) * |old| + (L + 1) * upper := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hcross hq) hL
  linarith

/-- Limit form of the forward transfer. The comparison is pointwise and all
constants are uniform in the finite approximations. The old and new scales
are `t` and `s` respectively. -/
theorem transferEnergy {x b q old E t s : ℕ → ℝ} {K L : ℝ}
    (hL : 0 ≤ L) (ht : ∀ j, 0 < t j) (hts : ∀ j, t j ≤ s j)
    (hcross : ∀ j, b j ^ 2 ≤ L * |old j|)
    (hAF : ∀ j, x j ^ 2 ≤ L * (b j ^ 2 + |q j|))
    (hq : ∀ j, |q j| ≤ |old j| + (K * s j) * E j)
    (hold : Tendsto (fun j ↦ |old j| / t j) atTop (𝓝 0))
    (hE : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun j ↦ (x j ^ 2 + |q j|) / s j) atTop (𝓝 0) := by
  let A := L * (L + 1) + 1
  let B := (L + 1) * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlim : Tendsto (fun j ↦ A * (|old j| / t j) + B * E j) atTop (𝓝 0) := by
    simpa using (hold.const_mul A).add (hE.const_mul B)
  apply squeeze_zero (fun j ↦ div_nonneg (by positivity) ((ht j).le.trans (hts j))) _ hlim
  intro j
  have hs := (ht j).trans_le (hts j)
  have hfrac : |old j| / s j ≤ |old j| / t j :=
    div_le_div_of_nonneg_left (abs_nonneg _) (ht j) (hts j)
  calc
    (x j ^ 2 + |q j|) / s j
        ≤ (A * |old j| + (L + 1) * ((K * s j) * E j)) / s j :=
      div_le_div_of_nonneg_right (energyComparison hL (hcross j) (hAF j) (hq j)) hs.le
    _ = A * (|old j| / s j) + B * E j := by dsimp [B]; field_simp
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hfrac hA) _

/-- Triangle inequality and mixed-measure domination for the backward step.
The common measure has weights `p`; `u` and `v` are the forward and backward
reference measures. -/
theorem transferL1Bound {ι : Type*} [Fintype ι]
    {f g r p u v : ι → ℝ} {L : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ u i) (hv : ∀ i, p i ≤ L * v i) :
    ∑ i, |f i - r i| * p i
      ≤ (∑ i, |f i - g i| * u i) + L * ∑ i, |g i - r i| * v i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := abs_sub_le (f i) (g i) (r i)
  calc
    |f i - r i| * p i ≤ (|f i - g i| + |g i - r i|) * p i :=
      mul_le_mul_of_nonneg_right h (hp i)
    _ = |f i - g i| * p i + |g i - r i| * p i := add_mul _ _ _
    _ ≤ |f i - g i| * u i + |g i - r i| * (L * v i) :=
      add_le_add (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))
    _ = _ := by ring

/-- Backward convergence from the finite-measure estimate, the absolute-value
energy identity, and the AF estimate. Here `mass` is the desired integral and
`q` is the energy, identified with the forward energy by the absolute-value
identity and the kernel property of `r`. -/
theorem transferRepresentation {mass cross gap prior q : ℕ → ℝ} {K L : ℝ}
    (hm : ∀ j, 0 ≤ mass j) (hc : ∀ j, 0 ≤ cross j)
    (hcross : ∀ j, cross j ≤ gap j + L * prior j)
    (hAF : ∀ j, mass j ^ 2 ≤ K * (cross j ^ 2 + |q j|))
    (hgap : Tendsto gap atTop (𝓝 0)) (hprior : Tendsto prior atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto mass atTop (𝓝 0) := by
  have h₁ : Tendsto cross atTop (𝓝 0) :=
    squeeze_zero hc hcross (by simpa using hgap.add (hprior.const_mul L))
  have h₂ : Tendsto (fun j ↦ mass j ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hAF (by simpa using ((h₁.pow 2).add hq.abs).const_mul K)
  simpa [Real.sqrt_sq (hm _)] using h₂.sqrt

/-- Application of forward transfer to a sequence of actual finite arrays.
The number of facet normals may vary with the approximation. The atom `signed`
represents the signed quadratic measure, `weight` the reference measure,
`denom` the positive comparison measure, and `mixed` the first variation. -/
theorem transferEnergyOfFacets {N : ℕ → ℕ}
    {weight denom signed mixed residual h p c : (j : ℕ) → Fin (N j) → ℝ}
    {ε t s cross againstR : ℕ → ℝ} {K L : ℝ}
    (he : ∀ j, 0 < ε j) (ht : ∀ j, 0 < t j) (hts : ∀ j, t j ≤ s j)
    (hscale : ∀ j, t j ^ 2 = ε j * s j) (hL : 0 ≤ L)
    (hw : ∀ j i, 0 ≤ weight j i)
    (hdom : ∀ j i, ε j * weight j i ≤ denom j i)
    (heuler : ∀ j i, mixed j i = t j * residual j i * weight j i)
    (hfaceAF : ∀ j i, 0 < denom j i → signed j i * denom j i ≤ mixed j i ^ 2)
    (hzero : ∀ j i, weight j i = 0 → signed j i ≤ 0)
    (hp : ∀ j i, 0 ≤ p j i) (hpc : ∀ j i, p j i ≤ c j i)
    (hpK : ∀ j i, p j i ≤ K * h j i) (hdK : ∀ j i, c j i - p j i ≤ K * h j i)
    (hcross : ∀ j, cross j ^ 2 ≤ L * |∑ i, c j i * signed j i|)
    (hAF : ∀ j, againstR j ^ 2 ≤ L * (cross j ^ 2 + |∑ i, p j i * signed j i|))
    (hold : Tendsto (fun j ↦ |∑ i, c j i * signed j i| / t j) atTop (𝓝 0))
    (hE : Tendsto (fun j ↦ ∑ i, residual j i ^ 2 * h j i * weight j i) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (againstR j ^ 2 + |∑ i, p j i * signed j i|) / s j) atTop (𝓝 0) := by
  apply transferEnergy (K := K) hL ht hts hcross hAF _ hold hE
  intro j
  have hs := (ht j).le.trans (hts j)
  apply oldEnergyBound hs (hw j) _ (hp j) (hpc j) (hpK j) (hdK j)
  intro i
  exact faceBound (he j) hs (hw j i) (hscale j) (hdom j i) (heuler j i)
    (hfaceAF j i) (hzero j i)

/-- Backward transfer for varying finite lists of normals. The only analytic
input beyond the two incoming limits is the scalar AF bound on the energy
of the absolute-value residual. -/
theorem transferRepresentationOfFacets {N : ℕ → ℕ}
    {f g r p u v : (j : ℕ) → Fin (N j) → ℝ} {q : ℕ → ℝ} {K L : ℝ}
    (hu₀ : ∀ j i, 0 ≤ u j i) (hp : ∀ j i, 0 ≤ p j i)
    (hu : ∀ j i, p j i ≤ u j i) (hv : ∀ j i, p j i ≤ L * v j i)
    (hAF : ∀ j, (∑ i, |f j i - r j i| * u j i) ^ 2 ≤
      K * ((∑ i, |f j i - r j i| * p j i) ^ 2 + |q j|))
    (hgap : Tendsto (fun j ↦ ∑ i, |f j i - g j i| * u j i) atTop (𝓝 0))
    (hprior : Tendsto (fun j ↦ ∑ i, |g j i - r j i| * v j i) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∑ i, |f j i - r j i| * u j i) atTop (𝓝 0) := by
  apply transferRepresentation (L := L) _ _ _ hAF hgap hprior hq
  · exact fun j ↦ Finset.sum_nonneg (fun i _ ↦ mul_nonneg (abs_nonneg _) (hu₀ j i))
  · exact fun j ↦ Finset.sum_nonneg (fun i _ ↦ mul_nonneg (abs_nonneg _) (hp j i))
  · exact fun j ↦ transferL1Bound (hp j) (hu j) (hv j)

/-- The finite descent/ascent in Proposition `prop:inductive-approximation`.
The test `Rep r` is stage-independent, so a single representative is retained
at every backward step. -/
theorem inductiveApproximation {F R : Type*} (energy : ℕ → F → Prop)
    (approximates : ℕ → F → R → Prop) (Rep : R → Prop)
    (base : ∀ f, energy 0 f → ∃ r, Rep r ∧ approximates 0 f r)
    (step : ∀ m f, energy (m + 1) f →
      ∃ g, energy m g ∧ ∀ r, Rep r → approximates m g r → approximates (m+1) f r)
    (k : ℕ) (f : F) (hf : energy k f) : ∃ r, Rep r ∧ approximates k f r := by
  induction k generalizing f with
  | zero => exact base f hf
  | succ k ih =>
    obtain ⟨g, hg, htransfer⟩ := step k f hf
    obtain ⟨r, hr, hgr⟩ := ih g hg
    exact ⟨r, hr, htransfer r hr hgr⟩


/-- A first-order Hausdorff perturbation is negligible at every stage exponent. -/
theorem firstOrderSmall {ε : ℕ → ℝ} (k : ℕ) (he : ∀ j, 0 < ε j)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j ↦ ε j / ε j ^ exponent k) atTop (𝓝 0) := by
  have ha := sub_pos.mpr (exponent_lt_one k)
  have hcont := Real.continuous_rpow_const ha.le
  have hpow := hcont.continuousAt.tendsto.comp hlim
  have heq : (fun j ↦ ε j / ε j ^ exponent k) = fun j ↦ ε j ^ (1 - exponent k) := by
    funext j
    rw [Real.rpow_sub (he j), Real.rpow_one]
  rw [heq]
  simpa [Real.zero_rpow ha.ne'] using hpow

/-- Applying the inductive approximation to the fixed original function.
The uniform first-order bound is furnished geometrically by multilinearity
and the Hausdorff approximation. -/
theorem approximateFixed {F R : Type*} {ε : ℕ → ℝ} (k : ℕ)
    (he : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0))
    (energy : ℕ → F → ℕ → ℝ) (nonneg : ∀ f j, 0 ≤ energy k f j)
    (approximates : ℕ → F → R → Prop) (Rep : R → Prop)
    (base : ∀ f, Tendsto (fun j ↦ energy 0 f j / ε j ^ exponent 0) atTop (𝓝 0) →
      ∃ r, Rep r ∧ approximates 0 f r)
    (step : ∀ m f, Tendsto (fun j ↦ energy (m+1) f j / ε j ^ exponent (m+1)) atTop (𝓝 0) →
      ∃ g, Tendsto (fun j ↦ energy m g j / ε j ^ exponent m) atTop (𝓝 0) ∧
        ∀ r, Rep r → approximates m g r → approximates (m+1) f r)
    (f : F) (K : ℝ) (hperturb : ∀ j, energy k f j ≤ K * ε j) :
    ∃ r, Rep r ∧ approximates k f r := by
  apply inductiveApproximation (fun m g ↦
    Tendsto (fun j ↦ energy m g j / ε j ^ exponent m) atTop (𝓝 0))
    approximates Rep base step k f
  apply squeeze_zero (fun j ↦ div_nonneg (nonneg f j) (Real.rpow_nonneg (he j).le _))
    (g := fun j ↦ K * (ε j / ε j ^ exponent k))
  · intro j
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hperturb j) (Real.rpow_nonneg (he j).le _)
  · simpa using (firstOrderSmall k he hlim).const_mul K

end AFPart2.Transfer

