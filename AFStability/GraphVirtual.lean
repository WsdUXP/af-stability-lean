import AFStability.GraphChart
import AFStability.GraphPaths
import AFPart2.FacetInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The homogeneous chart profile of a virtual convex body

The homogeneous extension is constructed from the same support functions and
free linear combination used in `AFPart2.Geometry`. Its restriction to every
affine edge is Lipschitz, including when a defining body is a singleton. -/
noncomputable section
open AFPart2.Geometry Set
namespace AFStability.Graph
variable {n : ℕ}

def homogeneousSupport (K : Body n) (ξ : Space n) : ℝ :=
  sSup ((fun x => inner ℝ x ξ) '' K.carrier)

private theorem max_support (K : Body n) (ξ : Space n) :
    ∃ x ∈ K.carrier, inner ℝ x ξ = homogeneousSupport K ξ := by
  have cont : Continuous (fun x : Space n => inner ℝ x ξ) := continuous_id.inner continuous_const
  obtain ⟨x,hx,hmax⟩ := K.isCompact'.exists_isMaxOn K.nonempty' cont.continuousOn
  refine ⟨x,hx,?_⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,hx,rfl⟩,fun _ ⟨y,hy,e⟩ => e ▸ hmax hy⟩

private theorem le_support (K : Body n) (ξ : Space n) {x : Space n} (hx : x ∈ K.carrier) :
    inner ℝ x ξ ≤ homogeneousSupport K ξ := by
  have cont : Continuous (fun x : Space n => inner ℝ x ξ) := continuous_id.inner continuous_const
  exact le_csSup (K.isCompact'.bddAbove_image cont.continuousOn) ⟨x,hx,rfl⟩

theorem homogeneousSupport_lipschitz (K : Body n) : ∃ L, LipschitzWith L (homogeneousSupport K) := by
  obtain ⟨x,_,hb⟩ := K.isCompact'.exists_isMaxOn K.nonempty' continuous_norm.continuousOn
  have diff (u v : Space n) : homogeneousSupport K u - homogeneousSupport K v ≤ ‖x‖ * ‖u-v‖ := by
    obtain ⟨y,hy,hu⟩ := max_support K u
    calc
      _ ≤ inner ℝ y u - inner ℝ y v := sub_le_sub (le_of_eq hu.symm) (le_support K v hy)
      _ = inner ℝ y (u-v) := (inner_sub_right _ _ _).symm
      _ ≤ ‖y‖ * ‖u-v‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb hy) (norm_nonneg _)
  refine ⟨‖x‖₊,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [Real.dist_eq,dist_eq_norm]
  apply abs_le.mpr ⟨?_,diff u v⟩
  have h := diff v u
  rw [norm_sub_rev] at h
  simpa only [coe_nnnorm] using (neg_le_neg h).trans_eq (neg_sub _ _)

theorem homogeneousSupport_smul (K : Body n) (t : ℝ) (ht : 0 ≤ t) (u : Space n) :
    homogeneousSupport K (t • u) = t * homogeneousSupport K u := by
  obtain ⟨x,hx,he⟩ := max_support K (t • u)
  obtain ⟨y,hy,hyu⟩ := max_support K u
  refine le_antisymm ?_ ?_
  · rw [← he,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (le_support K u hx) ht
  · rw [← hyu,← real_inner_smul_right]
    exact le_support K (t • u) hy

/-- The extension to the ambient space of a virtual body's spherical evaluation. -/
def homogeneousEval : Virtual n →ₗ[ℝ] (Space n → ℝ) :=
  Finsupp.linearCombination ℝ homogeneousSupport

theorem homogeneousEval_dir (f : Virtual n) (u : Dir n) : homogeneousEval f u.val = eval f u := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single X c => simp [homogeneousEval,eval,Finsupp.linearCombination_single,supportFn,homogeneousSupport]

theorem homogeneousEval_smul (f : Virtual n) (t : ℝ) (ht : 0 ≤ t) (u : Space n) :
    homogeneousEval f (t • u) = t * homogeneousEval f u := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg,mul_add]
  | single X c => simp [homogeneousEval,Finsupp.linearCombination_single,homogeneousSupport_smul X t ht,mul_left_comm]

theorem homogeneousEval_lipschitz (f : Virtual n) : ∃ L, LipschitzWith L (homogeneousEval f) := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add f g hf hg =>
    obtain ⟨K,hK⟩ := hf
    obtain ⟨L,hL⟩ := hg
    exact ⟨K+L, by simpa only [map_add] using hK.add hL⟩
  | single X c =>
    obtain ⟨K,hK⟩ := homogeneousSupport_lipschitz X
    refine ⟨‖c‖₊*K,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    simp only [homogeneousEval,Finsupp.linearCombination_single,Pi.smul_apply,smul_eq_mul,Real.dist_eq,
      ← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.dist_le_mul u v) (abs_nonneg c)

theorem affine_line_lipschitz (b a : Space n) : LipschitzWith ‖a‖₊ (fun t : ℝ => b+t • a) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.dist_eq,Real.norm_eq_abs,coe_nnnorm,mul_comm]

theorem virtual_line_lipschitz (f : Virtual n) (b a : Space n) :
    ∃ L, LipschitzWith L (fun t : ℝ => homogeneousEval f (b+t • a)) := by
  obtain ⟨L,hL⟩ := homogeneousEval_lipschitz f
  exact ⟨_,hL.comp (affine_line_lipschitz b a)⟩

/-- The actual virtual-body trace gives an absolutely continuous `EdgeTrace`
whose energy integrates its squared derivative. -/
def virtualEdge (f : Virtual n) (b a : Space n) (l : ℝ) (h : 0 ≤ l) :
    EdgeTrace (homogeneousEval f (b+(0:ℝ) • a)) (homogeneousEval f (b+l • a)) :=
  EdgeTrace.ofLipschitz (fun t : ℝ => homogeneousEval f (b+t • a)) l h (virtual_line_lipschitz f b a).choose_spec

/-- Boundedness on every ray whose direction has zero spherical trace. -/
theorem virtual_ray_bound (f : Virtual n) (a : Dir n) (zero : eval f a = 0) :
    ∃ L : NNReal, ∀ b : Space n, ∀ t : ℝ, 0 ≤ t → |homogeneousEval f (b+t • a.val)| ≤ L*‖b‖ := by
  obtain ⟨L,hL⟩ := homogeneousEval_lipschitz f
  refine ⟨L,fun b t ht => bounded_on_ray hL a.val b ((homogeneousEval_dir f a).trans zero)
    (fun s hs => homogeneousEval_smul f s hs _) t ht⟩

/-- The angular and affine virtual-body profiles in the chart energy identity coincide. -/
theorem virtual_chart_eq (f : Virtual n) {c : ℝ} (hc : 0 < c) (b a : Space n) (t : ℝ) :
    chart c (fun s => homogeneousEval f (circle (c⁻¹ • b) a s)) t = homogeneousEval f (b+t • a) :=
  chart_circle_eq hc (homogeneousEval f) (homogeneousEval_smul f) b a t

/-- The angular restriction is Lipschitz for every virtual body. -/
theorem virtual_circle_lipschitz (f : Virtual n) (b a : Space n) :
    ∃ L, LipschitzWith L (fun s : ℝ => homogeneousEval f (circle b a s)) := by
  obtain ⟨L,hL⟩ := homogeneousEval_lipschitz f
  have hcos : LipschitzWith ‖b‖₊ (fun t => Real.cos t • b) := by
    simpa [Function.comp_def] using (affine_line_lipschitz 0 b).comp Real.lipschitzWith_cos
  have hsin : LipschitzWith ‖a‖₊ (fun t => Real.sin t • a) := by
    simpa [Function.comp_def] using (affine_line_lipschitz 0 a).comp Real.lipschitzWith_sin
  exact ⟨_,hL.comp (hcos.add hsin)⟩

/-- The unit-speed chord displacement, with the harmless zero-velocity
convention for a constant chord. -/
def chordDirection (x y : Space n) : Space n := ‖y-x‖⁻¹ • (y-x)

theorem chord_endpoint (x y : Space n) : ‖y-x‖ • chordDirection x y = y-x := by
  by_cases h : y-x=0
  · simp [chordDirection,h]
  · simp [chordDirection,smul_smul,norm_ne_zero_iff.mpr h]

def chordProfile (f : Virtual n) (v x y : Space n) (t : ℝ) : ℝ :=
  homogeneousEval f (v+x+t • chordDirection x y)

/-- The actual arclength-parametrized chord between two chart points. -/
def chordEdge (f : Virtual n) (v x y : Space n) :
    EdgeTrace (homogeneousEval f (v+x)) (homogeneousEval f (v+y)) where
  length := ‖y-x‖
  nonneg := norm_nonneg _
  fn := chordProfile f v x y
  initial := by simp [chordProfile]
  final := by rw [chordProfile,chord_endpoint,add_assoc,add_sub_cancel]
  ac := (virtual_line_lipschitz f (v+x) (chordDirection x y)).choose_spec.lipschitzOnWith.absolutelyContinuousOnInterval
  finiteEnergy := (virtualEdge f (v+x) (chordDirection x y) _ (norm_nonneg (y-x))).finiteEnergy

/-- Apply the graph estimate to a genuine virtual body. The energy hypotheses
refer to the integrals of the actual profile, including just the portion of a
ray or finite edge between its first endpoint and the target. -/
theorem virtual_chart_poincare {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (f : Virtual n) (v : Space n) (pt : V → Space n) (base last : V) (x : Space n)
    {R m q : ℝ} (hR : 0 ≤ R) (hm : 0 < m) (vertices : ∀ i, ‖pt i‖ ≤ R)
    (edgeEnergy : ∀ {i j}, G.Adj i j → m*(chordEdge f v (pt i) (pt j)).energy ≤ q)
    (lastEnergy : m*(chordEdge f v (pt last) x).energy ≤ q) :
    |homogeneousEval f (v+x)-homogeneousEval f (v+pt base)| ≤
      (Fintype.card V+1 : ℝ)*Real.sqrt (2*R+1)*Real.sqrt (1+‖x‖)*Real.sqrt (q/m) := by
  apply affine_chart_oscillation hG (fun i => homogeneousEval f (v+pt i)) base last hm hR (norm_nonneg x) _
    (chordEdge f v (pt last) x) _ lastEnergy
  · intro i j hij
    refine ⟨chordEdge f v (pt i) (pt j),?_,edgeEnergy hij⟩
    exact (norm_sub_le _ _).trans (by linarith [vertices i,vertices j])
  · exact (norm_sub_le _ _).trans (by linarith [vertices last])

/-- Bodies in `E` have support constant on affine translates by `Eᗮ`. -/
theorem homogeneousSupport_add_orthogonal {E : Submodule ℝ (Space n)} {K : Body n}
    (hK : K.carrier ⊆ E) (v x : Space n) (hx : x ∈ Eᗮ) :
    homogeneousSupport K (v+x) = homogeneousSupport K v := by
  have h (y : Space n) (hy : y ∈ K.carrier) : inner ℝ y (v+x) = inner ℝ y v := by
    rw [inner_add_right, (Submodule.mem_orthogonal E x).mp hx y (hK hy),add_zero]
  unfold homogeneousSupport
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(h y hy).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,h y hy⟩

theorem homogeneousEval_add_orthogonal {E : Submodule ℝ (Space n)} {χ : Virtual n}
    (hχ : ∀ K ∈ χ.support, K.carrier ⊆ E) (v x : Space n) (hx : x ∈ Eᗮ) :
    homogeneousEval χ (v+x) = homogeneousEval χ v := by
  classical
  have calcVal u : homogeneousEval χ u = ∑ K ∈ χ.support, χ K*homogeneousSupport K u := by
    simp [homogeneousEval,Finsupp.linearCombination_apply,Finsupp.sum]
  rw [calcVal,calcVal]
  exact Finset.sum_congr rfl fun K hK => by rw [homogeneousSupport_add_orthogonal (hχ K hK) v x hx]

/-- One actual virtual polytope realizes the simultaneous choice of anchor
values on finitely many intrinsic directions. It is constant along each entire
affine chart and vanishes on the equator. -/
theorem intrinsic_chart_interpolation (E : Submodule ℝ (Space n)) (p : Finset (Dir n))
    (hin : ∀ u ∈ p, (u : Space n) ∈ E) (anchor : Dir n → ℝ) :
    ∃ χ : Virtual n, (∀ K ∈ χ.support, isPoly K ∧ K.carrier ⊆ E) ∧
      (∀ u ∈ p, ∀ x ∈ Eᗮ, homogeneousEval χ ((u : Space n)+x) = anchor u) ∧
      (∀ x ∈ Eᗮ, homogeneousEval χ x = 0) := by
  obtain ⟨χ,hχ,hp⟩ := finiteFacetInterpolation p hin anchor
  have trans := homogeneousEval_add_orthogonal (fun K hK => (hχ K hK).2)
  refine ⟨χ,hχ,fun u hu x hx => (trans _ _ hx).trans ((homogeneousEval_dir χ u).trans (hp u hu)),?_⟩
  intro x hx
  have hzero : homogeneousEval χ 0 = 0 := by
    simpa using homogeneousEval_smul χ 0 le_rfl (0 : Space n)
  simpa [hzero] using trans 0 x hx

end AFStability.Graph
