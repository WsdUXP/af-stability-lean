import AFStability.GraphPolyhedralMeasure
import AFPart2.AreaUniqueness
import AFPart2.InnerPolytope

/-! Polygonal-test arclength density of the mixed area measure with a ball
slot. The last theorem extends equality on every polytope to equality of
finite measures by approximating the support function of each convex body. -/
noncomputable section
open Filter MeasureTheory AFPart2.Geometry Set
open scoped Topology
namespace AFStability.Graph
variable {k n : ℕ} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

namespace SphericalFan
variable {C : Refs k} {X : Body (k+2)} (G : SphericalFan C X V E)

omit [Fintype V] in
theorem arc_norm (e : E) (s : ℝ) : ‖G.arc e s‖ = 1 := by
  let u := G.normal (G.src e)
  let a := G.tangent (G.src e) (.inl e)
  have orth := (Submodule.mem_orthogonal (ℝ ∙ u.val) a.val.val).mp a.val.property u.val (Submodule.mem_span_singleton_self _)
  exact circle_norm u.val a.val.val (by simp) (by change ‖a.val‖ = 1; simp) orth s

def arcDir (e : E) (s : ℝ) : Dir (k+2) := ⟨G.arc e s,by simpa using G.arc_norm e s⟩

omit [Fintype V] in
theorem continuous_arcDir (e : E) : Continuous (G.arcDir e) := by
  apply Continuous.subtype_mk
  unfold arc circle
  fun_prop

/-- The factor 1/(n−1) is the Euclidean mixed-area normalization; the
one-dimensional density is the exposed mixed face volume. -/
def arclengthMeasure : Measure (Dir (k+2)) :=
  ∑ e, ENNReal.ofReal (G.weight e / (k+1 : ℝ)) •
    Measure.map (G.arcDir e) (volume.restrict (Ioc 0 (G.length e)))

omit [Fintype V] in
private theorem ballPair (e : E) : G.pairOnArc (atom (ball _)) e =
    ∫ s in (0:ℝ)..G.length e, supportFn X (G.arcDir e s) := by
  have hz : (fun s => homogeneousEval (atom (ball _)) (G.arc e s)) = fun _ => (1:ℝ) := by
    funext s
    exact (homogeneousEval_dir _ (G.arcDir e s)).trans (by simp)
  unfold pairOnArc
  simp only [hz,deriv_const,zero_mul,sub_zero]
  apply intervalIntegral.integral_congr
  intro x _
  change homogeneousEval (atom (ball _)) (G.arc e x) * homogeneousSupport X _ = _
  rw [show homogeneousEval (atom (ball _)) (G.arc e x) = 1 from congrFun hz x,one_mul]
  rfl

/-- The actual mixed-area measure with a ball slot agrees on the given
polytopal test with the weighted great-circle arclength measure. -/
theorem polytopeTest_arclength (hX : isPoly X) (μ ν : Area (k+2))
    (area : IsArea C X μ) (areaB : IsArea C (ball _) ν) (atoms : PolytopeAtomFormula C X μ)
    (covered : supp μ ⊆ Set.range G.normal) :
    (∫ u, supportFn X u ∂(ν : Measure (Dir (k+2)))) = ∫ u, supportFn X u ∂G.arclengthMeasure := by
  have hp := G.mixedVolume_pairing hX μ area atoms covered (atom (ball _))
  simp only [form_atom,G.ballPair] at hp
  rw [mv_symm C (ball _) X] at hp
  have hm := areaB X
  push_cast at hm
  rw [hm,arclengthMeasure,integral_finset_sum_measure]
  · simp only [integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg (G.nonneg _) (by positivity : 0 ≤ (k+1:ℝ))),smul_eq_mul]
    have he (e : E) :
        (∫ u, supportFn X u ∂Measure.map (G.arcDir e) (volume.restrict (Ioc 0 (G.length e)))) =
        ∫ s in (0:ℝ)..G.length e, supportFn X (G.arcDir e s) := by
      rw [integral_map (G.continuous_arcDir e).aemeasurable (continuous_supportFn X).aestronglyMeasurable,
        intervalIntegral.integral_of_le (G.posLength e).le]
    simp_rw [he]
    apply (mul_left_cancel₀ (by positivity : (k+1:ℝ) ≠ 0))
    rw [hp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  · intro e _
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply ((integrable_map_measure (continuous_supportFn X).aestronglyMeasurable (G.continuous_arcDir e).aemeasurable)).mpr
    exact (((continuous_supportFn X).comp (G.continuous_arcDir e)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

end SphericalFan

/-- Every convex body's support function is uniformly approximated on the
sphere by support functions of inscribed polytopes. -/
theorem inscribed_support_approximation (K : Body n) (ε : ℝ) (he : 0 < ε) :
    ∃ P : Body n, isPoly P ∧ P.carrier ⊆ K.carrier ∧ ∀ u, |supportFn P u - supportFn K u| ≤ ε := by
  classical
  have cover : K.carrier ⊆ ⋃ x ∈ K.carrier, Metric.ball x ε :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self he⟩
  obtain ⟨N,hNK,hfin,hs⟩ := K.isCompact'.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x := x) (ε := ε)) cover
  have hN : hfin.toFinset.Nonempty := by
    obtain ⟨p,hp⟩ := K.nonempty
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hs hp)
    exact ⟨y,hfin.mem_toFinset.mpr hy⟩
  let P := hullBody hfin.toFinset hN
  have hPK : P.carrier ⊆ K.carrier := convexHull_min (by simpa using hNK) K.convex
  refine ⟨P,⟨_,rfl⟩,hPK,?_⟩
  intro u
  obtain ⟨q,hq,hqmax⟩ := exists_supportPoint P u
  have hle : supportFn P u ≤ supportFn K u := hqmax ▸ inner_le_supportFn K u (hPK hq)
  obtain ⟨p,hp,hmax⟩ := exists_supportPoint K u
  obtain ⟨y,hy,hpy⟩ := mem_iUnion₂.mp (hs hp)
  have hyP : y ∈ P.carrier := subset_convexHull _ _ (hfin.mem_toFinset.mpr hy)
  have hI := inner_le_supportFn P u hyP
  have hd : ‖p-y‖ < ε := by simpa [Metric.mem_ball,dist_eq_norm] using hpy
  have hi := real_inner_le_norm (p-y) u.val
  rw [inner_sub_left,hmax] at hi
  have hu : ‖u.val‖ = 1 := by simp
  rw [hu,mul_one] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- It suffices to obtain the arclength formula for polytopal tests. -/
theorem eq_of_polytope_support_integrals {μ ν : Area n}
    (h : ∀ X : Body n, isPoly X → ∫ x, supportFn X x ∂(μ : Measure (Dir n)) =
      ∫ x, supportFn X x ∂(ν : Measure (Dir n))) : μ = ν := by
  apply eq_of_supportFn_integrals
  intro X
  let i (ρ : Area n) (Y : Body n) := ∫ x, supportFn Y x ∂(ρ : Measure (Dir n))
  let M := (μ : Measure (Dir n)).real univ + (ν : Measure (Dir n)).real univ
  have hn : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  have small (δ : ℝ) (hd : 0 < δ) : |i μ X - i ν X| ≤ δ*M := by
    obtain ⟨P,hP,_,hPX⟩ := inscribed_support_approximation X δ hd
    have bound (ρ : Area n) : |i ρ P - i ρ X| ≤ δ*(ρ : Measure (Dir n)).real univ := by
      have hint (Y : Body n) := integrable_eval (atom Y) ρ
      simp only [eval_atom] at hint
      dsimp [i]
      rw [← integral_sub (hint P) (hint X),← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hPX x)
    have same : i μ P = i ν P := h P hP
    calc
      _ = |(i μ X-i μ P) + (i ν P-i ν X)| := by rw [← same]; congr 1; ring
      _ ≤ |i μ X-i μ P| + |i ν P-i ν X| := abs_add_le _ _
      _ ≤ δ*M := by rw [abs_sub_comm (i μ X)]; exact (add_le_add (bound μ) (bound ν)).trans_eq (mul_add _ _ _).symm
  have hzero : |i μ X-i ν X| = 0 := by
    by_contra hnz
    have hp : 0 < |i μ X-i ν X| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hnz)
    have hden : 0 < M+1 := by linarith
    have hs := small (|i μ X-i ν X|/(M+1)) (div_pos hp hden)
    rw [div_mul_eq_mul_div,le_div_iff₀ hden] at hs
    nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Identification of the actual ball mixed-area measure from consistently
weighted fan refinements of arbitrary polytopal tests. The refinement
hypothesis compares two explicit arclength measures and contains no mixed
volume or Dirichlet pairing. -/
theorem ball_area_eq_arclength_of_refinements {C : Refs k} {μ ν : Area (k+2)}
    (hμ : IsArea C (ball _) μ)
    (refined : ∀ X : Body (k+2), isPoly X → ∃ (m l : ℕ) (G : SphericalFan C X (Fin m) (Fin l))
      (ξ : Area (k+2)), IsArea C X ξ ∧ PolytopeAtomFormula C X ξ ∧ supp ξ ⊆ Set.range G.normal ∧
        G.arclengthMeasure = (ν : Measure (Dir (k+2)))) : μ = ν := by
  apply eq_of_polytope_support_integrals
  intro X hX
  obtain ⟨_,_,G,ξ,hξ,ha,hs,eq⟩ := refined X hX
  rw [← eq]
  exact G.polytopeTest_arclength hX ξ μ hξ hμ ha hs

end AFStability.Graph
