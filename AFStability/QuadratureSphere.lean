import AFStability.QuadratureFinite
import AFPart2.MeasureApproximation

/-! Sphere-valued first and second moments for intrinsic area measures. -/

noncomputable section
open MeasureTheory Set Topology
open AFPart2.Geometry
namespace AFStability.Quadrature
variable {d : ℕ}

abbrev SphereMoments (d : ℕ) := Space d × (Space d →L[ℝ] Space d)

/-- The first coordinate is u; the second is the rank-one operator u ⊗ u. -/
def sphereMoments (d : ℕ) : C(Dir d,SphereMoments d) where
  toFun u := (u.val, ((innerSL ℝ) u.val).smulRight u.val)
  continuous_toFun := by
    refine continuous_subtype_val.prodMk ?_
    change Continuous (fun u : Dir d => ContinuousLinearMap.smulRightL ℝ (Space d) (Space d)
      (innerSL ℝ u.val) u.val)
    fun_prop

theorem firstMoment_eq_of_sphereMoments_eq (μ ν : Area d)
    (h : ∫ u, sphereMoments d u ∂(μ : Measure _) = ∫ u, sphereMoments d u ∂(ν : Measure _)) :
    ∫ u : Dir d, u.val ∂(μ : Measure _) = ∫ u : Dir d, u.val ∂(ν : Measure _) := by
  let L := ContinuousLinearMap.fst ℝ (Space d) (Space d →L[ℝ] Space d)
  have project (m : Area d) : (∫ u : Dir d, u.val ∂(m : Measure _)) =
      L (∫ u, sphereMoments d u ∂(m : Measure _)) :=
    L.integral_comp_comm ((sphereMoments d).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [project μ,project ν,h]

/-- Every directional second moment is obtained by testing the second
coordinate of the vector-valued moment. -/
theorem squareMoment_eq_of_sphereMoments_eq (μ ν : Area d) (a : Space d)
    (h : ∫ u, sphereMoments d u ∂(μ : Measure _) = ∫ u, sphereMoments d u ∂(ν : Measure _)) :
    (∫ u : Dir d, (inner ℝ a u.val)^2 ∂(μ : Measure _)) =
      ∫ u : Dir d, (inner ℝ a u.val)^2 ∂(ν : Measure _) := by
  let L := ((innerSL ℝ) a).comp (((ContinuousLinearMap.apply ℝ (Space d)) a).comp
    (ContinuousLinearMap.snd ℝ (Space d) (Space d →L[ℝ] Space d)))
  have val (u : Dir d) : L (sphereMoments d u) = (inner ℝ a u.val)^2 := by
    change inner ℝ a (inner ℝ u.val a • u.val) = _
    rw [real_inner_smul_right,real_inner_comm u.val a,pow_two]
  have project (m : Area d) : (∫ u : Dir d, (inner ℝ a u.val)^2 ∂(m : Measure _)) =
      L (∫ u, sphereMoments d u ∂(m : Measure _)) := by
    simp_rw [← val]
    exact L.integral_comp_comm ((sphereMoments d).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [project μ,project ν,h]

theorem squareMoment_zero_iff (μ : Area d) (a : Space d) :
    (∫ u : Dir d, (inner ℝ a u.val)^2 ∂(μ : Measure _)) = 0 ↔
      supportSpan μ ≤ ((innerSL ℝ) a).ker := by
  let ψ : C(Dir d,ℝ) := ⟨fun u => (inner ℝ a u.val)^2,
    (continuous_const.inner continuous_subtype_val).pow 2⟩
  have hI := ψ.continuous.integrable_of_hasCompactSupport (μ := (μ : Measure _))
    (HasCompactSupport.of_compactSpace _)
  constructor
  · intro h
    have hz := (integral_eq_zero_iff_of_nonneg (f := ψ) (fun u => sq_nonneg _) hI).mp h
    let T := {u : Dir d | inner ℝ a u.val = 0}
    have hT : IsClosed T := isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const
    have hae : T ∈ ae (μ : Measure _) := hz.mono (fun u hu => by
      change (inner ℝ a u.val)^2 = 0 at hu
      exact sq_eq_zero_iff.mp hu)
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact Measure.support_subset_of_isClosed hT hae hu
  · intro h
    apply integral_eq_zero_of_ae
    filter_upwards [(μ : Measure (Dir d)).support_mem_ae] with u hu
    have hz : inner ℝ a u.val = 0 := h (Submodule.subset_span ⟨u,hu,rfl⟩)
    simp [hz]

/-- Fixed covariance transfers the spanning property. -/
theorem spanning_of_sphereMoments_eq (μ ν : Area d) (hμ : supportSpan μ = ⊤)
    (h : ∫ u, sphereMoments d u ∂(μ : Measure _) = ∫ u, sphereMoments d u ∂(ν : Measure _)) :
    supportSpan ν = ⊤ := by
  by_contra hn
  have hn' : (supportSpan ν)ᗮ ≠ ⊥ := fun he => hn (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨a,ha,ha0⟩ := (Submodule.ne_bot_iff _).mp hn'
  have hv : supportSpan ν ≤ ((innerSL ℝ) a).ker := fun x hx =>
    (Submodule.mem_orthogonal' _ _).mp ha x hx
  have hμ' := (squareMoment_zero_iff μ a).mp ((squareMoment_eq_of_sphereMoments_eq μ ν a h).trans
    ((squareMoment_zero_iff ν a).mpr hv))
  rw [hμ] at hμ'
  exact ha0 ((inner_self_eq_zero (𝕜 := ℝ)).mp (hμ' (Submodule.mem_top : a ∈ ⊤)))

/-- Intrinsic area version. Every realized sample has the original total
mass, centered first moment, and spanning finite support. Its law represents
the original area measure simultaneously against every continuous test. -/
theorem sphereBarycentricQuadrature [Nonempty (Dir d)] (μ : Area d)
    (center : (∫ u : Dir d, u.val ∂(μ : Measure _)) = 0) (span : supportSpan μ = ⊤) :
    let b := ∫ u, sphereMoments d u ∂(μ.normalize : Measure (Dir d))
    ∃ P : ProbabilityMeasure (MomentRule (sphereMoments d) b),
      (∀ r : MomentRule (sphereMoments d) b, let ν := ruleMeasure μ.mass r.val
        (ν : Measure (Dir d)) univ = μ.mass ∧ (ν : Measure (Dir d)).support.Finite ∧
        (∫ u : Dir d, u.val ∂(ν : Measure _)) = 0 ∧ supportSpan ν = ⊤ ∧
        (∫ u, sphereMoments d u ∂(ν : Measure _)) = ∫ u, sphereMoments d u ∂(μ : Measure _)) ∧
      ∀ f : C(Dir d,ℝ), (∫ r : MomentRule (sphereMoments d) b, ∫ u, f u
        ∂(ruleMeasure μ.mass r.val : Measure (Dir d)) ∂(P : Measure _)) = ∫ u, f u ∂(μ : Measure _) := by
  obtain ⟨P,_,hη,hP⟩ := finiteBarycentricQuadrature μ (sphereMoments d)
  refine ⟨P,fun r => ?_,hP⟩
  let ν := ruleMeasure μ.mass r.val
  have he : (∫ u, sphereMoments d u ∂(ν : Measure _)) = ∫ u, sphereMoments d u ∂(μ : Measure _) := hη r
  exact ⟨mass_ruleMeasure _ _, (finite_range r.val.2.2).subset (support_ruleMeasure _ _),
    (firstMoment_eq_of_sphereMoments_eq ν μ he).trans center,spanning_of_sphereMoments_eq μ ν span he.symm,he⟩

end AFStability.Quadrature
