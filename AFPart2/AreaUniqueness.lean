import AFPart2.FacetInterpolation
import AFPart2.VirtualLattice
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
/-! The test-body definition singles out at most one Borel measure on the
sphere. The density argument applies also to lower-dimensional test bodies. -/
noncomputable section
open MeasureTheory Set
namespace AFPart2.Geometry

def continuousVirtual {n : ℕ} (v : Virtual n) : C(Dir n,ℝ) := ⟨eval v,continuous_eval v⟩

theorem virtual_dense (n : ℕ) : DenseRange (@continuousVirtual n) := by
  classical
  let A := range (@continuousVirtual n)
  have hs : A.SeparatesPointsStrongly := by
    intro values x y
    obtain ⟨f,_,hf⟩ := finiteFacetInterpolation (E := ⊤) {x,y}
      (fun _ _ => Submodule.mem_top) values
    exact ⟨continuousVirtual f,⟨f,rfl⟩,hf x (by simp),hf y (by simp)⟩
  have hin : ∀ f ∈ A, ∀ g ∈ A, f ⊓ g ∈ A := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    obtain ⟨p,_,hp,_⟩ := virtual_parts (v-w)
    refine ⟨v-p, ContinuousMap.ext fun u => ?_⟩
    change eval (v-p) u = min (eval v u) (eval w u)
    simp only [map_sub, Pi.sub_apply, hp]
    rcases le_total (eval v u) (eval w u) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]
  have hsup : ∀ f ∈ A, ∀ g ∈ A, f ⊔ g ∈ A := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    obtain ⟨p,_,hp,_⟩ := virtual_parts (v-w)
    refine ⟨w+p, ContinuousMap.ext fun u => ?_⟩
    change eval (w+p) u = max (eval v u) (eval w u)
    simp only [map_add,Pi.add_apply,hp,map_sub,Pi.sub_apply]
    rcases le_total (eval v u) (eval w u) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right h,add_zero]
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h,add_sub_cancel]
  have hh := ContinuousMap.sublattice_closure_eq_top A ⟨_,0,rfl⟩ hin hsup hs
  exact dense_iff_closure_eq.mpr hh

private def integrateSphere {n : ℕ} (μ : Area n) : C(Dir n,ℝ) →L[ℝ] ℝ := by
  let ρ := (μ : Measure (Dir n))
  have hint (f : C(Dir n,ℝ)) : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(Dir n,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂ρ
    map_add' := fun f g => integral_add (hint f) (hint g)
    map_smul' := fun t g => integral_const_mul t _ }
  exact L.mkContinuous (ρ.real univ) (fun f => (norm_integral_le_of_norm_le_const
    (μ := ρ) (Filter.Eventually.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm _ _))

/-- Equality on support-function integrals determines a finite sphere measure. -/
theorem eq_of_supportFn_integrals {n : ℕ} {μ ν : Area n}
    (hK : ∀ K : Body n, (∫ u, supportFn K u ∂(μ : Measure (Dir n))) =
      ∫ u, supportFn K u ∂(ν : Measure (Dir n))) : μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  have h (f : C(Dir n, ℝ)) : integrateSphere μ f = integrateSphere ν f := by
    refine (virtual_dense n).induction_on
      (p := fun t => integrateSphere μ t = integrateSphere ν t) f
      (isClosed_eq (integrateSphere μ).continuous (integrateSphere ν).continuous) ?_
    intro v
    obtain ⟨K,L,he⟩ := eval_is_difference v
    have hint (ρ : Area n) (A : Body n) : Integrable (supportFn A) (ρ : Measure (Dir n)) := by
      simpa using integrable_eval (atom A) ρ
    change (∫ u, eval v u ∂(μ : Measure (Dir n))) = ∫ u, eval v u ∂(ν : Measure (Dir n))
    simp only [he,Pi.sub_apply,integral_sub (hint μ K) (hint μ L),
      integral_sub (hint ν K) (hint ν L),hK]
  exact h g.toContinuousMap

theorem isArea_unique {k : ℕ} {C : Refs k} {X : Body (k+2)} {μ ν : Area (k+2)}
    (hm : IsArea C X μ) (hn : IsArea C X ν) : μ = ν :=
  eq_of_supportFn_integrals (fun K => (hm K).trans (hn K).symm)
end AFPart2.Geometry
