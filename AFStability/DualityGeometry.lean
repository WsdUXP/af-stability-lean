import AFStability.DualityAnalysis
import AFStability.NormalizationAlgebra
import AFPart2.AtomicReplacement

noncomputable section
open Set MeasureTheory
namespace AFStability
open AFPart2.Geometry
variable {n d : ℕ}

def innerTests (d : ℕ) : Space d →ₗ[ℝ] C(Dir d,ℝ) where
  toFun s := ⟨linearFn s, continuous_const.inner continuous_subtype_val⟩
  map_add' x y := by
    ext u
    change inner ℝ (x+y) (u : Space d) = inner ℝ x (u : Space d) + inner ℝ y (u : Space d)
    exact inner_add_left _ _ _
  map_smul' t x := by
    ext u
    change inner ℝ (t • x) (u : Space d) = t * inner ℝ x (u : Space d)
    exact real_inner_smul_left _ _ _

def normalMean (μ : Area d) : Space d := ∫ u : Dir d, (u : Space d) ∂(μ : Measure (Dir d))

theorem moment_inner (μ : Area d) (s : Space d) :
    moment μ (innerTests d s) = inner ℝ s (normalMean μ) := by
  let f : C(Dir d,Space d) := ⟨Subtype.val,continuous_subtype_val⟩
  have hi := f.continuous.integrable_of_hasCompactSupport (μ := (μ : Measure (Dir d)))
    (HasCompactSupport.of_compactSpace _)
  exact ((innerSL ℝ) s).integral_comp_comm hi

theorem normalMean_zero_of_tests (μ : Area d) (h : ∀ s, moment μ (innerTests d s) = 0) :
    normalMean μ = 0 :=
  (inner_self_eq_zero (𝕜 := ℝ)).mp ((moment_inner μ (normalMean μ)).symm.trans (h _))

def embeddedDirection {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) : C(Dir d,Dir n) where
  toFun u := ⟨(e (u : Space d) : Space n), by
    have hu := Metric.mem_sphere.mp u.property
    simpa only [Metric.mem_sphere, dist_zero_right, ←Submodule.coe_norm, e.norm_map] using
      (show ‖(u : Space d)‖ = 1 by simpa using hu)⟩
  continuous_toFun := by fun_prop

/-- Place an intrinsic body into its ambient block by the chosen isometry. -/
def embeddedBody {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) (A : Body d) : Body n where
  carrier := (fun x : Space d => (e x : Space n)) '' A.carrier
  nonempty' := A.nonempty.image _
  convex' := A.convex.linear_image (E.subtype.comp e.toLinearEquiv.toLinearMap)
  isCompact' := A.isCompact.image (continuous_subtype_val.comp e.continuous)

/-- A replacement by a single body in all positions of the chosen block. -/
def intrinsicReplacement {k : ℕ} (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (A : Body d) : Refs k :=
  fun i => if i ∈ a.val then embeddedBody e A else C i

def restrictedTrace {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E)
    (z : Virtual n) : C(Dir d,ℝ) := (virtualTrace n z).comp (embeddedDirection e)

theorem local_abs_virtual (E : Submodule ℝ (Space n)) (z : Virtual n) (hz : z ∈ blockVirtual E) :
    ∃ b ∈ blockVirtual E, ∀ u, eval b u = |eval z u| := by
  obtain ⟨K,L,hK,hL,he⟩ := eval_is_block_difference E hz
  let H := hullOfTwo K L
  have hH : H.carrier ⊆ (E : Set _) :=
    closure_minimal (convexHull_min (union_subset hK hL) E.convex) E.closed_of_finiteDimensional
  let b := (atom H - atom K) + (atom H - atom L)
  have hm := atom_mem_blockVirtual hH
  refine ⟨b,Submodule.add_mem _ (Submodule.sub_mem _ hm (atom_mem_blockVirtual hK))
    (Submodule.sub_mem _ hm (atom_mem_blockVirtual hL)),?_⟩
  intro u
  simp only [b,H,map_add,map_sub,Pi.sub_apply,Pi.add_apply,eval_atom,supportFn_hullOfTwo,he]
  rcases le_total (supportFn K u) (supportFn L u) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem unrestricted_abs_virtual (z : Virtual n) : ∃ b : Virtual n, ∀ u, eval b u = |eval z u| := by
  obtain ⟨p,m,hp,hm⟩ := virtual_parts z
  refine ⟨p+m,fun u => ?_⟩
  simp only [map_add,Pi.add_apply,hp,hm]
  rcases le_total (eval z u) 0 with h | h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]

theorem local_linear_virtual (E : Submodule ℝ (Space n)) (s : E) :
    atom (pointBody (s : Space n)) ∈ blockVirtual E := by
  apply atom_mem_blockVirtual
  rintro _ (rfl : _ = _)
  exact s.property

theorem restricted_point {E : Submodule ℝ (Space n)} (e : Space d ≃ₗᵢ[ℝ] E) (s : Space d) :
    restrictedTrace e (atom (pointBody (e s : Space n))) = innerTests d s := by
  ext u
  change eval (atom (pointBody (e s : Space n))) _ = _
  rw [eval_atom,supportFn_pointBody]
  exact e.inner_map_map s (u : Space d)

/-- Affine test along a ray of positive measures; the moving direction may
have lower-dimensional support. -/
theorem affine_ray_nonneg {a b : ℝ} (h : ∀ t : NNReal, 0 ≤ a + (t : ℝ) * b) : 0 ≤ b := by
  by_contra! hneg
  let t : NNReal := ⟨(|a|+1)/(-b),div_nonneg (by positivity) (neg_nonneg.mpr hneg.le)⟩
  have ht := h t
  have he : (t : ℝ)*b = -(|a|+1) := by
    change ((|a|+1)/(-b))*b = -(|a|+1)
    field_simp [hneg.ne]
  rw [he] at ht
  linarith [le_abs_self a]

theorem moment_mixture (μ ν : Area d) (t : NNReal) (f : C(Dir d,ℝ)) :
    moment (μ+t•ν) f = moment μ f + (t : ℝ) * moment ν f := by
  unfold moment
  rw [FiniteMeasure.toMeasure_add,integral_add_measure (moment_integrable μ f)
    (moment_integrable (t•ν) f),FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
  rfl

theorem mixture_span (μ ν : Area d) (hμ : supportSpan μ = ⊤) (t : NNReal) :
    supportSpan (μ+t•ν) = ⊤ := by
  apply top_unique
  rw [← hμ]
  apply Submodule.span_mono
  apply Set.image_mono
  change (μ : Measure (Dir d)).support ⊆ ((μ+t•ν : Area d) : Measure (Dir d)).support
  rw [FiniteMeasure.toMeasure_add,Measure.support_add]
  exact subset_union_left

end AFStability
