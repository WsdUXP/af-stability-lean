import AFStability.DualityGeometry

/-! Lemma 1.2. The two positive perturbations are built on the critical
block's own sphere. Adding a multiple of either perturbation to the original
measure permits the use of Minkowski existence even for nonspanning measures. -/

noncomputable section
open Set MeasureTheory
namespace AFStability
open AFPart2.Geometry
variable {k d : ℕ}

/-- The fixed critical block in orthonormal coordinates. Its mixed area
measures have a common moment integrand for each virtual test (Part I,
Lemma 4.1). On a local test that integrand is the restriction times a
fixed scalar (Part I, (2.6)). -/
structure DualityFamily (C : Refs k) (a : MaxBlock C) (X : Body (k+2))
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) where
  ξ : Area d
  span : supportSpan ξ = ⊤
  centered : normalMean ξ = 0
  S : Area (k+2)
  original : IsArea C X S
  ambient : Body d → Area (k+2)
  area : ∀ A, direction A = ⊤ → IsArea (intrinsicReplacement C a e A) X (ambient A)
  density : ∀ z : Virtual (k+2), ∃ g : C(Dir d,ℝ), moment S (virtualTrace _ z) = moment ξ g ∧
    ∀ A ν, direction A = ⊤ → IsSurfaceArea A ν → moment (ambient A) (virtualTrace _ z) = moment ν g
  projection : ∃ c : ℝ, ∀ z ∈ blockVirtual (blockSpace C a.val),
    moment S (virtualTrace _ z) = c * moment ξ (restrictedTrace e z) ∧
    ∀ A ν, direction A = ⊤ → IsSurfaceArea A ν →
      moment (ambient A) (virtualTrace _ z) = c * moment ν (restrictedTrace e z)

/-- The absolute error of an intrinsic body modulo translations is bounded
by the ambient error of any body having the same pairings on all replacements. -/
theorem intrinsic_duality {C : Refs k} (a : MaxBlock C) (X : Body (k+2))
    {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : DualityFamily C a X e)
    (minkowski : SurfaceAreaExistence d) (z ψ : Virtual (k+2))
    (hψ : ψ ∈ blockVirtual (blockSpace C a.val))
    (htest : ∀ A, direction A = ⊤ → form (intrinsicReplacement C a e A) (z-ψ) (atom X) = 0) :
    ∃ s ∈ blockSpace C a.val,
      (∫ u, |eval ψ u - linearFn s u| ∂(H.S : Measure (Dir (k+2)))) ≤
        ∫ u, |eval z u| ∂(H.S : Measure (Dir (k+2))) := by
  obtain ⟨b,hb⟩ := unrestricted_abs_virtual z
  obtain ⟨g,hg,hg'⟩ := H.density b
  obtain ⟨c,hproj⟩ := H.projection
  let p := restrictedTrace e ψ
  obtain ⟨s,F,hF,hL,hs⟩ := l1_norming_pair H.ξ (innerTests d) p
  obtain ⟨νp,νm,hν⟩ := positive_perturbations H.ξ F hF
  have hc₀ (s : Space d) : moment H.ξ (innerTests d s) = 0 := by
    rw [moment_inner,H.centered,inner_zero_right]
  have centeredP (s : Space d) : moment νp (innerTests d s) = 0 := by
    rw [(hν _).1,hc₀,hL,add_zero]
  have centeredM (s : Space d) : moment νm (innerTests d s) = 0 := by
    rw [(hν _).2,hc₀,hL,sub_zero]
  have hbound (ν : Area d) (center : ∀ s, moment ν (innerTests d s) = 0) :
      |c * moment ν p| ≤ moment ν g := by
    have ray (t : NNReal) : |c * (moment H.ξ p + (t : ℝ) * moment ν p)| ≤
        moment H.ξ g + (t : ℝ) * moment ν g := by
      let η := H.ξ + t • ν
      have hη : normalMean η = 0 := by
        apply normalMean_zero_of_tests
        intro v
        rw [moment_mixture,hc₀,center,mul_zero,add_zero]
      obtain ⟨A,hA,hξ⟩ := minkowski η (mixture_span H.ξ ν H.span t) hη
      have he := virtual_area_representation (intrinsicReplacement C a e A) X (H.ambient A) (H.area A hA) (z-ψ)
      have hs' : moment (H.ambient A) (virtualTrace _ z) =
          moment (H.ambient A) (virtualTrace _ ψ) := by
        rw [htest A hA,mul_zero] at he
        simp only [map_sub,Pi.sub_apply] at he
        rw [integral_sub (integrable_eval _ _) (integrable_eval _ _)] at he
        exact sub_eq_zero.mp he
      have hsign : |moment (H.ambient A) (virtualTrace _ z)| ≤ moment (H.ambient A) (virtualTrace _ b) := by
        have hnorm := norm_integral_le_integral_norm (μ := (H.ambient A : Measure (Dir (k+2)))) (eval z)
        simpa only [Real.norm_eq_abs, moment,virtualTrace,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,hb]
          using hnorm
      change |c * (moment H.ξ (restrictedTrace e ψ) + (t : ℝ) * moment ν (restrictedTrace e ψ))| ≤ _
      rw [←moment_mixture,←moment_mixture,←(hproj ψ hψ).2 A η hA hξ,←hg' A η hA hξ,←hs']
      exact hsign
    apply abs_le.mpr
    constructor
    · have h := affine_ray_nonneg (a := moment H.ξ g + c*moment H.ξ p)
          (b := moment ν g + c*moment ν p) (fun t => by linarith [(abs_le.mp (ray t)).1])
      linarith
    · have h := affine_ray_nonneg (a := moment H.ξ g - c*moment H.ξ p)
          (b := moment ν g - c*moment ν p) (fun t => by linarith [(abs_le.mp (ray t)).2])
      linarith
  have hplus := (abs_le.mp (hbound νp centeredP)).2
  have hminus := (abs_le.mp (hbound νm centeredM)).1
  rw [(hν p).1,(hν g).1] at hplus
  rw [(hν p).2,(hν g).2] at hminus
  have hf : c * F p ≤ moment H.ξ g := by linarith
  let v : Virtual (k+2) := atom (pointBody (e s : Space (k+2)))
  obtain ⟨q,hq,heq⟩ := local_abs_virtual (blockSpace C a.val) (ψ-v)
    (Submodule.sub_mem _ hψ (local_linear_virtual _ (e s)))
  have ha (u : Dir (k+2)) : eval q u = |eval ψ u - linearFn (e s : Space (k+2)) u| := by
    simpa [v] using heq u
  have hres : restrictedTrace e q = absTrace (p - innerTests d s) := by
    ext u
    change eval q (embeddedDirection e u) = |eval ψ (embeddedDirection e u) - (innerTests d s) u|
    rw [ha]
    have hi := congrArg (fun h : C(Dir d,ℝ) => h u) (restricted_point e s)
    simpa [restrictedTrace,virtualTrace] using congrArg (fun x : ℝ => |eval ψ (embeddedDirection e u) - x|) hi
  refine ⟨e s,(e s).property,?_⟩
  have htt := (hproj q hq).1
  rw [hres,←hs] at htt
  have hz : (∫ u, |eval z u| ∂(H.S : Measure (Dir (k+2)))) = moment H.ξ g := by
    rw [← hg]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun u => (hb u).symm))
  calc
    _ = moment H.S (virtualTrace _ q) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun u => (ha u).symm))
    _ = c * F p := htt
    _ ≤ moment H.ξ g := hf
    _ = _ := hz.symm

/-- Estimate (6). The replacement-dependent local part of the correction
can be replaced with a translation at a cost of at most a factor of two. -/
theorem intrinsic_cancellation {C : Refs k} (a : MaxBlock C) (X : Body (k+2))
    {e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val} (H : DualityFamily C a X e)
    (minkowski : SurfaceAreaExistence d) (g w ψ : Virtual (k+2))
    (hψ : ψ ∈ blockVirtual (blockSpace C a.val))
    (htest : ∀ A, direction A = ⊤ → form (intrinsicReplacement C a e A) (w-g) (atom X) = 0) :
    ∃ s ∈ blockSpace C a.val,
      (∫ u, |eval g u - (eval w u + linearFn s u)| ∂(H.S : Measure (Dir (k+2)))) ≤
        2 * ∫ u, |eval g u - eval (w+ψ) u| ∂(H.S : Measure (Dir (k+2))) := by
  obtain ⟨s,hs,h⟩ := intrinsic_duality a X H minkowski ((w+ψ)-g) ψ hψ (by
    intro A hA
    rw [show w + ψ - g - ψ = w-g by abel]
    exact htest A hA)
  have he (u : Dir (k+2)) : |eval ((w+ψ)-g) u| = |eval g u - eval (w+ψ) u| := by
    simp only [map_sub,Pi.sub_apply,abs_sub_comm (eval (w+ψ) u)]
  simp_rw [he] at h
  let f : C(Dir (k+2),ℝ) := absTrace (virtualTrace _ g - virtualTrace _ (w+ψ))
  let p : C(Dir (k+2),ℝ) := absTrace (virtualTrace _ ψ - virtualTrace _ (atom (pointBody s)))
  let q : C(Dir (k+2),ℝ) := absTrace (virtualTrace _ g -
    (virtualTrace _ w + virtualTrace _ (atom (pointBody s))))
  have hq : q ≤ f+p := by
    intro u
    change |eval g u - (eval w u + eval (atom (pointBody s)) u)| ≤
      |eval g u - eval (w+ψ) u| + |eval ψ u - eval (atom (pointBody s)) u|
    simp only [map_add,Pi.add_apply,eval_atom,supportFn_pointBody]
    rw [show eval g u - (eval w u + linearFn s u) =
      (eval g u -(eval w u + eval ψ u)) + (eval ψ u-linearFn s u) by ring]
    exact abs_add_le _ _
  have bound : moment H.S q ≤ moment H.S f + moment H.S p := by
    have hh := integral_mono (moment_integrable H.S q) (moment_integrable H.S (f+p)) hq
    exact hh.trans_eq ((momentLinear H.S).map_add f p)
  have hp : moment H.S p ≤ moment H.S f := by
    simpa [p,f,moment,absTrace,virtualTrace] using h
  refine ⟨s,hs,?_⟩
  have hh : moment H.S q ≤ 2 * moment H.S f := by linarith
  simpa [q,f,moment,absTrace,virtualTrace] using hh

end AFStability
