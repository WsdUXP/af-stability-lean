import AFStability.OneBlockFloor
import AFStability.OneBlockInner
import AFStability.OneBlockRadius
import AFStability.OneBlockSelection

/-! Lift the single-block sampling estimate from polytopal outside slots
to arbitrary outside slots of a centered critical tuple. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Quantitative AFStability.Quadrature MeasureTheory Set
variable {k d n : ℕ}

def SelectedPolytopes (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ (m:ℕ) (f : Fin m → C(Dir d,ℝ)), ∃ (A : Body d) (ν : Area d),
    direction A = ⊤ ∧ IsSurfaceArea A ν ∧ isPoly A ∧ (0 : Space d) ∈ A.carrier ∧
    ν.mass = ξ.mass ∧ (∫ u, sphereMoments d u ∂(ν : Measure _)) =
      (∫ u, sphereMoments d u ∂(ξ : Measure _)) ∧
    (∀ i, moment ν (f i) = moment ξ (f i)) ∧ HoldsWith (intrinsicReplacement C a e A) K

private def castChart {E F : Submodule ℝ (Space n)} (h : E = F) (e : Space d ≃ₗᵢ[ℝ] E) :
    Space d ≃ₗᵢ[ℝ] F := h ▸ e

private theorem cast_embed {E F : Submodule ℝ (Space n)} (h : E = F) (e : Space d ≃ₗᵢ[ℝ] E)
    (A : Body d) : embeddedBody (castChart h e) A = embeddedBody e A := by cases h; rfl

private theorem cast_trace {E F : Submodule ℝ (Space n)} (h : E = F) (e : Space d ≃ₗᵢ[ℝ] E)
    (z : Virtual n) : restrictedTrace (castChart h e) z = restrictedTrace e z := by cases h; rfl

private theorem radius_ball {M : ℝ} (pos : 0 < M) {x : Space n} (hx : ‖x‖ ≤ M) :
    x ∈ (M • ball n).carrier := by
  refine ⟨M⁻¹ • x,?_,by simp [pos.ne']⟩
  change M⁻¹ • x ∈ Metric.closedBall (0 : Space n) 1
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←div_eq_inv_mul]
  exact (div_le_one pos).mpr hx

private theorem holds_mono {C : Refs k} {K L : ℝ} (h : HoldsWith C K) (le : K ≤ L) : HoldsWith C L := by
  intro f hf
  obtain ⟨s,w,hw,all⟩ := h f hf
  exact ⟨s,w,hw,fun X μ hm => (all X μ hm).trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))⟩

theorem selected_of_polytopal_outside {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (center : centeredRefs C) (others : ∀ b : MaxBlock C, b ≠ a → ∀ i ∈ b.val, isPoly (C i))
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ)
    (small : ∀ (P : Refs k) (b : MaxBlock P) (eP : Space d ≃ₗᵢ[ℝ] blockSpace P b.val),
      Critical P → centeredRefs P → (∀ i ∉ b.val, isPoly (P i)) →
      PartI.IsCoordinateArea P b eP ξ → SelectedPolytopes P b eP ξ) :
    SelectedStability C a e ξ := by
  obtain ⟨P,hP,cP,inner,poly,blocks⟩ := one_block_inner_family hc a center others
  have spaces (s : Finset (Fin k)) : blockSpace P s = blockSpace C s := by
    simp only [blockSpace,fun i => (inner i).2]
  obtain ⟨b,hb⟩ := maximalBlock_survives (D:=P) hc (fun s => (spaces s) ▸ le_rfl) a
    (congrArg (fun E : Submodule ℝ (Space (k+2)) => Module.finrank ℝ E) (spaces a.val))
  have eqsp : blockSpace C a.val = blockSpace P b.val := by rw [hb,spaces]
  let eP := castChart eqsp e
  have sourceP : PartI.IsCoordinateArea P b eP ξ := by
    intro K hK
    change moment ξ (restrictedTrace (castChart eqsp e) (atom K)) = _
    rw [cast_trace,source K (eqsp.symm ▸ hK)]
    apply congrArg (fun z : ℝ => (d:ℝ)*z)
    change intrinsicFor C a.val (blockSpace C a.val) K = intrinsicFor P b.val (blockSpace P b.val) K
    rw [hb,spaces]
    exact intrinsicFor_congr (fun i hi => (blocks a i hi).symm) _ _
  have tuples (A : Body d) : intrinsicReplacement P b eP A = overwriteBlock P a (embeddedBody e A) := by
    funext i
    simp [intrinsicReplacement,overwriteBlock,hb,eP,cast_embed]
  obtain ⟨K,hK,choose⟩ := small P b eP hP cP (fun i hi => poly i (hb ▸ hi)) sourceP
  obtain ⟨D,h,Dpos,floor⟩ := floor_moments P hP b eP ξ sourceP
  have hd : 2 ≤ d := by
    have hr : d = blockDim C a := by simpa [blockDim] using e.toLinearEquiv.finrank_eq
    exact hr ▸ PartI.blockDim_ge_two a
  obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
  obtain ⟨R,hR,diam⟩ := uniform_replacement_diameter ξ (PartI.intrinsic_area_spanning hc a e source)
    (PartI.intrinsic_area_centered hc a e source)
  obtain ⟨M₀,hm₀,radii⟩ := finite_outer_radius C
  let M := max M₀ R
  have hm : 1 ≤ M := hm₀.trans (le_max_left _ _)
  have hpos : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hC (i) : C i ≤ M • ball _ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := radii i hx
    apply radius_ball hpos
    have hy' : ‖y‖ ≤ 1 := by simpa [ball, Metric.mem_closedBall] using hy
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ M₀)]
    exact (mul_le_of_le_one_right (by linarith) hy').trans (le_max_left _ _)
  let L := replacementFactor k M D * (1+K)
  refine ⟨max 0 L,le_max_left _ _,fun m tests => ?_⟩
  obtain ⟨A,ν,full,surface,hpoly,zeroA,hmass,hmom,matched,base⟩ :=
    choose (m+(k+1)) (Fin.addCases tests h)
  have first (i) := matched (Fin.castAdd (k+1) i)
  have last (i) := matched (Fin.natAdd m i)
  have floors := floor A ν full surface (fun i => by simpa using last i)
  rw [tuples] at base floors
  let Z := embeddedBody e A
  have hzero : (0 : Space (k+2)) ∈ Z.carrier := ⟨0,zeroA,by simp⟩
  have bound : Z ≤ M • ball _ := by
    rintro x ⟨y,hy,rfl⟩
    apply radius_ball hpos
    change ‖e y‖ ≤ M
    rw [e.norm_map]
    exact (by simpa using diam ν A hmass hmom full surface y hy 0 zeroA : ‖y‖ ≤ R).trans (le_max_right _ _)
  obtain hs := inserted_stability hc a cP inner poly blocks Z (Gluing.embeddedBody_full e A full)
    (Gluing.embeddedBody_poly e A hpoly) hzero hm hC bound Dpos floors hK base
  exact ⟨A,ν,full,surface,(fun i => by simpa using first i),holds_mono hs (le_max_right _ _)⟩

end AFStability.OneBlock
