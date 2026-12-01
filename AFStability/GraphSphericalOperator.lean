import AFStability.GraphFaceMeasure
import AFStability.GraphLipschitz

/-! Integration by parts on one edge of the spherical normal fan. A support
point valid throughout the arc makes a polytopal support function harmonic
there. The two boundary terms are its actual outgoing one-sided slopes. -/
noncomputable section
open Filter MeasureTheory AFPart2.Geometry Set
open scoped Topology
namespace AFStability.Graph
variable {n : ℕ}

def harmonic (A B t : ℝ) := A * Real.cos t + B * Real.sin t
def harmonicVel (A B t : ℝ) := -A * Real.sin t + B * Real.cos t

theorem hasDerivAt_harmonic (A B t : ℝ) : HasDerivAt (harmonic A B) (harmonicVel A B t) t := by
  convert ((Real.hasDerivAt_cos t).const_mul A).add ((Real.hasDerivAt_sin t).const_mul B) using 1
  unfold harmonicVel; ring

theorem hasDerivAt_harmonicVel (A B t : ℝ) : HasDerivAt (harmonicVel A B) (-harmonic A B t) t := by
  convert ((Real.hasDerivAt_sin t).const_mul (-A)).add ((Real.hasDerivAt_cos t).const_mul B) using 1
  unfold harmonic; ring

/-- The absolutely continuous integration-by-parts identity. -/
theorem harmonic_arc_pairing (A B l r : ℝ) {z : ℝ → ℝ} {K : NNReal} (hl : LipschitzWith K z) :
    ∫ s in l..r, z s * harmonic A B s - deriv z s * harmonicVel A B s =
      z l * harmonicVel A B l - z r * harmonicVel A B r := by
  have hz : AbsolutelyContinuousOnInterval z l r := hl.lipschitzOnWith.absolutelyContinuousOnInterval
  have H : ContDiff ℝ 1 (harmonicVel A B) := by unfold harmonicVel; fun_prop
  have hd s := (hasDerivAt_harmonicVel A B s).deriv
  have ibp := hz.integral_deriv_mul_eq_sub (H.contDiffOn.absolutelyContinuousOnInterval (a := l) (b := r))
  calc
    _ = -(∫ s in l..r, deriv z s * harmonicVel A B s + z s * deriv (harmonicVel A B) s) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [hd]; ring
    _ = _ := by rw [ibp]; ring

/-- Reversal of the oriented unit-speed spherical chart, also valid for
nonunit vectors. It identifies the outgoing tangent at the far endpoint. -/
theorem circle_reverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u a : E) (l t : ℝ) :
    circle (circle u a l) (Real.sin l • u - Real.cos l • a) t = circle u a (l-t) := by
  simp only [circle,Real.cos_sub,Real.sin_sub,smul_add,smul_sub,smul_smul,add_smul,sub_smul]
  module

/-- A common normal cone for `X` along the full edge suffices to compute
both one-sided endpoint slopes, without imposing differentiability at the
vertices or assumptions on neighboring edges. -/
theorem polyhedral_arc_pairing (u w : Dir n) (a : TangentDir u) (b : TangentDir w)
    (L : ℝ) (hL : 0 < L) (finish : w.val = circle u.val a.val.val L)
    (backward : b.val.val = Real.sin L • u.val - Real.cos L • a.val.val)
    (X : Body n) (p : Space n)
    (normal : ∀ s ∈ Icc 0 L, homogeneousSupport X (circle u.val a.val.val s) =
      inner ℝ p (circle u.val a.val.val s)) (f : Virtual n) :
    let z := fun s => homogeneousEval f (circle u.val a.val.val s)
    let h := fun s => homogeneousSupport X (circle u.val a.val.val s)
    (∫ s in (0:ℝ)..L, z s * h s - deriv z s * deriv h s) =
      eval f u * outgoingSlope X u a + eval f w * outgoingSlope X w b := by
  let z := fun s => homogeneousEval f (circle u.val a.val.val s)
  let h := fun s => homogeneousSupport X (circle u.val a.val.val s)
  let A := inner ℝ p u.val
  let B := inner ℝ p a.val.val
  have linear (s : ℝ) (hs : s ∈ Icc 0 L) : h s = harmonic A B s := by
    change homogeneousSupport X _ = _
    rw [normal s hs]
    simp [circle,harmonic,A,B,inner_add_right,real_inner_smul_right,mul_comm]
  have germ : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, t ∈ Icc 0 L := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hL).filter_mono nhdsWithin_le_nhds] with t ht htL
    exact ⟨ht,htL.le⟩
  have near : h =ᶠ[𝓝[Ici 0] 0] harmonic A B := germ.mono linear
  have startSlope : outgoingSlope X u a = harmonicVel A B 0 :=
    ((hasDerivAt_harmonic A B 0).hasDerivWithinAt.congr_of_eventuallyEq near (linear _ ⟨le_rfl,hL.le⟩)).derivWithin (uniqueDiffOn_Ici _ _ (by simp))
  have rev (t : ℝ) : circle w.val b.val.val t = circle u.val a.val.val (L-t) := by rw [finish,backward,circle_reverse]
  have endNear : (fun t => homogeneousSupport X (circle w.val b.val.val t)) =ᶠ[𝓝[Ici 0] 0] (fun t => harmonic A B (L-t)) := by
    filter_upwards [germ] with s hs
    rw [rev]
    exact linear _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have dback : HasDerivAt (fun t => harmonic A B (L-t)) (-harmonicVel A B L) 0 := by
    simpa using (hasDerivAt_harmonic A B (L-(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).const_sub L)
  have backSlope : outgoingSlope X w b = -harmonicVel A B L := by
    have H := dback.hasDerivWithinAt.congr_of_eventuallyEq endNear (by rw [rev]; exact linear _ ⟨by linarith, by linarith⟩)
    exact H.derivWithin (uniqueDiffOn_Ici _ _ (by simp))
  have dh (t : ℝ) (ht : t ∈ Ioo 0 L) : deriv h t = harmonicVel A B t := by
    apply HasDerivAt.deriv
    apply (hasDerivAt_harmonic A B t).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact linear _ ⟨hs.1.le,hs.2.le⟩
  have heq : (∫ s in (0:ℝ)..L, z s * h s - deriv z s * deriv h s) =
      ∫ s in (0:ℝ)..L, z s * harmonic A B s - deriv z s * harmonicVel A B s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume L] with s hs
    intro H
    rw [Set.uIoc_of_le hL.le] at H
    rw [linear s ⟨H.1.le,H.2⟩,dh s ⟨H.1,lt_of_le_of_ne H.2 hs⟩]
  obtain ⟨K,hK⟩ := virtual_circle_lipschitz f u.val a.val.val
  have h0 : z 0 = eval f u := by simp [z,circle,homogeneousEval_dir]
  have hend : z L = eval f w := by simp [z,← finish,homogeneousEval_dir]
  change (∫ s in (0:ℝ)..L, z s * h s - deriv z s * deriv h s) = _
  rw [heq,harmonic_arc_pairing A B 0 L (z := z) hK,startSlope,backSlope,h0,hend]
  ring

end AFStability.Graph
