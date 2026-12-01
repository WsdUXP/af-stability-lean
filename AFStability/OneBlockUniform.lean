import AFStability.OneBlockVariation
import AFStability.OneBlockLift

/-! The full output of Lemma 1.8 follows from the uniform estimate on
the actual common primitives, with no sample-dependent normalization
assumptions or bounds. -/
noncomputable section
namespace AFStability.OneBlock
open AFPart2 AFPart2.Geometry AFStability.Gluing AFStability.Quadrature Set MeasureTheory
variable {k d : ℕ}

def SampleData (ξ ν : Area d) : Prop :=
  (supp ν).Finite ∧ ν.mass = ξ.mass ∧ (∫ u, sphereMoments d u ∂(ν : Measure _)) =
      (∫ u, sphereMoments d u ∂(ξ : Measure _))

def CommonSelections (C : Refs k) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ (m : ℕ) (f : Fin m → C(Dir d,ℝ)), ∃ (A : Body d) (ν : Area d),
    direction A = ⊤ ∧ IsSurfaceArea A ν ∧ isPoly A ∧ (0 : Space d) ∈ A.carrier ∧ SampleData ξ ν ∧
    (∀ i, moment ν (f i) = moment ξ (f i)) ∧ ∀ g ∈ repeats C a, ∃ w ∈ unchangedVirtuals C a,
      absIntegral (PartI.area (intrinsicReplacement C a e A) (ball _)) (virtualTrace _ (g-w)) ≤
        K*Real.sqrt (-form (intrinsicReplacement C a e A) g g)

theorem selectedPolytopes_of_commonEstimates {C : Refs k} (hc : Critical C) (a : MaxBlock C)
    (e : Space d ≃ₗᵢ[ℝ] blockSpace C a.val) (ξ : Area d) (source : PartI.IsCoordinateArea C a e ξ)
    (samples : CommonSelections C a e ξ) : SelectedPolytopes C a e ξ := by
  let B := ball (k+2)
  let A := subspaceBall (blockSpace C a.val)
  let V := mv C B B
  let c := mv C B A
  have hV : 0 < V := PartI.ball_positive C hc
  have hc' : 0 < c := by
    rw [show c = mv C A B from mv_symm C B A]
    simpa [criticalBall,A,B] using
      (blockBall_tests_of_spaces (T := C) hc (PartI.dimension_criterion _) (fun _ => le_rfl) (fun _ => rfl)).2.2 a
  obtain ⟨r,hr⟩ := PartI.critical_volume_density_4_1 hc a e B B
  obtain ⟨s,hs⟩ := PartI.critical_volume_density_4_1 hc a e B A
  obtain ⟨K,hK,law⟩ := samples
  let δ := min V c
  have pos : 0 < δ := lt_min hV hc'
  refine ⟨fullConstant k δ V K,fullConstant_nonneg pos hV.le hK,fun m f => ?_⟩
  let h : Fin (m+2) → C(Dir d,ℝ) := Fin.cons (virtualTrace _ r) (Fin.cons (virtualTrace _ s) f)
  obtain ⟨Q,ν,full,surf,poly,center,good,hm,est⟩ := law (m+2) h
  let J : LocalBody C a := ⟨embeddedBody e Q,embeddedBody_inside e Q,embeddedBody_full e Q full⟩
  let T := overwriteBlock C a J.val
  let b := replaceLabel hc a J a
  have old : PartI.HasBlockMeasure C a e C ξ := .unchanged (fun _ _ => rfl) source
  have new : PartI.HasBlockMeasure C a e T ν :=
    .repeated Q full (fun i hi => by simp [T,overwriteBlock,J,hi]) surf
  have out (i) (hi : i ∉ a.val) : T i = C i := by simp [T,overwriteBlock,hi]
  have mr : moment ν (virtualTrace d r) = moment ξ (virtualTrace d r) := by simpa [h] using hm 0
  have ms : moment ν (virtualTrace d s) = moment ξ (virtualTrace d s) := by simpa [h] using hm (0 : Fin (m+1)).succ
  have eqV : mv T B B = V := (hr T out ν new).trans (mr.trans (hr C (fun _ _ => rfl) ξ old).symm)
  have eqc : mv T B A = c := (hs T out ν new).trans (ms.trans (hs C (fun _ _ => rfl) ξ old).symm)
  have hT := label_critical hc a J
  obtain ⟨H⟩ := actual_normal_family hT b
  choose η hη using PartI.intrinsic_area_ambient_exists hT
  have W := unchanged_under_replacement hc a J
  refine ⟨Q,ν,full,surf,poly,center,good.2.1,good.2.2,fun i => by simpa [h] using hm i.succ.succ,?_⟩
  apply holdsWith_of_commonPrimitive b _ (unchangedVirtuals C a) H hη (W ▸ unchanged_le_full b hη)
    (fun w hw => unchanged_radical a T (fun j hj => unchanged_outside hc a j hj J) hw) pos hK
  · have hb : criticalBall T b = atom A := by simp only [criticalBall,T,b,A,label_space]
    rw [hb,form_atom,eqc]
    exact min_le_right _ _
  · rw [eqV]; exact ⟨min_le_left _ _,le_rfl⟩
  · intro g hg
    exact est g (primitive_after_replacement hc a J hg)
end AFStability.OneBlock
