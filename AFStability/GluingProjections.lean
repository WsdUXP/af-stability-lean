import AFStability.GluingCancellation
import AFStability.BlockProjection

/-! Block projection on an unchanged set of indices, for an arbitrary ambient
test and arbitrary changes to every other index. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
variable {k : ℕ}

theorem projection_frozen {C R : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ)
    (fixed : ∀ i ∈ a.val, R i = C i) (X : Body (k+2)) :
    ∃ c : ℝ, ∀ z ∈ blockVirtual (blockSpace C a.val), form R z (atom X) = c * blockIntegral ξ z := by
  let E := blockSpace C a.val
  let m := Module.finrank ℝ E
  let u := complementVolume R a.val E X / (Nat.choose (k+2) (a.val.card+1) : ℝ)
  let c := u / (m : ℝ)
  have nonzero : (m : ℝ) ≠ 0 := by
    change (Module.finrank ℝ (blockSpace C a.val) : ℝ) ≠ 0
    rw [a.property.1.2]
    positivity
  have inside (i) (h : i ∈ a.val) : direction (R i) ≤ E := by
    rw [fixed i h]
    exact le_iSup₂_of_le i h le_rfl
  have atomId (K : Body (k+2)) (hK : K.carrier ⊆ E) :
      form R (atom K) (atom X) = c * blockIntegral ξ (atom K) := by
    rw [form_atom,PartI.saturated_projection R a.val E a.property.1.2 inside K X hK,
      intrinsicFor_congr fixed E K]
    have hiK : blockIntegral ξ (atom K) = (m : ℝ)*intrinsicFor C a.val E K := by
      simpa only [blockIntegral,eval_atom] using hi.2 K hK
    rw [hiK]
    calc
      _ = u * intrinsicFor C a.val E K := by dsimp [u]; ring
      _ = c * ((m:ℝ)*intrinsicFor C a.val E K) := by dsimp [c];field_simp
  refine ⟨c,fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨K,hK,rfl⟩ := hz
    exact atomId K hK
  | zero => simp [blockIntegral]
  | add z t _ _ hz ht =>
    simp [blockIntegral,integral_add (integrable_eval _ ξ) (integrable_eval _ ξ),hz,ht,mul_add]
  | smul t z _ hz =>
    simp [blockIntegral,integral_const_mul,smul_eq_mul,hz,mul_left_comm]

theorem unchangedProjection_of_intrinsic {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (ξ : Unchanged a b → Area (k+2)) (hi : ∀ t, IsIntrinsicArea C t.val.val (blockSpace C t.val.val) (ξ t)) :
    UnchangedProjection C a b ξ :=
  fun i j t X => projection_frozen t.val (hi t) (fun _ hm => pairRefs_unchanged hc a b i j t hm) X

theorem frozen_original_projection {C : Refs k} (a : MaxBlock C) {ξ : Area (k+2)}
    (hi : IsIntrinsicArea C a.val (blockSpace C a.val) ξ) : OriginalBlockProjection C a ξ :=
  fun X => projection_frozen a hi (fun _ _ => rfl) X

/-- Ratio of the projection factors on an unchanged block, tested by two
different block balls, is positive. Positivity is witnessed by testing the
changed ambient mixed volume against the intrinsic block ball. -/
theorem projection_ratio {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (ξ : Unchanged a b → Area (k+2)) (hi : ∀ t, IsIntrinsicArea C t.val.val (blockSpace C t.val.val) (ξ t))
    (i j) (c d : MaxBlock C) (t : Unchanged a b) (htc : c ≠ t.val) (htd : d ≠ t.val) :
    ∃ p ≥ (0 : ℝ), ∀ z ∈ blockVirtual (blockSpace C t.val.val),
      form C z (criticalBall C c) = p * form (pairRefs C a b i j) z (criticalBall C d) := by
  let D := pairRefs C a b i j
  let q := criticalBall C t.val
  have hq : q ∈ blockVirtual (blockSpace C t.val.val) := atom_mem_blockVirtual fun _ hx => hx.2
  obtain ⟨l,hl⟩ := frozen_original_projection t.val (hi t) (ballOf C c)
  obtain ⟨r,hr⟩ := unchangedProjection_of_intrinsic hc a b ξ hi i j t (ballOf C d)
  have ip := (blockBall_tests_of_spaces (T:=C) hc (PartI.dimension_criterion _) (fun _ => le_rfl)
    (fun _ => rfl)).2.1 c t.val htc
  have grow := pairRefs_spaces hc a b i j
  have jp := (blockBall_tests_of_spaces hc (PartI.dimension_criterion _) grow.1 grow.2).2.1 d t.val htd
  have leq : form C q (criticalBall C c) = l * blockIntegral (ξ t) q := hl _ hq
  have req : form D q (criticalBall C d) = r * blockIntegral (ξ t) q := hr _ hq
  let m := blockIntegral (ξ t) q
  have hpos : 0 < l*m := leq ▸ ip
  have hpos' : 0 < r*m := req ▸ jp
  have hc : 0 < l/r := by
    calc
      0 < (l*m)/(r*m) := div_pos hpos hpos'
      _ = l/r := mul_div_mul_right _ _ (right_ne_zero_of_mul hpos.ne')
  refine ⟨l/r,hc.le,?_⟩
  intro z hz
  change form C z (atom (ballOf C c)) = _ * form D z (atom (ballOf C d))
  rw [hl _ hz,hr _ hz]
  field_simp [left_ne_zero_of_mul hpos'.ne']

end AFStability.Gluing
