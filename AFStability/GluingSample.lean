import AFStability.GluingCase
import AFStability.Unnormalized
import AFStability.GluingSelection

/-! Estimates at the three genuine reference tuples arising from a pair of
full-dimensional replacement bodies. -/
noncomputable section
open AFPart2 AFPart2.Geometry MeasureTheory Set
namespace AFStability.Gluing
open Quantitative
variable {k : ℕ}

abbrev testSum (C : Refs k) (a b : MaxBlock C) := ballOf C a + ballOf C b

theorem pairRefs_spaces {C : Refs k} (hc : Critical C) (a b : MaxBlock C)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    (∀ m, direction (C m) ≤ direction (pairRefs C a b i j m)) ∧
    (∀ c : MaxBlock C, blockSpace (pairRefs C a b i j) c.val = blockSpace C c.val) := by
  cases i with
  | none =>
    cases j with
    | none => exact ⟨fun _ => le_rfl,fun _ => rfl⟩
    | some B => exact overwrite_geometry hc (fun _ => le_rfl) (fun _ => rfl) b B.property.2
  | some A =>
    have h := overwrite_geometry hc (D := C) (fun _ => le_rfl) (fun _ => rfl) a A.property.2
    cases j with
    | none => exact h
    | some B => exact overwrite_geometry hc h.1 h.2 b B.property.2

theorem testSum_positive {C : Refs k} (hc : Critical C) (a b : MaxBlock C) (hab : a ≠ b)
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    0 < mv (pairRefs C a b i j) (testSum C a b) (testSum C a b) := by
  let D := pairRefs C a b i j
  let A := ballOf C a
  let B := ballOf C b
  have hg := pairRefs_spaces hc a b i j
  have cross := (blockBall_tests_of_spaces hc (PartI.dimension_criterion k) hg.1 hg.2).2.1 b a hab.symm
  have hcross : 0 < mv D A B := by simpa [D,A,B,ballOf,criticalBall] using cross
  change 0 < mv D (A+B) (A+B)
  rw [PartI.add D A B (A+B),mv_symm D A (A+B),PartI.add D A B A]
  rw [mv_symm D B A]
  linarith [PartI.nonnegative D A A,PartI.nonnegative D B (A+B)]

theorem testSum_bound (C : Refs k) (a b : MaxBlock C) : testSum C a b ≤ (2:ℝ) • ball _ := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx.1
  have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy.1
  refine ⟨(2:ℝ)⁻¹ • (x+y),?_,by simp⟩
  change _ ∈ Metric.closedBall (0 : Space (k+2)) 1
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul]
  norm_num
  linarith [norm_add_le x y]

theorem common_pair_sum {C : Refs k} {a b : MaxBlock C} {g : Virtual (k+2)}
    (hg : Common C a b g) (i : Option (LocalBody C a)) (j : Option (LocalBody C b)) :
    form (pairRefs C a b i j) g (atom (testSum C a b)) = 0 := by
  let D := pairRefs C a b i j
  let A := ballOf C a
  let B := ballOf C b
  have h := PartI.zero_eval D (atom (A+B) - (atom A+atom B)) (by simp)
  have he := h g
  rw [form_symm D _ g] at he
  change form D g (atom (A+B)) = 0
  have ha : form D g (atom A) = 0 := (hg i j).1
  have hb : form D g (atom B) = 0 := (hg i j).2
  simpa [ha,hb] using he

def Energy (D : Refs k) (g : Virtual (k+2)) := -form D g g

def ExactBound (C : Refs k) (a b : MaxBlock C) (D : Refs k) (L : ℝ) : Prop :=
  ∀ g, Common C a b g → ∃ r : Virtual (k+2), exactExpression D (eval r) ∧
    absIntegral (PartI.area D (testSum C a b)) (virtualTrace _ (g-r)) ≤ L*Real.sqrt (Energy D g)

theorem exactBound_of_stable {C : Refs k} {a b : MaxBlock C}
    (i : Option (LocalBody C a)) (j : Option (LocalBody C b))
    (hc : Critical (pairRefs C a b i j))
    (hT : 0 < mv (pairRefs C a b i j) (testSum C a b) (testSum C a b))
    (hs : Stable (pairRefs C a b i j)) :
    ∃ L ≥ (0 : ℝ), ExactBound C a b (pairRefs C a b i j) L := by
  let D := pairRefs C a b i j
  obtain ⟨K,hK,hs⟩ := hs
  obtain ⟨H,hH,h⟩ := unnormalized D hc (testSum C a b) hT
  refine ⟨2*(H*(1+K)),by positivity,?_⟩
  intro g hg
  obtain ⟨r,hr,he⟩ := h K hK hs g
  have hp := common_pair_sum hg i j
  have hn := PartI.primitive D hT g hp
  have h := he 2 (by norm_num) (testSum C a b) (testSum_bound C a b)
  rw [hp,abs_zero,zero_add,abs_of_nonpos hn] at h
  exact ⟨r,hr,by simpa [Energy,mul_assoc,absMass,absIntegral,virtualTrace] using h⟩

abbrev firstTuple (C : Refs k) (a b : MaxBlock C) (A : LocalBody C a) :=
  pairRefs C a b (some A) none
abbrev secondTuple (C : Refs k) (a b : MaxBlock C) (B : LocalBody C b) :=
  pairRefs C a b none (some B)
abbrev bothTuple (C : Refs k) (a b : MaxBlock C) (A : LocalBody C a) (B : LocalBody C b) :=
  pairRefs C a b (some A) (some B)

structure SampleGeometry (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (A : LocalBody C a) (B : LocalBody C b) where
  first  : CornerGeometry C a b ξ (firstTuple C a b A)
  second : CornerGeometry C a b ξ (secondTuple C a b B)
  both   : CornerGeometry C a b ξ (bothTuple C a b A B)
  comparison₁ : ComparisonGeometry C a b ξ (blockSpace C b.val) C (firstTuple C a b A) (ballOf C a) (ballOf C b)
  comparison₂ : ComparisonGeometry C a b ξ (blockSpace C a.val) C (secondTuple C a b B) (ballOf C b) (ballOf C a)
  edgeA₀ : PartI.area (firstTuple C a b A) (ballOf C a) = PartI.area C (ballOf C a)
  edgeB₀ : PartI.area (secondTuple C a b B) (ballOf C b) = PartI.area C (ballOf C b)
  edgeA₁ : PartI.area (bothTuple C a b A B) (ballOf C a) = PartI.area (secondTuple C a b B) (ballOf C a)
  edgeB₁ : PartI.area (bothTuple C a b A B) (ballOf C b) = PartI.area (firstTuple C a b A) (ballOf C b)

structure SampleBound (C : Refs k) (a b : MaxBlock C) (ξ : Unchanged a b → Area (k+2))
    (A : LocalBody C a) (B : LocalBody C b) (L : ℝ) : Prop where
  first : ExactBound C a b (firstTuple C a b A) L
  second : ExactBound C a b (secondTuple C a b B) L
  both : ExactBound C a b (bothTuple C a b A B) L
  compare₁ : TraceComparison (blockSpace C b.val) (PartI.area C (ballOf C a))
    (PartI.area (firstTuple C a b A) (ballOf C b)) (unchangedSpace C a b ξ) L
  compare₂ : TraceComparison (blockSpace C a.val) (PartI.area C (ballOf C b))
    (PartI.area (secondTuple C a b B) (ballOf C a)) (unchangedSpace C a b ξ) L

theorem ExactBound.mono {C : Refs k} {a b : MaxBlock C} {D : Refs k} {p q : ℝ}
    (h : ExactBound C a b D p) (hpq : p ≤ q) : ExactBound C a b D q := by
  intro g hg
  obtain ⟨r,hr,he⟩ := h g hg
  exact ⟨r,hr,he.trans (mul_le_mul_of_nonneg_right hpq (Real.sqrt_nonneg _))⟩

theorem TraceComparison.mono {n : ℕ} {E : Submodule ℝ (Space n)} {μ ν : Area n}
    {W : Submodule ℝ (Fn n)} {p q : ℝ} (h : TraceComparison E μ ν W p) (hpq : p ≤ q) :
    TraceComparison E μ ν W q := by
  intro w hw
  obtain ⟨s,hs,hh⟩ := h w hw
  exact ⟨s,hs,hh.trans (mul_le_mul_of_nonneg_right hpq (absIntegral_nonneg _ _))⟩

theorem SampleGeometry.bounded {C : Refs k} {a b : MaxBlock C}
    {ξ : Unchanged a b → Area (k+2)} {A : LocalBody C a} {B : LocalBody C b}
    (H : SampleGeometry C a b ξ A B) (hc : Critical C) (hab : a ≠ b)
    (h₁ : Critical (firstTuple C a b A) ∧ Stable (firstTuple C a b A))
    (h₂ : Critical (secondTuple C a b B) ∧ Stable (secondTuple C a b B))
    (h₃ : Critical (bothTuple C a b A B) ∧ Stable (bothTuple C a b A B)) :
    ∃ l : ℕ, SampleBound C a b ξ A B l := by
  obtain ⟨p,hp,pb⟩ := exactBound_of_stable (some A) none h₁.1 (testSum_positive hc a b hab _ _) h₁.2
  obtain ⟨q,hq,qb⟩ := exactBound_of_stable none (some B) h₂.1 (testSum_positive hc a b hab _ _) h₂.2
  obtain ⟨r,hr,rb⟩ := exactBound_of_stable (some A) (some B) h₃.1 (testSum_positive hc a b hab _ _) h₃.2
  obtain ⟨s,hs,sb⟩ := H.comparison₁.compare
  obtain ⟨t,ht,tb⟩ := H.comparison₂.compare
  obtain ⟨l,hl⟩ := exists_nat_ge (p+q+r+s+t)
  exact ⟨l,pb.mono (by linarith),qb.mono (by linarith),rb.mono (by linarith),
    sb.mono (by linarith),tb.mono (by linarith)⟩

theorem SampleGeometry.glue {C : Refs k} {a b : MaxBlock C}
    {ξ : Unchanged a b → Area (k+2)} {A : LocalBody C a} {B : LocalBody C b}
    (H : SampleGeometry C a b ξ A B) {L : ℝ} (hL : 0 ≤ L) (S : SampleBound C a b ξ A B L)
    {g : Virtual (k+2)} (hg : Common C a b g) {d : ℝ}
    (h₁ : Energy (firstTuple C a b A) g ≤ d) (h₂ : Energy (secondTuple C a b B) g ≤ d)
    (h₃ : Energy (bothTuple C a b A B) g ≤ d) :
    ∃ w ∈ unchangedSpace C a b ξ, absIntegral (PartI.area C (testSum C a b)) (virtualTrace _ g-w) ≤
      (4*(1+L+L)*L)*Real.sqrt d := by
  obtain ⟨r,hr,he⟩ := S.first g hg
  obtain ⟨t,ht,hf⟩ := S.second g hg
  obtain ⟨s,hs,hh⟩ := S.both g hg
  obtain ⟨x⟩ := H.first.correction hg hr (he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) hL))
  obtain ⟨y⟩ := H.second.correction hg ht (hf.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) hL))
  obtain ⟨z⟩ := H.both.correction hg hs (hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃) hL))
  rw [H.edgeA₀] at x
  rw [H.edgeB₀] at y
  rw [H.edgeA₁,H.edgeB₁] at z
  have ha := H.first.spanA
  have hb := H.second.spanB
  rw [H.edgeA₀] at ha
  rw [H.edgeB₀] at hb
  obtain ⟨w,hw,hh⟩ := threeCornerGluing (virtualTrace _ g) (unchangedSpace C a b ξ) _ _ _ _ _ _
    hL hL (lin_mem_expressions _) ha H.second.spanA hb H.first.spanB S.compare₁ S.compare₂ x y z
  exact ⟨w,hw,by simpa only [testSum,area_add,mul_assoc] using hh⟩

end AFStability.Gluing
