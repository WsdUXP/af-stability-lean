import AFStability.PatchGeometry

/-! Equality Corollary 7.7 and the polytopal part of stability Proposition 1.9.
The changed indices need only admit the specified common fan. -/
noncomputable section
namespace AFStability.Quantitative
open AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages
variable {k : ℕ}

def partialTuple (P C : Refs k) (m : ℕ) : Refs k :=
  fun i => if i.val < m then C i else P i

def Enlarges (P C : Refs k) : Prop :=
  (∀ i, P i ≤ C i) ∧ (∀ a : MaxBlock P, ∀ i ∈ a.val, C i = P i)

def LowerFloor (P : Refs k) (d : ℝ) : Prop :=
  d ≤ Q P (atom (ball _)) (atom (ball _)) ∧ ∀ i : Fin k, (∀ a : MaxBlock P, i ∉ a.val) →
    d ≤ Q P (atom (P i)) (atom (P i))

theorem lowerFloor_exists (P : Refs k) (hc : Critical P) : ∃ d > 0, LowerFloor P d := by
  let bb := Q P (atom (ball _)) (atom (ball _))
  have hn : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
  have hb : 0 < bb := mul_pos hn (by simpa using PartI.ball_positive P hc)
  let pos i := Q P (atom (P i)) (atom (P i))
  have hpos i (h : ∀ a : MaxBlock P, i ∉ a.val) : 0 < pos i :=
    mul_pos hn (by simpa using (PartI.dimension_criterion k P _ _).2.mpr (dimensionTest_outside_self hc h))
  have finite : ∀ s : Finset (Fin k), ∃ d > 0, d ≤ bb ∧ ∀ i ∈ s,
      (∀ a : MaxBlock P, i ∉ a.val) → d ≤ pos i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨bb,hb,le_rfl,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨d,hd,hb',hs⟩ := ih
      by_cases h : ∀ a : MaxBlock P, i ∉ a.val
      · refine ⟨min d (pos i),lt_min hd (hpos i h),(min_le_left _ _).trans hb',?_⟩
        intro j hj hj'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs _ hj hj')
      · refine ⟨d,hd,hb',?_⟩
        intro j hj hj'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (h hj').elim
        · exact hs _ hj hj'
  obtain ⟨d,hd,hb',h⟩ := finite Finset.univ
  exact ⟨d,hd,hb',fun i => h i (Finset.mem_univ _)⟩

theorem blocks_of_enlarges {P C : Refs k} (hc : Critical P) (h : Enlarges P C) :
    Critical C ∧ sameBlocks P C := by
  obtain ⟨hC,hC'⟩ := maximalBlocks_preserved hc (fun i => direction_mono (h.1 i))
    (fun a i hi => congrArg direction (h.2 a i hi))
  exact ⟨hC,fun a => (hC' a.val).mp ⟨a,rfl⟩,fun a => (hC' a.val).mpr ⟨a,rfl⟩,
    fun a i hi => (h.2 a i hi).symm⟩

/-- An explicit factor for one changed slot, independent of all facet data. -/
def patchFactor (d U M : ℝ) :=
  1+patchError d U+comparisonConstant d U*(M+1)*Real.sqrt (patchEnergy d U)

theorem patch_constants_nonneg {d U M : ℝ} (hd : 0 < d) (hu : 0 ≤ U) (hm : 0 ≤ M) :
    0 ≤ patchEnergy d U ∧ 0 ≤ patchError d U ∧ 1 ≤ patchFactor d U M := by
  have hl : 0 ≤ comparisonConstant d U := div_nonneg (by positivity) (lt_min zero_lt_one hd).le
  have hh : 0 ≤ patchFinalCross d U := mul_nonneg hl (by linarith)
  have hs : 0 ≤ patchScale d U := by unfold patchScale; positivity
  have ha : 0 ≤ patchEnergy d U := by unfold patchEnergy; positivity
  have hb : 0 ≤ patchError d U := by unfold patchError; positivity
  have hp := mul_nonneg (mul_nonneg hl (by linarith : 0 ≤ M+1)) (Real.sqrt_nonneg (patchEnergy d U))
  exact ⟨ha,hb,by unfold patchFactor; linarith⟩

/-- Corollary 7.7. For each changed slot the common simplicial fan may be
specified by its simple reference polytope, with its facet halfspaces. The
stability estimate on the fixed base is the only incoming stability estimate. -/
theorem polytopal_replacements (P C : Refs k) (critical : Critical P) (cover : Enlarges P C)
    (center : centeredRefs P) {M d U : ℝ} (hm : 1 ≤ M) (hd : 0 < d) (floor : LowerFloor P d)
    (outside : ∀ i, C i ≤ M • ball _)
    (upper : Q (fun _ : Fin k => M • ball (k+2)) (atom (M • ball (k+2))) (atom (M • ball _)) ≤ U)
    (fans : ∀ i, C i ≠ P i → simple (C i) ∧ 0 ∈ interior (C i).carrier ∧
      Nonempty (FacetHalfspaces (C i)) ∧
      (∀ l, refines (C i) (P l)) ∧ (∀ l, refines (C i) (C l)))
    {K : ℝ} (hK : 0 ≤ K) (base : CorrectionBound P P K) :
    CorrectionBound P C ((patchFactor d U M)^k*(1+K)-1) := by
  let Z := M • ball (k+2)
  let S := partialTuple P C
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hU : 0 ≤ U := (show 0 ≤ Q (fun _ : Fin k => Z) (atom Z) (atom Z) from
    mul_nonneg (by positivity) (by simpa using PartI.nonnegative (fun _ : Fin k => Z) Z Z)).trans upper
  obtain ⟨hA,hE,hJ⟩ := patch_constants_nonneg hd hU hM.le
  have hBZ : ball (k+2) ≤ Z := by
    intro x hx
    refine ⟨M⁻¹ • x,?_,by simp [hM.ne']⟩
    change M⁻¹ • x ∈ Metric.closedBall (0 : Space (k+2)) 1
    change x ∈ Metric.closedBall (0 : Space (k+2)) 1 at hx
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hM.le)).trans (by simpa using inv_le_one_of_one_le₀ hm)
  have encl m : Enlarges P (S m) := by
    refine ⟨fun i => ?_,fun a i hi => ?_⟩
    · dsimp [S,partialTuple]; split <;> first | exact cover.1 i | exact le_rfl
    · simp [S,partialTuple,cover.2 a i hi]
  have bound m i : S m i ≤ Z := by
    dsimp [S,partialTuple]
    split <;> first | exact outside i | exact (cover.1 i).trans (outside i)
  have vol m : VolumeControl (S m) Z d U := by
    have h := geometricVolumeControl (S m) Z d (bound m)
    exact ⟨h.positive,fun X Y hX hY => (h.upper _ _ hX hY).trans upper,h.primitive⟩
  have s0 : S 0 = P := by funext i; simp [S,partialTuple]
  have sK : S k = C := by funext i; simp [S,partialTuple,i.isLt]
  rw [← sK]
  apply iterate_corrections P S k hJ hK (s0 ▸ base)
  intro m hmk K' hK' ih
  let i : Fin k := ⟨m,hmk⟩
  have hupdate : S (m+1) = Function.update (S m) i (C i) := by
    funext l
    by_cases h : l = i
    · subst l; simp [S,partialTuple,i]
    · have hne : l.val ≠ m := fun e => h (Fin.ext e)
      rw [Function.update_of_ne h]
      have hiff : l.val < m+1 ↔ l.val < m := by omega
      simp only [S,partialTuple,hiff]
  have oldi : S m i = P i := by simp [S,partialTuple,i]
  have hinactive : K' ≤ patchFactor d U M*(1+K')-1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hJ (by linarith : 0 ≤ 1+K')]
  by_cases he : C i = P i
  · have eq : S (m+1) = S m := by rw [hupdate,he,← oldi,Function.update_eq_self]
    rw [eq]
    exact ih.mono hinactive
  obtain ⟨hs,hcore,⟨hsps⟩,hfanP,hfanC⟩ := fans i he
  have comp l (_ : l ≠ i) : refines (C i) (S m l) := by
    dsimp [S,partialTuple]; split <;> first | exact hfanP _ | exact hfanC _
  obtain ⟨F,href,⟨forms⟩⟩ := patch_forms (S m) i (C i) hs hsps hcore comp
  rw [← hupdate,oldi] at forms
  have unch : ∀ a : MaxBlock P, i ∉ a.val := fun a hi => he (cover.2 a i hi)
  have rb t : d ≤ Q (S t) (atom (C i)) (atom (C i)) := lower_body (encl t).1 (cover.1 i) (floor.2 i unch)
  have bb t : d ≤ Q (S t) (atom (ball _)) (atom (ball _)) := lower_body (encl t).1 le_rfl floor.1
  have sw x : Q (S m) x (atom (C i)) = Q (S (m+1)) x (atom (P i)) := by
    rw [hupdate,← oldi]; exact Q_exchange_adjacent _ i (C i) x
  have step := patch_step (S (m+1)) (S m) (P i) forms (center i) (href ▸ cover.1 i)
    (fun x => href ▸ sw x) hd (vol _) (vol _) hBZ (href ▸ outside i)
    (href ▸ rb _) (href ▸ rb _) (bb _) (bb _) (PartI.locality _) (PartI.zero_eval _)
  have hblock := blocks_of_enlarges critical (encl (m+1))
  have kernel r (hr : exactExpression P (eval r)) := PartI.expression_kernel _ hblock.1 r
    (exactExpression_of_sameBlocks hblock.2 hr)
  have result := correction_step hd hM hK' hA (vol (m+1))
    (lower_body (encl (m+1)).1 le_rfl (floor.2 i unch))
    ((cover.1 i).trans (outside i)) hBZ (outside i) (fun x => (sw x).symm) kernel step ih
  apply result.mono
  have hl : 0 ≤ comparisonConstant d U := div_nonneg (by positivity) (lt_min zero_lt_one hd).le
  let A := Real.sqrt (patchEnergy d U)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hco : 0 ≤ patchError d U*K' := mul_nonneg hE hK'
  dsimp only [patchFactor]
  change patchError d U+comparisonConstant d U*(M*K'+1)*A ≤
    (1+patchError d U+comparisonConstant d U*(M+1)*A)*(1+K')-1
  nlinarith only [hco,hK',mul_nonneg (mul_nonneg hl hM.le) ha,mul_nonneg (mul_nonneg hl ha) hK']

end AFStability.Quantitative
