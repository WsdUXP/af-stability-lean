import AFPart2.BlockPositivity
import AFPart2.Terminal
import AFPart2.InnerPolytope
import AFPart2.ReferenceSlots

/-! # Uniform denominators and scalar AF estimates in Section 5

A moving slot belongs to no maximal critical block. With its direction
already present once among the references, the two additional copies of its
inner polytope still satisfy the dimension test. -/

noncomputable section
namespace AFPart2.Geometry
open Stages
variable {k n : ℕ}

/-- The extra dimension needed when the chosen slot is counted twice more.
This includes subsets already containing the index. -/
theorem dimensionTest_outside_self {C : Refs k} (hc : Critical C) {i : Fin k}
    (hi : ∀ a : MaxBlock C, i ∉ a.val) :
    DimensionTest C (direction (C i)) (direction (C i)) := by
  classical
  intro J
  have h0 : J.card ≤ Module.finrank ℝ (blockSpace C J) := by
    rcases J.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact (Nat.le_succ _).trans (hc J h)
  have hcard : J.card + 2 ≤ Module.finrank ℝ (blockSpace C (insert i J)) := by
    by_cases hij : i ∈ J
    · rw [Finset.insert_eq_of_mem hij]
      have hj := hc J ⟨i,hij⟩
      by_contra hbad
      have he : IsCriticalSet C J := ⟨⟨i,hij⟩,by omega⟩
      obtain ⟨a,ha⟩ := exists_maxBlock_over he
      exact hi a (ha hij)
    · simpa [Finset.card_insert_of_notMem hij, Nat.add_assoc] using
        hc (insert i J) (Finset.insert_nonempty i J)
  have hsub : blockSpace C (insert i J) ≤ blockSpace C J ⊔ direction (C i) := by
    apply iSup₂_le
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_sup_right
    · exact (le_iSup₂_of_le j hj le_rfl : direction (C j) ≤ blockSpace C J).trans le_sup_left
  have hr := hcard.trans (Submodule.finrank_mono hsub)
  exact ⟨h0, by omega, by omega, hr.trans (Submodule.finrank_mono le_sup_left)⟩

/-- Positivity is stable under replacing a slot by an inner polytope of
the same direction space, even when this polytope has empty ambient interior. -/
theorem mv_inner_slot_self_pos {C : Refs k} (P : Refs k) (hc : Critical C)
    (hp : ∀ i, direction (P i) = direction (C i))
    (crit : MixedVolumeDimensionCriterion k) {i : Fin k}
    (hi : ∀ a : MaxBlock C, i ∉ a.val) : 0 < mv P (P i) (P i) := by
  apply (crit _ _ _).2.mpr
  have hs (J : Finset (Fin k)) : blockSpace P J = blockSpace C J := by simp [blockSpace,hp]
  rw [hp i]
  intro J
  rw [hs J]
  exact dimensionTest_outside_self hc hi J

theorem dimensionTest_full_self {C : Refs k} (hc : Critical C) :
    DimensionTest C ⊤ ⊤ := by
  intro J
  have h0 : J.card ≤ Module.finrank ℝ (blockSpace C J) := by
    rcases J.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact (Nat.le_succ _).trans (hc J h)
  have hJ : J.card ≤ k := by simpa using J.card_le_univ
  have hd : Module.finrank ℝ (⊤ : Submodule ℝ (Space (k+2))) = k+2 := by simp [Space]
  have hle : (⊤ : Submodule ℝ (Space (k+2))) ≤ blockSpace C J ⊔ ⊤ := le_sup_right
  have hbound := Submodule.finrank_mono hle
  rw [hd] at hbound
  refine ⟨h0,by omega,by omega,?_⟩
  exact (show J.card + 2 ≤ Module.finrank ℝ ↥(blockSpace C J ⊔ ⊤) by omega).trans
    (Submodule.finrank_mono le_sup_left)

/-- A positive-radius Euclidean core, to use as the same minorant for all R_j. -/
def coreBall (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : Body n where
  carrier := Metric.closedBall 0 r
  convex' := convex_closedBall _ _
  isCompact' := isCompact_closedBall _ _
  nonempty' := ⟨0,Metric.mem_closedBall_self hr⟩

theorem direction_coreBall (r : ℝ) (hr : 0 < r) : direction (coreBall n r hr.le) = ⊤ := by
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  let t := r / ‖x‖
  have ht : t ≠ 0 := (div_pos hr hx').ne'
  have hz : t • x ∈ (coreBall n r hr.le).carrier := by
    change _ ∈ Metric.closedBall (0 : Space n) r
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_nonneg hr.le hx'.le)]
    exact (div_mul_cancel₀ r hx'.ne').le
  have z0 : (0 : Space n) ∈ (coreBall n r hr.le).carrier := Metric.mem_closedBall_self hr.le
  have hsub : t • x ∈ direction (coreBall n r hr.le) := Submodule.subset_span ⟨_,hz,_,z0,sub_zero _⟩
  simpa [smul_smul,ht] using (direction (coreBall n r hr.le)).smul_mem t⁻¹ hsub

theorem primitive_Q_of_body {D : Refs k} {T : Body (k+2)}
    (hp : AFPart2.primitiveNonpos (form D) (atom T)) : Stability.PrimitiveAF (Q D) (atom T) := by
  intro x hx
  have hn : (0:ℝ) < (k+2 : ℕ) := by positivity
  change ((k+2 : ℕ):ℝ) * form D x (atom T) = 0 at hx
  change ((k+2 : ℕ):ℝ) * form D x x ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos hn.le (hp x ((mul_eq_zero.mp hx).resolve_left hn.ne'))

/-- Lower and upper Q-bounds from one fixed positive minorant and one
common outer body. -/
theorem uniform_test_bounds (crit : MixedVolumeDimensionCriterion k) (laws : ReferenceSlotLaws k)
    (P : Refs k) (D : ℕ → Refs k) (K Z : Body (k+2)) (T X : ℕ → Body (k+2))
    (hpos : 0 < mv P K K) (hl : ∀ j i, P i ≤ D j i) (hK : ∀ j, K ≤ T j)
    (hu : ∀ j i, D j i ≤ Z) (hT : ∀ j, T j ≤ Z) (hX : ∀ j, X j ≤ Z) :
    ∃ d M : ℝ, 0 < d ∧ (∀ j, d ≤ Q (D j) (atom (T j)) (atom (T j))) ∧
      (∀ j, 0 ≤ Q (D j) (atom (X j)) (atom (T j))) ∧
      (∀ j, Q (D j) (atom (X j)) (atom (T j)) ≤ M) ∧
      (∀ j, 0 ≤ Q (D j) (atom (X j)) (atom (X j))) := by
  let n : ℝ := k+2
  have hn : 0 < n := by dsimp [n]; positivity
  refine ⟨n * mv P K K, n * mv (fun _ => Z) Z Z, mul_pos hn hpos, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa [n,Q] using mul_le_mul_of_nonneg_left (laws.mono (hl j) (hK j) (hK j)) hn.le
  · intro j
    simpa [n,Q] using mul_nonneg hn.le (crit (D j) (X j) (T j)).1
  · intro j
    simpa [n,Q] using mul_le_mul_of_nonneg_left (laws.mono (hu j) (hX j) (hT j)) hn.le
  · intro j
    simpa [n,Q] using mul_nonneg hn.le (crit (D j) (X j) (X j)).1

private theorem critical_inner {C P : Refs k} (hc : Critical C)
    (hp : ∀ i, direction (P i) = direction (C i)) : Critical P := by
  intro J hJ
  have h : blockSpace P J = blockSpace C J := by simp [blockSpace,hp]
  rw [h]
  exact hc J hJ

/-- Uniform scalar AF for any tests trapped between the preceding bodies. -/
theorem uniform_scalar_af (crit : MixedVolumeDimensionCriterion k) (laws : ReferenceSlotLaws k)
    (P : Refs k) (D : ℕ → Refs k) (K Z : Body (k+2)) (T X : ℕ → Body (k+2))
    (hpos : 0 < mv P K K) (hl : ∀ j i, P i ≤ D j i) (hK : ∀ j, K ≤ T j)
    (hu : ∀ j i, D j i ≤ Z) (hT : ∀ j, T j ≤ Z) (hX : ∀ j, X j ≤ Z)
    (hcrit : Critical P)
    (af : ∀ (C : Refs k), Critical C → ∀ T, 0 < mv C T T → AFPart2.primitiveNonpos (form C) (atom T)) :
    ∃ L ≥ (0:ℝ), ∀ j x, Q (D j) x (atom (X j)) ^ 2 ≤ L *
      (Q (D j) x (atom (T j)) ^ 2 + |Q (D j) x x|) := by
  obtain ⟨d,M,hd,htt,hxt,hm,hxx⟩ := uniform_test_bounds crit laws P D K Z T X hpos hl hK hu hT hX
  apply Stages.uniform_af_squared D _ _ hd htt hxt hm hxx
  intro j
  have hc : Critical (D j) := critical_of_blockDimensions_le hcrit (fun J =>
    Submodule.finrank_mono (iSup₂_mono (fun i _ => direction_mono (hl j i))))
  exact primitive_Q_of_body (af (D j) hc (T j) (hpos.trans_le (laws.mono (hl j) (hK j) (hK j))))

/-- The three scalar inequalities of `Stages.Step` share one constant ≥ 2.
The only lower bounds on bodies are the fixed inner tuple P, the inner
polytope P_i in the moving body, and the true core ball in R_j. -/
theorem stage_three_af {C : Refs k} (hc : Critical C) (P : Refs k)
    (hp : ∀ i, direction (P i) = direction (C i)) (i : Fin k)
    (hi : ∀ a : MaxBlock C, i ∉ a.val)
    (crit : MixedVolumeDimensionCriterion k) (laws : ReferenceSlotLaws k)
    (old new : ℕ → Refs k) (R A : ℕ → Body (k+2)) (Z : Body (k+2))
    (r : ℝ) (hr : 0 < r) (core : ∀ j, Metric.closedBall (0 : Space (k+2)) r ⊆ (R j).carrier)
    (lowOld : ∀ j l, P l ≤ old j l) (lowNew : ∀ j l, P l ≤ new j l)
    (highOld : ∀ j l, old j l ≤ Z) (highNew : ∀ j l, new j l ≤ Z)
    (lowA : ∀ j, P i ≤ A j) (highA : ∀ j, A j ≤ Z) (highR : ∀ j, R j ≤ Z)
    (af : ∀ (D : Refs k), Critical D → ∀ T, 0 < mv D T T → AFPart2.primitiveNonpos (form D) (atom T)) :
    ∃ L : ℝ, 2 ≤ L ∧
      (∀ j x, Q (new j) x (atom (P i))^2 ≤ L*(Q (new j) x (atom (R j))^2 + |Q (new j) x x|)) ∧
      (∀ j x, Q (old j) x (atom (R j))^2 ≤ L*(Q (old j) x (atom (A j))^2 + |Q (old j) x x|)) ∧
      (∀ j x, Q (new j) x (atom (R j))^2 ≤ L*(Q (new j) x (atom (P i))^2 + |Q (new j) x x|)) := by
  have hP := mv_inner_slot_self_pos P hc hp crit hi
  let B := coreBall (k+2) r hr.le
  have hs (J : Finset (Fin k)) : blockSpace P J = blockSpace C J := by simp [blockSpace,hp]
  have hB : 0 < mv P B B := by
    apply (crit _ _ _).2.mpr
    change DimensionTest P (direction (coreBall _ r hr.le)) (direction (coreBall _ r hr.le))
    rw [direction_coreBall r hr]
    exact dimensionTest_full_self (fun J hj => by rw [hs J]; exact hc J hj)
  have hPZ : P i ≤ Z := (lowOld 0 i).trans (highOld 0 i)
  obtain ⟨L₁,h₁,b₁⟩ := uniform_scalar_af crit laws P new B Z R (fun _ => P i) hB
    lowNew core highNew highR (fun _ => hPZ) (critical_inner hc hp) af
  obtain ⟨L₂,h₂,b₂⟩ := uniform_scalar_af crit laws P old (P i) Z A R hP
    lowOld lowA highOld highA highR (critical_inner hc hp) af
  obtain ⟨L₃,h₃,b₃⟩ := uniform_scalar_af crit laws P new (P i) Z (fun _ => P i) R hP
    lowNew (fun _ => le_rfl) highNew (fun _ => hPZ) highR (critical_inner hc hp) af
  let L := 2 + L₁ + L₂ + L₃
  have hbig {c v t : ℝ} (h : v ≤ c*t) (h' : c ≤ L) (ht : 0 ≤ t) : v ≤ L*t :=
    h.trans (mul_le_mul_of_nonneg_right h' ht)
  refine ⟨L,by dsimp [L]; linarith,?_,?_,?_⟩
  · intro j x
    exact hbig (b₁ j x) (by dsimp [L]; linarith) (by positivity)
  · intro j x
    exact hbig (b₂ j x) (by dsimp [L]; linarith) (by positivity)
  · intro j x
    exact hbig (b₃ j x) (by dsimp [L]; linarith) (by positivity)

/-- The volume and moment bounds for a stage, including the scalar estimate
needed to orthogonalize against the Euclidean ball at the terminal stage. -/
theorem stage_ball_bounds {C : Refs k} (hc : Critical C) (P : Refs k)
    (hp : ∀ i, direction (P i) = direction (C i))
    (crit : MixedVolumeDimensionCriterion k) (laws : ReferenceSlotLaws k)
    (D : ℕ → Refs k) (R : ℕ → Body (k+2)) (Z : Body (k+2))
    (r : ℝ) (hr : 0 < r) (core : ∀ j, Metric.closedBall (0 : Space (k+2)) r ⊆ (R j).carrier)
    (low : ∀ j l, P l ≤ D j l) (high : ∀ j l, D j l ≤ Z)
    (highR : ∀ j, R j ≤ Z) (highB : ball _ ≤ Z)
    (af : ∀ (D : Refs k), Critical D → ∀ T, 0 < mv D T T → AFPart2.primitiveNonpos (form D) (atom T)) :
    ∃ d dR M L : ℝ, 0 < d ∧ 0 < dR ∧ 0 ≤ M ∧ 0 ≤ L ∧
      (∀ j, d ≤ Q (D j) (atom (ball _)) (atom (ball _))) ∧
      (∀ j, dR ≤ Q (D j) (atom (R j)) (atom (R j))) ∧
      (∀ j, Q (D j) (atom (R j)) (atom (R j)) ≤ M) ∧
      (∀ j, Q (D j) (atom (ball _)) (atom (R j)) ≤ M) ∧
      (∀ j x, Q (D j) x (atom (ball _))^2 ≤ L*(Q (D j) x (atom (R j))^2 + |Q (D j) x x|)) := by
  have hP : Critical P := critical_inner hc hp
  let B := coreBall (k+2) r hr.le
  have hBB : 0 < mv P (ball _) (ball _) := by
    apply (crit _ _ _).2.mpr
    rw [direction_ball]
    exact dimensionTest_full_self hP
  have hrr : 0 < mv P B B := by
    apply (crit _ _ _).2.mpr
    change DimensionTest P (direction (coreBall _ r hr.le)) (direction (coreBall _ r hr.le))
    rw [direction_coreBall r hr]
    exact dimensionTest_full_self hP
  obtain ⟨d,M₁,hd,hbb,_,_,_⟩ := uniform_test_bounds crit laws P D (ball _) Z (fun _ => ball _) R hBB
    low (fun _ => le_rfl) high (fun _ => highB) highR
  obtain ⟨dR,M₂,hdR,hRR,hnM,hR,_⟩ := uniform_test_bounds crit laws P D B Z R R hrr
    low core high highR highR
  obtain ⟨_,M₃,_,_,_,hm,_⟩ := uniform_test_bounds crit laws P D B Z R (fun _ => ball _) hrr
    low core high highR (fun _ => highB)
  obtain ⟨L,hL,haf⟩ := uniform_scalar_af crit laws P D B Z R (fun _ => ball _) hrr
    low core high highR (fun _ => highB) hP af
  refine ⟨d,dR,max M₂ M₃,L,hd,hdR,((hnM 0).trans (hR 0)).trans (le_max_left _ _),hL,hbb,hRR,
    fun j => (hR j).trans (le_max_left _ _),fun j => (hm j).trans (le_max_right _ _),haf⟩

end AFPart2.Geometry
