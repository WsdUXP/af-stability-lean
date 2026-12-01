import AFPart2.ApproximateOriginal
import AFPart2.CommonFan
import AFPart2.InnerPolytope
import AFPart2.Blocks
import AFPart2.Manuscript
import AFPart2.HausdorffError

/-! Actual intermediate collections of Section 5. Only the nonpolytopal
indices are enumerated. The first collection is independent of j; the last
one approximates the original tuple in the Hausdorff metric. -/
noncomputable section
open Set
open scoped BigOperators Pointwise
namespace AFPart2.Geometry
variable {k : ℕ}

abbrev Nonpoly (C : Refs k) := {i : Fin k // ¬ isPoly (C i)}
noncomputable instance (C : Refs k) : Fintype (Nonpoly C) := Fintype.ofFinite _

/-- Initial fixed polytopes and increasingly fine inscribed polytopes. -/
structure InnerFamily (C : Refs k) (ε : ℕ → ℝ) where
  P : Refs k
  D : ℕ → Refs k
  polyP : ∀ i, isPoly (P i)
  polyD : ∀ j i, isPoly (D j i)
  zero : ∀ i, ¬ isPoly (C i) → (0 : Space (k+2)) ∈ (P i).carrier
  inner : ∀ j i, P i ≤ D j i
  outer : ∀ j i, D j i ≤ C i
  dir : ∀ i, direction (P i) = direction (C i)
  fixed : ∀ i, isPoly (C i) → P i = C i
  close : ∀ j i, dist (D j i) (C i) ≤ ε j

theorem innerFamily_exists (C : Refs k)
    (h0 : ∀ i, ¬ isPoly (C i) → (0 : Space (k+2)) ∈ (C i).carrier) {ε : ℕ → ℝ}
    (he : ∀ j, 0 < ε j) : Nonempty (InnerFamily C ε) := by
  classical
  have chooseInner (i : Fin k) : ∃ (P : Body (k+2)) (D : ℕ → Body (k+2)),
      isPoly P ∧ (∀ j, isPoly (D j)) ∧ (¬ isPoly (C i) → (0 : Space (k+2)) ∈ P.carrier) ∧
      (∀ j, P ≤ D j) ∧ (∀ j, D j ≤ C i) ∧ direction P = direction (C i) ∧
      (isPoly (C i) → P = C i) ∧ ∀ j, dist (D j) (C i) ≤ ε j := by
    by_cases hp : isPoly (C i)
    · exact ⟨C i,fun _ ↦ C i,hp,fun _ ↦ hp,fun hn ↦ (hn hp).elim,fun _ ↦ le_rfl,fun _ ↦ le_rfl,
        rfl,fun _ ↦ rfl,fun j ↦ by simpa using (he j).le⟩
    · obtain ⟨P,hP,hz,_,hd,hA⟩ := innerPolytopeApproximation (C i) (h0 i hp)
      choose D hD hPD hDK _ hcl using fun j ↦ hA (ε j) (he j)
      exact ⟨P,D,hP,hD,fun _ ↦ hz,hPD,hDK,hd,fun h ↦ (hp h).elim,hcl⟩
  choose P D hp hd hz hPD hDK hdir hfixed hclose using chooseInner
  exact ⟨⟨P,fun j i ↦ D i j,hp,fun j i ↦ hd i j,hz,fun j i ↦ hPD i j,
    fun j i ↦ hDK i j,hdir,hfixed,fun j i ↦ hclose i j⟩⟩

/-- One common simple polytope at each precision, with uniform radii and
all inner polytopes as summands of its Minkowski sum. -/
structure CommonPolytopes {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) where
  R : ℕ → Body (k+2)
  ρ : ℝ
  M : ℝ
  positive : 0 < ρ
  nonneg : 0 ≤ M
  simpleR : ∀ j, simple (R j)
  core : ∀ j, Metric.closedBall (0 : Space (k+2)) ρ ⊆ (R j).carrier
  bounded : ∀ j x, x ∈ (R j).carrier → ‖x‖ ≤ M
  anchorSummand : ∀ j i, Summand (H.P i) (R j) ∧ refines (R j) (H.P i)
  innerSummand : ∀ j i, Summand (H.D j i) (R j) ∧ refines (R j) (H.D j i)

/-- Use a single finite family containing BOTH lists of polytopes, so the
circumradius remains uniform even though their vertex counts may grow. -/
theorem commonPolytopes_exists {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε)
    (anchor : Body (k+2)) {ρ A U : ℝ} (hρ : 0 < ρ) (ha : isPoly anchor)
    (hin : Metric.closedBall (0 : Space (k+2)) ρ ⊆ anchor.carrier)
    (hout : ∀ x ∈ anchor.carrier, ‖x‖ ≤ A) (box : ∀ i x, x ∈ (C i).carrier → ‖x‖ ≤ U)
    (regular : ∀ W : Body (k+2), isPoly W → ∃ Q : Body (k+2), simple Q ∧
      (0 : Space (k+2)) ∈ Q.carrier ∧ refines Q W)
    (simple_fan : ∀ K L : Body (k+2), isPoly K → simple L → refines K L → refines L K → simple K) :
    Nonempty (CommonPolytopes H) := by
  classical
  let F (j : ℕ) : Bool × Fin k → Body (k+2) := fun z ↦ if z.1 then H.D j z.2 else H.P z.2
  have hp j (z : Bool × Fin k) : isPoly (F j z) := by
    rcases z with ⟨b,i⟩; cases b <;> simp [F,H.polyD,H.polyP]
  have hb j (z : Bool × Fin k) (x) (hx : x ∈ (F j z).carrier) : ‖x‖ ≤ U := by
    rcases z with ⟨b,i⟩; cases b
    · exact box i x (H.outer j i (H.inner j i hx))
    · exact box i x (H.outer j i hx)
  choose x hx using fun j z ↦ (F j z).nonempty
  let shift j z := pointBody (-(x j z))
  let F' j z := F j z + shift j z
  have hpoint j z : isPoly (shift j z) := by
    refine ⟨{-(x j z)},?_⟩
    simp [shift,pointBody]
  have hz j z : (0 : Space (k+2)) ∈ (F' j z).carrier :=
    ⟨x j z,hx j z,-x j z,rfl,add_neg_cancel _⟩
  have hb' j z y (hy : y ∈ (F' j z).carrier) : ‖y‖ ≤ U + U := by
    obtain ⟨p,hp,q,hq,rfl⟩ := hy
    have heq : q = -x j z := hq
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hb _ _ _ hp) (by simpa using hb j z _ (hx j z)))
  choose R hs hc hM hfac using fun j ↦
    commonSimpleFan (F' j) anchor (fun _ ↦ U+U) ρ A ha hin hout
      (fun z ↦ poly_add (hp j z) (hpoint j z)) (hz j) (hb' j) regular simple_fan
  have hM₀ := hM 0 0 (hc 0 (Metric.mem_closedBall_self hρ.le))
  have original j z : Summand (F j z) (R j) ∧ refines (R j) (F j z) := by
    obtain ⟨L,hL⟩ := (hfac j z).1
    have h : R j = F j z + (shift j z + L) := hL.trans (add_assoc _ _ _)
    exact ⟨⟨_,h⟩,h ▸ sum_refines_left _ _⟩
  exact ⟨⟨R,ρ,_,hρ,by simpa using hM₀,hs,hc,hM,
    fun j i ↦ original j (false,i),fun j i ↦ original j (true,i)⟩⟩

/-- Stage m contains precisely the first m smooth inner approximations,
ordered by a fixed enumeration of the nonpolytopal slots. -/
def intermediate {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε)
    (G : CommonPolytopes H) (m j : ℕ) : Refs k := by
  classical
  exact fun i ↦ if h : isPoly (C i) then C i else
    if ((Fintype.equivFin (Nonpoly C)) ⟨i,h⟩).val < m then H.D j i + ε j • G.R j else H.P i

theorem intermediate_poly {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) (G : CommonPolytopes H)
    (m j : ℕ) (i : Fin k) : isPoly (intermediate H G m j i) := by
  classical
  unfold intermediate
  split_ifs with hp h
  · exact hp
  · exact poly_add (H.polyD j i) (poly_smul (G.simpleR j).1 _)
  · exact H.polyP i

theorem intermediate_zero {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) (G : CommonPolytopes H)
    (j : ℕ) : intermediate H G 0 j = H.P := by
  classical
  funext i
  by_cases h : isPoly (C i)
  · simp [intermediate,h,H.fixed i h]
  · simp [intermediate,h]

theorem intermediate_fixed {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) (G : CommonPolytopes H)
    (hp : allBlocksPoly C) (m j : ℕ) (a : MaxBlock C) (i : Fin k) (hi : i ∈ a.val) :
    intermediate H G m j i = C i := by classical exact dif_pos (hp a i hi)

theorem intermediate_direction {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) (G : CommonPolytopes H)
    (m j : ℕ) (i : Fin k) : direction (C i) ≤ direction (intermediate H G m j i) := by
  classical
  unfold intermediate
  split_ifs with h h'
  · exact le_rfl
  · rw [← H.dir i]
    apply direction_mono
    intro x hx
    have hz : (0 : Space (k+2)) ∈ (G.R j).carrier :=
      G.core j (Metric.mem_closedBall_self G.positive.le)
    exact ⟨x,H.inner j i hx,(ε j) • 0, ⟨0,hz,rfl⟩, by simp⟩
  · exact (H.dir i).ge

theorem intermediate_blocks {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) (G : CommonPolytopes H)
    (hc : Critical C) (hp : allBlocksPoly C) (m j : ℕ) :
    Critical (intermediate H G m j) ∧ sameBlocks C (intermediate H G m j) := by
  have ht := maximalBlocks_preserved hc (intermediate_direction H G m j)
    (fun a i hi ↦ congrArg direction (intermediate_fixed H G hp m j a i hi))
  exact ⟨ht.1, fun a ↦ (ht.2 a.val).mp ⟨a,rfl⟩, fun b ↦ (ht.2 b.val).mpr ⟨b,rfl⟩,
    fun a i hi ↦ (intermediate_fixed H G hp m j a i hi).symm⟩

theorem intermediate_final_close {C : Refs k} {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j)
    (H : InnerFamily C ε) (G : CommonPolytopes H) (j : ℕ) (i : Fin k) :
    dist (intermediate H G (Fintype.card (Nonpoly C)) j i) (C i) ≤ (G.M+1)*ε j := by
  classical
  by_cases h : isPoly (C i)
  · simp only [intermediate,dif_pos h,dist_self]
    exact mul_nonneg (by linarith [G.nonneg]) (he j).le
  · have hlt := ((Fintype.equivFin (Nonpoly C)) ⟨i,h⟩).isLt
    simp only [intermediate,dif_neg h,if_pos hlt]
    exact regularized_inner_dist_le _ _ _ (he j).le G.nonneg
      (G.core j (Metric.mem_closedBall_self G.positive.le)) (G.bounded j) (H.close j i)

/-- The step at m replaces one nonpolytopal index and leaves every other
slot unchanged. The replaced slot lies outside all old maximal blocks. -/
theorem intermediate_step {C : Refs k} {ε : ℕ → ℝ} (H : InnerFamily C ε) (G : CommonPolytopes H)
    (hp : allBlocksPoly C) (m : ℕ) (hm : m < Fintype.card (Nonpoly C)) :
    ∃ i : Fin k, ¬ isPoly (C i) ∧ (∀ a : MaxBlock C, i ∉ a.val) ∧
      (∀ j, intermediate H G m j i = H.P i) ∧
      ∀ j, intermediate H G (m+1) j =
        Function.update (intermediate H G m j) i (H.D j i + ε j • G.R j) := by
  classical
  let e := Fintype.equivFin (Nonpoly C)
  let s : Fin (Fintype.card (Nonpoly C)) := ⟨m,hm⟩
  let b := e.symm s
  have he : (e b).val = m := congrArg Fin.val (e.apply_symm_apply s)
  refine ⟨b.val, b.property, fun a h ↦ b.property (hp a b.val h), ?_, ?_⟩
  · intro j
    simp only [intermediate,dif_neg b.property]
    rw [show ((Fintype.equivFin (Nonpoly C)) ⟨b.val,b.property⟩).val = m from he]
    simp
  · intro j
    funext i
    by_cases hi : i = b.val
    · subst i
      rw [Function.update_self]
      simp only [intermediate,dif_neg b.property]
      rw [show ((Fintype.equivFin (Nonpoly C)) ⟨b.val,b.property⟩).val = m from he]
      simp
    · rw [Function.update_of_ne hi]
      by_cases h : isPoly (C i)
      · simp [intermediate,h]
      · let t : Nonpoly C := ⟨i,h⟩
        have hne : (e t).val ≠ m := by
          intro hh
          exact hi (congrArg Subtype.val (e.injective (Fin.ext (hh.trans he.symm))))
        have hlt : (e t).val < m + 1 ↔ (e t).val < m := by omega
        simp only [intermediate,dif_neg h]
        change (if (e t).val < m+1 then _ else _) = (if (e t).val < m then _ else _)
        simp only [hlt]

/-- One fixed Euclidean ball contains the original family, every smoothed
intermediate family, every auxiliary polytope and the unit ball. -/
theorem intermediate_bounded {C : Refs k} {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j)
    (hu : ∀ j, ε j ≤ 1) (H : InnerFamily C ε) (G : CommonPolytopes H)
    {U : ℝ} (hU : 0 ≤ U) (box : ∀ i x, x ∈ (C i).carrier → ‖x‖ ≤ U) :
    ∃ Z : Body (k+2), (∀ i, C i ≤ Z) ∧ (∀ j, G.R j ≤ Z) ∧ ball _ ≤ Z ∧
      ∀ m j i, intermediate H G m j i ≤ Z := by
  let b := U + G.M + 1
  have hb : 0 ≤ b := by dsimp [b]; linarith [G.nonneg]
  let Z : Body (k+2) := ⟨Metric.closedBall 0 b, convex_closedBall _ _,
    isCompact_closedBall _ _, ⟨0,Metric.mem_closedBall_self hb⟩⟩
  have inZ {x : Space (k+2)} (h : ‖x‖ ≤ b) : x ∈ Z.carrier := by
    exact Metric.mem_closedBall.mpr (by simpa using h)
  have hC i : C i ≤ Z := by
    intro x hx
    apply inZ
    dsimp [b]
    linarith [box i x hx,G.nonneg]
  refine ⟨Z,hC,?_,?_,?_⟩
  · intro j x hx
    apply inZ
    dsimp [b]
    linarith [G.bounded j x hx]
  · intro x hx
    apply inZ
    have hn : ‖x‖ ≤ 1 := by
      change x ∈ Metric.closedBall (0 : Space (k+2)) 1 at hx
      simpa using Metric.mem_closedBall.mp hx
    dsimp [b]
    linarith [G.nonneg]
  · classical
    intro m j i
    unfold intermediate
    split_ifs with hp h
    · exact hC i
    · rintro x ⟨y,hy,z,⟨t,ht,rfl⟩,rfl⟩
      apply inZ
      have hsize := G.bounded j t ht
      have hh := mul_le_mul_of_nonneg_right (hu j) (norm_nonneg t)
      have hy' := box i y (H.outer j i hy)
      have hz := norm_add_le y (ε j • t)
      rw [norm_smul,Real.norm_of_nonneg (he j).le] at hz
      dsimp [b]
      linarith
    · exact (H.inner j i).trans ((H.outer j i).trans (hC i))

/-- The remaining fan and face data can be supplied on the explicit
intermediate collections. This constructs the exact input to the checked
fixed-function approximation proposition. -/
theorem originalStages_of_intermediate {C : Refs k} (hp : allBlocksPoly C) {ε : ℕ → ℝ}
    (he : ∀ j, 0 < ε j) (hu : ∀ j, ε j ≤ 1) (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (H : InnerFamily C ε) (G : CommonPolytopes H) {U : ℝ} (hU : 0 ≤ U)
    (box : ∀ i x, x ∈ (C i).carrier → ‖x‖ ≤ U)
    (F : Stages.Fan k) (reference : ∀ j, F.R j = G.R j) (S : ℕ → Stages.Stage F)
    (ident : ∀ m j, (S m).refs j = intermediate H G m j)
    (base : Stages.Terminal C (S 0))
    (step : ∀ m, m < Fintype.card (Nonpoly C) → Stages.Step (S m) (S (m+1)) ε) :
    Nonempty (OriginalStages C) := by
  obtain ⟨Z,hC,hR,hB,hD⟩ := intermediate_bounded he hu H G hU box
  let depth := Fintype.card (Nonpoly C)
  refine ⟨⟨F,S,depth,ε,he,hu,hε,base,step,?_,?_,?_,Z,hC,?_,?_,hB,G.M+1,?_,?_⟩⟩
  · intro j i
    rw [ident]
    exact intermediate_poly H G _ _ _
  · intro m _ j i
    rw [ident]
    exact intermediate_direction H G _ _ _
  · intro m _ j a i hi
    rw [ident]
    exact (intermediate_fixed H G hp _ _ _ _ hi).symm
  · intro j i
    rw [ident]
    exact hD _ _ _
  · intro j
    rw [reference]
    exact hR _
  · linarith [G.nonneg]
  · intro j i
    rw [ident]
    exact intermediate_final_close he H G j i

end AFPart2.Geometry
