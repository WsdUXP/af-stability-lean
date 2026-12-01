import AFPart2.BodyAF
import AFPart2.Transfer

/-! # First-order error for a fixed virtual test in §5

Only monotonicity and the Minkowski expansion in a reference slot are
classical mixed-volume inputs. The Hausdorff inclusion, telescoping bound,
extension to signed tests and final stage energy estimate are proved here. -/

noncomputable section
namespace AFPart2.Geometry

variable {k n : ℕ}

/-- Hausdorff control on compact sets gives the precise Minkowski inclusion
needed for monotonicity of mixed volumes. -/
theorem body_le_add_ball {K L : Body n} {e : ℝ} (he : 0 < e) (hd : dist K L ≤ e) :
    K ≤ L + e • ball n := by
  intro x hx
  obtain ⟨y,hy,hy'⟩ := L.isCompact'.exists_infDist_eq_dist L.nonempty' x
  have hi := Metric.infDist_le_hausdorffDist_of_mem (show x ∈ (K : Set (Space n)) from hx)
    (ConvexBody.hausdorffEDist_ne_top (K := K) (L := L))
  rw [ConvexBody.hausdorffDist_coe] at hi
  change Metric.infDist x L.carrier ≤ dist K L at hi
  rw [hy'] at hi
  have hxy : ‖x-y‖ ≤ e := by simpa [dist_eq_norm] using hi.trans hd
  have hb : e⁻¹ • (x-y) ∈ (ball n).carrier := by
    change _ ∈ Metric.closedBall (0 : Space n) 1
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
    calc
      _ ≤ e⁻¹ * e := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr he.le)
      _ = _ := inv_mul_cancel₀ he.ne'
  exact ⟨y,hy,e • (e⁻¹ • (x-y)),⟨_,hb,rfl⟩,by simp [smul_smul,he.ne']⟩

/-- Regularizing an inner approximation by the bounded polytope `R` moves
it at most `ε*M` in Hausdorff distance. -/
theorem regularized_dist_le (D R : Body n) {e M : ℝ} (he : 0 ≤ e)
    (hM : 0 ≤ M) (hzero : (0 : Space n) ∈ R.carrier)
    (hR : ∀ r ∈ R.carrier, ‖r‖ ≤ M) : dist (D + e • R) D ≤ e*M := by
  rw [← ConvexBody.hausdorffDist_coe]
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg he hM)
  · rintro _ ⟨y,hy,_,⟨r,hr,rfl⟩,rfl⟩
    refine ⟨y,hy,?_⟩
    simpa [dist_eq_norm,norm_smul,Real.norm_of_nonneg he] using
      mul_le_mul_of_nonneg_left (hR r hr) he
  · intro y hy
    have hy' : y ∈ (D + e • R).carrier := ⟨y,hy,0,⟨0,hzero,smul_zero _⟩,add_zero _⟩
    exact ⟨y,hy',by simpa using mul_nonneg he hM⟩

theorem regularized_inner_dist_le (C D R : Body n) {e M : ℝ} (he : 0 ≤ e)
    (hM : 0 ≤ M) (hzero : (0 : Space n) ∈ R.carrier)
    (hR : ∀ r ∈ R.carrier, ‖r‖ ≤ M) (hd : dist D C ≤ e) :
    dist (D + e • R) C ≤ (M+1)*e := by
  calc
    _ ≤ dist (D+e•R) D + dist D C := dist_triangle _ _ _
    _ ≤ e*M + e := add_le_add (regularized_dist_le D R he hM hzero hR) hd
    _ = _ := by ring

/-- The standard properties needed in slots of reference bodies. -/
structure ReferenceSlotLaws (k : ℕ) : Prop where
  mono : ∀ {C D : Refs k} {X Y X' Y' : Body (k+2)}, (∀ i, C i ≤ D i) →
    X ≤ X' → Y ≤ Y' → mv C X Y ≤ mv D X' Y'
  expand : ∀ (C : Refs k) (i : Fin k) (Z X Y : Body (k+2)) {t : ℝ}, 0 < t →
    mv (Function.update C i (Z+t•ball _)) X Y =
      mv (Function.update C i Z) X Y + t * mv (Function.update C i (ball _)) X Y

private theorem one_slot (laws : ReferenceSlotLaws k) (A : Refs k) (i : Fin k)
    (X Y H K L : Body (k+2)) (hA : ∀ j, A j ≤ H) (hB : ball _ ≤ H)
    {e : ℝ} (he : 0 < e) (hd : dist K L ≤ e) :
    |mv (Function.update A i K) X Y - mv (Function.update A i L) X Y| ≤
      e * mv (fun _ => H) X Y := by
  classical
  have mono_update (Z W : Body (k+2)) (hw : Z ≤ W) :
      mv (Function.update A i Z) X Y ≤ mv (Function.update A i W) X Y := by
    apply laws.mono _ le_rfl le_rfl
    intro j
    by_cases h : j=i
    · subst j; simpa using hw
    · simp [Function.update_of_ne h]
  have ballBound : mv (Function.update A i (ball _)) X Y ≤ mv (fun _ => H) X Y := by
    apply laws.mono _ le_rfl le_rfl
    intro j
    by_cases h : j=i
    · subst j; simpa using hB
    · simpa [Function.update_of_ne h] using hA j
  have one (Z W : Body (k+2)) (h : dist Z W ≤ e) :
      mv (Function.update A i Z) X Y ≤ mv (Function.update A i W) X Y + e*mv (fun _ => H) X Y := by
    have hh := mono_update _ _ (body_le_add_ball he h)
    rw [laws.expand A i W X Y he] at hh
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ballBound he.le) _)
  exact abs_le.mpr ⟨by linarith [one L K (by simpa [dist_comm] using hd)], by linarith [one K L hd]⟩

/-- Explicit Lipschitz constant for changing all `k` reference bodies in a
bounded region; the two test bodies need no common radius bound here. -/
theorem reference_hausdorff_bound (laws : ReferenceSlotLaws k) (C D : Refs k)
    (X Y H : Body (k+2)) (hC : ∀ i, C i ≤ H) (hD : ∀ i, D i ≤ H) (hB : ball _ ≤ H)
    {e : ℝ} (he : 0 < e) (hd : ∀ i, dist (D i) (C i) ≤ e) :
    |mv D X Y - mv C X Y| ≤ k * (e * mv (fun _ => H) X Y) := by
  classical
  let mix (s : Finset (Fin k)) : Refs k := fun i => if i ∈ s then D i else C i
  have bound (s : Finset (Fin k)) :
      |mv (mix s) X Y - mv C X Y| ≤ s.card * (e*mv (fun _ => H) X Y) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have hA (j : Fin k) : mix s j ≤ H := by simp only [mix]; split <;> first | exact hD j | exact hC j
      have hu : Function.update (mix s) i (D i) = mix (insert i s) := by
        funext j
        by_cases h : j=i
        · subst j; simp [mix]
        · simp [mix,h,Function.update_of_ne]
      have hv : Function.update (mix s) i (C i) = mix s := by
        funext j
        by_cases h : j=i
        · subst j; simp [mix,hi]
        · simp [mix,h,Function.update_of_ne]
      have hh := one_slot laws (mix s) i X Y H (D i) (C i) hA hB he (hd i)
      rw [hu, hv] at hh
      have ht := abs_sub_le (mv (mix (insert i s)) X Y) (mv (mix s) X Y) (mv C X Y)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  simpa [mix] using bound Finset.univ

/-- Uniform first-order control, with an explicit nonnegative coefficient. -/
private def FirstOrder (e u : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, |u j| ≤ C * e j

private theorem firstOrder_linear {e : ℕ → ℝ} (l : ℕ → (Virtual n →ₗ[ℝ] ℝ))
    (h : ∀ X, FirstOrder e (fun j => l j (atom X))) (f : Virtual n) :
    FirstOrder e (fun j => l j f) := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha,hu⟩ := hx
    obtain ⟨b,hb,hv⟩ := hy
    exact ⟨a+b,add_nonneg ha hb, fun j => by
      simpa [map_add,add_mul] using (abs_add_le (l j x) (l j y)).trans (add_le_add (hu j) (hv j))⟩
  | single K t =>
    obtain ⟨c,hc,hb⟩ := h K
    have hs : Finsupp.single K t = t • atom K := by simp [atom]
    exact ⟨|t| * c, mul_nonneg (abs_nonneg _) hc, fun j => by
      simpa [hs,abs_mul,mul_assoc] using mul_le_mul_of_nonneg_left (hb j) (abs_nonneg t)⟩

/-- The two estimates at the start of the proof of approximate-original,
including a varying bounded second test and signed virtual bodies. -/
private theorem initial_energy_bounded (laws : ReferenceSlotLaws k) (C : Refs k) (D : ℕ → Refs k)
    (R : ℕ → Body (k+2)) (H : Body (k+2)) (e : ℕ → ℝ)
    (he : ∀ j, 0 < e j) (E : ℝ) (hE : 0 ≤ E) (he' : ∀ j, e j ≤ E)
    (hC : ∀ i, C i ≤ H) (hD : ∀ j i, D j i ≤ H) (hB : ball _ ≤ H)
    (hR : ∀ j, R j ≤ H) (hd : ∀ j i, dist (D j i) (C i) ≤ e j)
    (f : Virtual (k+2)) (hf : inRadical (form C) f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j,
      |form (D j) f (atom (R j))|^2 + |form (D j) f f| ≤ c * e j := by
  let d (j : ℕ) := form (D j) - form C
  have hb (X Y : Body (k+2)) : FirstOrder e (fun j => d j (atom X) (atom Y)) := by
    let q := mv (fun _ => H) X Y
    refine ⟨k * |q|, mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _), fun j => ?_⟩
    have h := reference_hausdorff_bound laws C (D j) X Y H hC (hD j) hB (he j) (hd j)
    have hu : q ≤ |q| := le_abs_self _
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (he j).le) (Nat.cast_nonneg k)
    simpa [d, q, mul_comm, mul_left_comm, mul_assoc] using h.trans hh
  have hf2 : FirstOrder e (fun j => d j f f) := by
    apply firstOrder_linear (fun j => (d j) f) _ f
    intro X
    exact firstOrder_linear (fun j => (d j).flip (atom X)) (fun Y => hb Y X) f
  have hc : FirstOrder e (fun j => d j f (atom (R j))) := by
    apply firstOrder_linear (fun j => (d j).flip (atom (R j))) _ f
    intro X
    let q := mv (fun _ => H) X H
    refine ⟨k * |q|, mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _), fun j => ?_⟩
    have h := reference_hausdorff_bound laws C (D j) X (R j) H hC (hD j) hB (he j) (hd j)
    have hu : mv (fun _ => H) X (R j) ≤ |q| :=
      (laws.mono (fun _ => le_rfl) le_rfl (hR j)).trans (le_abs_self q)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (he j).le) (Nat.cast_nonneg k)
    simpa [d, q, mul_comm, mul_left_comm, mul_assoc] using h.trans hh
  obtain ⟨c,hc,h₁⟩ := hc
  obtain ⟨b,hb,h₂⟩ := hf2
  refine ⟨c^2 * E+b, add_nonneg (mul_nonneg (sq_nonneg _) hE) hb, fun j => ?_⟩
  have h1 : |form (D j) f (atom (R j))| ≤ c*e j := by simpa [d,hf _] using h₁ j
  have h2 : |form (D j) f f| ≤ b*e j := by simpa [d,hf _] using h₂ j
  have ht : (e j)^2 ≤ E * e j := by nlinarith [mul_nonneg (he j).le (sub_nonneg.mpr (he' j))]
  have hs := mul_self_le_mul_self (abs_nonneg _) h1
  have hsq := mul_le_mul_of_nonneg_left ht (sq_nonneg c)
  nlinarith

theorem initial_energy_bound (laws : ReferenceSlotLaws k) (C : Refs k) (D : ℕ → Refs k)
    (R : ℕ → Body (k+2)) (H : Body (k+2)) (e : ℕ → ℝ)
    (he : ∀ j, 0 < e j) (he' : ∀ j, e j ≤ 1)
    (hC : ∀ i, C i ≤ H) (hD : ∀ j i, D j i ≤ H) (hB : ball _ ≤ H)
    (hR : ∀ j, R j ≤ H) (hd : ∀ j i, dist (D j i) (C i) ≤ e j)
    (f : Virtual (k+2)) (hf : inRadical (form C) f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j,
      |form (D j) f (atom (R j))|^2 + |form (D j) f f| ≤ c * e j :=
  initial_energy_bounded laws C D R H e he 1 zero_le_one he' hC hD hB hR hd f hf

/-- The initial energy with the distance bound `M ε_j` of the construction. -/
theorem initial_energy_bound_const (laws : ReferenceSlotLaws k) (C : Refs k) (D : ℕ → Refs k)
    (R : ℕ → Body (k+2)) (H : Body (k+2)) (e : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (he : ∀ j, 0 < e j) (he' : ∀ j, e j ≤ 1)
    (hC : ∀ i, C i ≤ H) (hD : ∀ j i, D j i ≤ H) (hB : ball _ ≤ H)
    (hR : ∀ j, R j ≤ H) (hd : ∀ j i, dist (D j i) (C i) ≤ M * e j)
    (f : Virtual (k+2)) (hf : inRadical (form C) f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j,
      |form (D j) f (atom (R j))|^2 + |form (D j) f f| ≤ c * e j := by
  have hp : 0 < M+1 := by linarith
  obtain ⟨c,hc,h⟩ := initial_energy_bounded laws C D R H (fun j => (M+1)*e j)
    (fun j => mul_pos hp (he j)) (M+1) hp.le (fun j => by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (he' j))])
    hC hD hB hR (fun j i => (hd j i).trans (by nlinarith [he j])) f hf
  exact ⟨c*(M+1),mul_nonneg hc hp.le,fun j => by simpa [mul_assoc] using h j⟩

end AFPart2.Geometry
