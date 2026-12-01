import AFStability.PolytopeGeometry

/-! From finite halfspaces to the extreme points of a bounded polyhedron. -/
noncomputable section
namespace AFStability
open AFPart2.Geometry Set
open scoped Pointwise
variable {n : ℕ}

/-- At an extreme point of a polyhedron the active inequalities span. A vector
annihilating the active inequalities admits two opposite short feasible steps. -/
theorem active_span_of_finite_halfspaces {ι : Type*} [Fintype ι] {Q : Set (Space n)}
    (a : ι → Space n) (b : ι → ℝ)
    (memQ : ∀ w, w ∈ Q ↔ ∀ i, inner ℝ (a i) w ≤ b i) {w : Space n}
    (hw : w ∈ Q.extremePoints ℝ) :
    Submodule.span ℝ (a '' {i | inner ℝ (a i) w = b i}) = ⊤ := by
  classical
  let W := Submodule.span ℝ (a '' {i | inner ℝ (a i) w = b i})
  apply (Submodule.orthogonal_eq_bot_iff (K:=W)).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro d hd
  have hb := (memQ w).mp (extremePoints_subset hw)
  let s (i : ι) := b i - inner ℝ (a i) w
  let v (i : ι) := inner ℝ (a i) d
  let q (i : ι) := |v i| / s i
  let A := 1 + ∑ i, q i
  have hs (i) : 0 ≤ s i := sub_nonneg.mpr (hb i)
  have hq (i) : 0 ≤ q i := div_nonneg (abs_nonneg _) (hs i)
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hq i))
  have small (i : ι) : A⁻¹ * |v i| ≤ s i := by
    by_cases hz : s i = 0
    · have hactive : inner ℝ (a i) w = b i := (sub_eq_zero.mp hz).symm
      have hd' := (W.mem_orthogonal d).mp hd (a i) (Submodule.subset_span ⟨i,hactive,rfl⟩)
      simp [v,hd',hz]
    · have hle : q i ≤ A := le_trans
        (Finset.single_le_sum (f:=q) (fun j _ => hq j) (Finset.mem_univ i)) (le_add_of_nonneg_left zero_le_one)
      have hn := (div_le_iff₀ (lt_of_le_of_ne (hs i) (Ne.symm hz))).mp hle
      simpa [← div_eq_inv_mul] using (div_le_iff₀ hA).mpr (by simpa [mul_comm] using hn)
  have feas (t : ℝ) (ht : |t| ≤ A⁻¹) : w + t • d ∈ Q := by
    apply (memQ _).mpr
    intro i
    rw [inner_add_right,real_inner_smul_right]
    have h := calc
      t * v i ≤ |t * v i| := le_abs_self _
      _ = |t| * |v i| := abs_mul _ _
      _ ≤ A⁻¹ * |v i| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ ≤ s i := small i
    change inner ℝ (a i) w + t * v i ≤ b i
    linarith only [show t * v i ≤ b i - inner ℝ (a i) w from h]
  have plus := feas A⁻¹ (by simp [abs_of_pos hA])
  have minus := feas (-A⁻¹) (by simp [abs_of_pos hA])
  have mid : w ∈ openSegment ℝ (w+A⁻¹•d) (w+(-A⁻¹)•d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have eq := (mem_extremePoints_iff_left.mp hw).2 _ plus _ minus mid
  exact (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left (inv_ne_zero hA.ne')

theorem eq_of_spanning_tests {A : Set (Space n)} (hA : Submodule.span ℝ A = ⊤)
    {w z : Space n} (h : ∀ a ∈ A, inner ℝ a w = inner ℝ a z) : w = z := by
  have hker : Submodule.span ℝ A ≤ (innerSL ℝ (w-z)).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro a ha
    change inner ℝ (w-z) a = 0
    rw [real_inner_comm,inner_sub_right,h a ha,sub_self]
  rw [hA] at hker
  apply ext_inner_left ℝ
  intro x
  have hh := hker (show x ∈ (⊤ : Submodule ℝ (Space n)) from trivial)
  change inner ℝ (w-z) x = 0 at hh
  rwa [real_inner_comm,inner_sub_right,sub_eq_zero] at hh

/-- The active subset of a finite inequality system uniquely identifies each
extreme point of its feasible set. -/
theorem finite_extreme_of_halfspaces {ι : Type*} [Fintype ι] {Q : Set (Space n)}
    (a : ι → Space n) (b : ι → ℝ)
    (memQ : ∀ w, w ∈ Q ↔ ∀ i, inner ℝ (a i) w ≤ b i) : (Q.extremePoints ℝ).Finite := by
  classical
  let E := Q.extremePoints ℝ
  let signature (w : E) : Set ι := {i | inner ℝ (a i) w.val = b i}
  haveI := Finite.of_injective signature (by
    intro w z he
    apply Subtype.ext
    apply eq_of_spanning_tests (active_span_of_finite_halfspaces a b memQ w.property)
    rintro x ⟨i,hi,rfl⟩
    change i ∈ signature w at hi
    have hj : i ∈ signature z := he ▸ hi
    exact hi.trans hj.symm)
  exact Set.toFinite E

/-- A compact convex feasible set of finitely many closed linear inequalities
is the convex hull of its finite set of extreme points. -/
theorem isPoly_of_finite_inequalities {ι : Type*} [Fintype ι] (Q : Body n)
    (a : ι → Space n) (b : ι → ℝ)
    (memQ : ∀ w, w ∈ Q.carrier ↔ ∀ i, inner ℝ (a i) w ≤ b i) : isPoly Q := by
  classical
  let e := finite_extreme_of_halfspaces a b memQ
  refine ⟨e.toFinset, ?_⟩
  rw [e.coe_toFinset, ← (e.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact (closure_convexHull_extremePoints Q.isCompact' Q.convex').symm

/-- The usual formulation with a finite family of unit directions and offsets. -/
theorem isPoly_of_finite_halfspaces (Q : Body n) (U : Finset (Dir n)) (b : ↥U → ℝ)
    (memQ : ∀ x, x ∈ Q.carrier ↔ ∀ i : ↥U, linearFn x i.val ≤ b i) : isPoly Q := by
  apply isPoly_of_finite_inequalities Q (fun i : ↥U => (i.val : Space n)) b
  intro x
  simpa only [linearFn,real_inner_comm x] using memQ x

end AFStability
