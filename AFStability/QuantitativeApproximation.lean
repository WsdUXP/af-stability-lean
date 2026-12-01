import AFStability.QuantitativePolytopes
import AFStability.PatchSimplicity
import AFPart2.CommonFan
import AFPart2.HausdorffError

/-! Equality §7.3. Approximate a collection with its *prescribed* polytopal
lower tuple. Only the changing slots acquire a small common simple summand. -/
noncomputable section
namespace AFStability.Quantitative
open Filter Topology Set AFPart2 AFPart2.Geometry AFPart2.Geometry.Stages
variable {k n : ℕ}

/-- A prescribed inner polytope can be retained when taking an ε-net. -/
theorem innerWithPrescribed (P K : Body n) (hp : isPoly P) (hPK : P ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Body n, isPoly D ∧ P ≤ D ∧ D ≤ K ∧ dist D K ≤ ε := by
  classical
  obtain ⟨p,hp⟩ := hp
  have hc : K.carrier ⊆ ⋃ x ∈ K.carrier, Metric.ball x ε := by
    intro x hx; exact mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self he⟩
  obtain ⟨s,hs,hfin,hcover⟩ := K.isCompact.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x:=x) (ε:=ε)) hc
  let t := p ∪ hfin.toFinset
  have tp : p ⊆ t := Finset.subset_union_left
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hcover hx)
  have ht : t.Nonempty := ⟨y,Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)⟩
  let D := hullBody t ht
  have sub : D ≤ K := by
    apply convexHull_min _ K.convex
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · apply hPK
      change x ∈ P.carrier
      rw [hp]
      exact subset_convexHull ℝ (p : Set (Space n)) hx
    · exact hs (hfin.mem_toFinset.mp hx)
  refine ⟨D,⟨t,rfl⟩,?_,sub,?_⟩
  · intro x hx
    change x ∈ convexHull ℝ (t : Set (Space n))
    exact convexHull_mono (SetLike.coe_subset_coe.mpr tp) (hp ▸ hx)
  · rw [← ConvexBody.hausdorffDist_coe]
    apply Metric.hausdorffDist_le_of_mem_dist he.le
    · intro x hx; exact ⟨x,sub hx,by simpa using he.le⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcover hx)
      have hyt : y ∈ t := Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)
      exact ⟨y,subset_convexHull ℝ (t : Set (Space n)) hyt,(Metric.mem_ball.mp hxy).le⟩

/-- Supply one regular simplicial refining polytope for each polytope. The
normalization is invariant under translation and positive scaling. -/
def RegularRefinements (n : ℕ) : Prop :=
  ∀ W : Body n, isPoly W → ∃ R : Body n, simple R ∧ 0 ∈ interior R.carrier ∧ R ≤ ball n ∧ refines R W

theorem finiteRefinement {ι : Type*} [Fintype ι] (regular : RegularRefinements n)
    (Q : ι → Body n) (poly : ∀ i, isPoly (Q i)) :
    ∃ R : Body n, simple R ∧ 0 ∈ interior R.carrier ∧ R ≤ ball n ∧ ∀ i, refines R (Q i) := by
  classical
  have hp (s : Finset ι) : isPoly (∑ i ∈ s, Q i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (poly_zero (n:=n))
    | @insert i t hi ih => rw [Finset.sum_insert hi]; exact poly_add (poly _) ih
  obtain ⟨R,hr,h0,hb,href⟩ := regular (∑ i, Q i) (hp Finset.univ)
  refine ⟨R,hr,h0,hb,fun i => refines_trans href ?_⟩
  have eq := Finset.sum_erase_add (s:=Finset.univ) Q (Finset.mem_univ i)
  rw [← eq]
  exact sum_refines_right _ _

private theorem mem_scaled_ball (x : Space n) {M : ℝ} (hm : 0 < M) :
    x ∈ (M • ball n).carrier ↔ ‖x‖ ≤ M := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hh : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using (show y ∈ Metric.closedBall 0 1 from hy)
    simpa [norm_smul,Real.norm_of_nonneg hm.le] using mul_le_mul_of_nonneg_left hh hm.le
  · intro hx
    refine ⟨M⁻¹ • x,?_,by simp [hm.ne']⟩
    change M⁻¹ • x ∈ Metric.closedBall (0 : Space n) 1
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),← div_eq_inv_mul]
    exact (div_le_one hm).mpr hx

private theorem smoothed_interior {D R : Body n} (hz : 0 ∈ D.carrier) (hc : 0 ∈ interior R.carrier)
    {ε : ℝ} (he : 0 < ε) : 0 ∈ interior (D+ε • R).carrier := by
  obtain ⟨ρ,hρ,hh⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  apply mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε*ρ,mul_pos he hρ,?_⟩)
  intro x hx
  have hh' : ε⁻¹ • x ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),←div_eq_inv_mul]
    apply (div_lt_iff₀ he).mpr
    simpa [Metric.mem_ball,mul_comm ε ρ] using hx
  exact ⟨0,hz,x,⟨ε⁻¹ • x,hh hh',by simp [he.ne']⟩,zero_add _⟩

structure CommonFanApproximation (P C : Refs k) (M : ℝ) where
  seq : ℕ → Refs k
  poly : ∀ j i, isPoly (seq j i)
  cover : ∀ j, Enlarges P (seq j)
  bounds : ∀ j i, seq j i ≤ (M+1) • ball _
  compatible : ∀ j i, seq j i ≠ P i → simple (seq j i) ∧ 0 ∈ interior (seq j i).carrier ∧
    (∀ l, refines (seq j i) (P l)) ∧ ∀ l, refines (seq j i) (seq j l)
  convergence : refsTendsto seq C

/-- The arrays entering Corollary 7.7 emerge from a single per-index common
simple refinement and the ε-net. There is no uniform inradius requirement. -/
theorem commonFanApproximation (P C : Refs k) (poly : ∀ i, isPoly (P i)) (center : centeredRefs P)
    (cover : Enlarges P C) {M : ℝ} (hm : 1 ≤ M) (outside : ∀ i, C i ≤ M • ball _)
    (regular : RegularRefinements (k+2)) :
    Nonempty (CommonFanApproximation P C M) := by
  classical
  let ε (j : ℕ) : ℝ := 1/(j+1)
  have he j : 0 < ε j := by dsimp [ε]; positivity
  have he1 j : ε j ≤ 1 := by dsimp [ε]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D pd lo hi err using fun j i => innerWithPrescribed (P i) (C i) (poly i) (cover.1 i) (he j)
  let family (j : ℕ) (u : Bool × Fin k) := if u.1 then D j u.2 else P u.2
  have hp j (u : Bool × Fin k) : isPoly (family j u) := by dsimp [family]; split <;> first | apply pd | apply poly
  choose R rs r0 rb ref using fun j => finiteRefinement regular (family j) (hp j)
  have RP j i : refines (R j) (P i) := by simpa [family] using ref j (false,i)
  have RD j i : refines (R j) (D j i) := by simpa [family] using ref j (true,i)
  let A j i := D j i + ε j • R j
  have pA j i : isPoly (A j i) := poly_add (pd j i) (poly_smul (rs j).1 _)
  have d0 j i : 0 ∈ (D j i).carrier := lo j i (center i)
  have cref j i : refines (A j i) (R j) := refines_trans (sum_refines_right _ _) (refines_scale_both _ (he j)).2
  have rref j i : refines (R j) (A j i) :=
    refines_trans (refines_scale_both _ (he j)).1
      (refines_sum_self (refines_trans (refines_scale_both _ (he j)).2 (RD j i)))
  have sim j i := simple_of_equal_fans (pA j i)
    (direction_full_of_interior ⟨0,smoothed_interior (d0 j i) (r0 j) (he j)⟩) (rs j) (cref j i) (rref j i)
  have inner j i : P i ≤ A j i := by
    intro x hx
    exact ⟨x,lo j i hx,0,⟨0,interior_subset (r0 j),smul_zero _⟩,add_zero _⟩
  have radius j x (hx : x ∈ (R j).carrier) : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall] using (show x ∈ Metric.closedBall 0 1 from rb j hx)
  let seq j i := if C i = P i then P i else A j i
  have rseq j i : refines (R j) (seq j i) := by dsimp [seq]; split <;> first | apply RP | apply rref
  have rate j i : dist (seq j i) (C i) ≤ 2*ε j := by
    dsimp [seq]; split
    · next eq => rw [eq,dist_self]; positivity
    · simpa only [one_add_one_eq_two] using regularized_inner_dist_le (C i) (D j i) (R j)
        (he j).le zero_le_one (interior_subset (r0 j)) (radius j) (err j i)
  refine ⟨⟨seq,?_,?_,?_,?_,?_⟩⟩
  · intro j i; dsimp [seq]; split <;> first | apply poly | apply pA
  · intro j
    refine ⟨fun i => ?_,fun a i hi => by simp [seq,cover.2 a i hi]⟩
    dsimp [seq]; split <;> first | exact le_rfl | apply inner
  · intro j i x hx
    apply (mem_scaled_ball x (by linarith : 0 < M+1)).mpr
    dsimp [seq] at hx
    split at hx
    · exact ((mem_scaled_ball x (by linarith : 0 < M)).mp (outside i (cover.1 i hx))).trans (by linarith)
    · obtain ⟨x,hx,y,⟨r,hr,rfl⟩,rfl⟩ := hx
      have hy : ‖x‖ ≤ M := (mem_scaled_ball x (by linarith : 0 < M)).mp (outside i (hi j i hx))
      rw [← add_zero (M+1)]
      have hrr : ‖ε j • r‖ ≤ 1 := by
        rw [norm_smul,Real.norm_of_nonneg (he j).le]
        exact (mul_le_mul_of_nonneg_left (radius _ _ hr) (he j).le).trans (by simpa using he1 j)
      linarith [norm_add_le x (ε j • r)]
  · intro j i hch
    by_cases h : C i = P i
    · exact (hch (by simp [seq,h])).elim
    have eq : seq j i = A j i := if_neg h
    rw [eq]
    exact ⟨sim j i,smoothed_interior (d0 j i) (r0 j) (he j),
      fun l => refines_trans (cref j i) (RP j l),fun l => refines_trans (cref j i) (rseq j l)⟩
  · intro i
    change Tendsto (fun j => Metric.hausdorffDist (↑(seq j i) : Set (Space (k+2))) (↑(C i))) atTop (𝓝 0)
    simp only [ConvexBody.hausdorffDist_coe]
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => rate j i)
    simpa using hz.const_mul 2

end AFStability.Quantitative
