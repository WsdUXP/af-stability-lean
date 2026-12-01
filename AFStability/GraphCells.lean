import AFStability.GraphVirtual
import AFPart2.SpectralGap
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic

/-! Uniform bounds for vertices of chart subdivisions. The systems defining
the cells can change with the intrinsic direction. Only the finite list of
possible slopes and a bound for the right-hand sides enter the constant. -/
noncomputable section
open Filter Set AFPart2.Geometry
open scoped Topology
namespace AFStability.Graph
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

def polyhedralCell (a : ι → E) (s : Finset ι) (b : ι → ℝ) : Set E :=
  {x | ∀ i ∈ s, inner ℝ x (a i) ≤ b i}

omit [FiniteDimensional ℝ E] in
/-- At a vertex of a possibly unbounded polyhedral cell, a vector orthogonal
to every active constraint vanishes. No regularity of the subdivision is needed. -/
theorem vertex_separates (a : ι → E) (s : Finset ι) (b : ι → ℝ) {x : E}
    (hx : x ∈ (polyhedralCell a s b).extremePoints ℝ) {d : E}
    (hd : ∀ i ∈ s, inner ℝ x (a i) = b i → inner ℝ d (a i) = 0) : d = 0 := by
  have hfeas := extremePoints_subset hx
  have good : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ polyhedralCell a s b := by
    have H : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : ↥s, inner ℝ (x+t • d) (a i) ≤ b i := by
      apply eventually_all.mpr
      intro i
      by_cases h : inner ℝ x (a i) = b i
      · exact Eventually.of_forall fun t => by simp [inner_add_left,real_inner_smul_left,hd i i.property h,h]
      · have ht : inner ℝ x (a i) < b i := lt_of_le_of_ne (hfeas i i.property) h
        have hc : Continuous (fun t : ℝ => inner ℝ (x+t • d) (a i)) := by fun_prop
        have hl := (hc.tendsto 0).eventually_lt_const (l := b i) (by simpa using ht)
        exact hl.mono fun t h => h.le
    exact H.mono fun t ht i hi => ht ⟨i,hi⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp good
  have hHalf : r/2 ∈ Metric.ball (0:ℝ) r := by
    simp [Metric.mem_ball,abs_of_pos hr]; linarith
  have hNeg : -(r/2) ∈ Metric.ball (0:ℝ) r := by simpa using hHalf
  have hleft := hball hHalf
  have hright := hball hNeg
  have hmid : x ∈ openSegment ℝ (x+(r/2) • d) (x+(-(r/2)) • d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have he := (mem_extremePoints_iff_left.mp hx).2 _ hleft _ hright hmid
  exact (smul_eq_zero.mp (add_eq_left.mp he)).resolve_left (by positivity)

/-- Uniform, even when a different subset of constraints is active for each
vertex. In particular no lower bound for edge lengths is used. -/
theorem uniform_vertex_radius (a : ι → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ι) (b : ι → ℝ) (M : ℝ), (∀ i ∈ s, |b i| ≤ M) →
      ∀ x ∈ (polyhedralCell a s b).extremePoints ℝ, ‖x‖^2 ≤ C*M^2 := by
  classical
  let sep (s : Finset ι) := ∀ d : E, (∀ i ∈ s, inner ℝ d (a i) = 0) → d = 0
  let q (s : Finset ι) (d : E) := ∑ i ∈ s, inner ℝ d (a i) ^ 2
  have inds (s : Finset ι) : ∃ K : ℝ, 0 ≤ K ∧ (sep s → ∀ x, ‖x‖^2 ≤ K * q s x) := by
    by_cases h : sep s
    · have hcont : Continuous (q s) := by unfold q; fun_prop
      have scale (t : ℝ) (x : E) : q s (t • x) = t^2 * q s x := by simp [q,real_inner_smul_left,mul_pow,Finset.mul_sum]
      have pos (x : E) (hx : x ≠ 0) : 0 < q s x := by
        by_contra! hle
        have hzero : (∑ i ∈ s, inner ℝ x (a i)^2) = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact hx (h x (fun i hi => sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero i hi)))
      obtain ⟨K,hK,hh⟩ := AFPart2.Stability.norm_sq_le_energy (q s) hcont scale pos
      exact ⟨K,hK.le,fun _ => hh⟩
    · exact ⟨0,le_rfl,fun H => False.elim (h H)⟩
  choose K hn hK using inds
  let L := ∑ s : Finset ι, K s
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hn i
  refine ⟨L*(Fintype.card ι : ℝ),by positivity,?_⟩
  intro s b M hb x hx
  let A := s.filter fun i => inner ℝ x (a i) = b i
  have sepA : sep A := fun d hd => vertex_separates a s b hx (fun i hi he => hd i (Finset.mem_filter.mpr ⟨hi,he⟩))
  have hsq i (hi : i ∈ A) : inner ℝ x (a i)^2 ≤ M^2 := by
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hi
    rw [he,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i hs) _
  have htotal : q A x ≤ (Fintype.card ι : ℝ)*M^2 := calc
    q A x ≤ (A.card : ℝ)*M^2 := by simpa [q,nsmul_eq_mul] using A.sum_le_card_nsmul (fun i => inner ℝ x (a i)^2) (M^2) hsq
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast A.card_le_univ) (sq_nonneg _)
  calc
    ‖x‖^2 ≤ K A * q A x := hK A sepA x
    _ ≤ L * q A x := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := K) (fun i _ => hn i) (Finset.mem_univ A)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ L * ((Fintype.card ι : ℝ)*M^2) := mul_le_mul_of_nonneg_left htotal hL
    _ = _ := by ring

end AFStability.Graph
