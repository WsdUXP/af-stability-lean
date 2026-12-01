import AFStability.GraphNetworkOfPieces
import AFStability.GraphFiniteWeights

/-! Select the actual positive weights of finite affine cells. Within the
relative interior of such a cell a vertex inequality can become an
equality only when it is identically an equality along the line. -/
noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n m : ℕ}

def chartDirection (v : Dir n) (x : Space n) : Dir n :=
  if h : v.val + x = 0 then v else
  ⟨‖v.val+x‖⁻¹ • (v.val+x),by
    simp only [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)⟩

theorem chartDirection_ne {E : Submodule ℝ (Space n)} {v : Dir n} (hv : v.val ∈ E)
    {x : Space n} (hx : x ∈ Eᗮ) : v.val+x ≠ 0 := by
  intro h
  have he := congrArg (fun z : Space n => inner ℝ v.val z) h
  have hp := (Submodule.mem_orthogonal E x).mp hx v.val hv
  simpa [inner_add_right,hp] using he

theorem chartDirection_maximizes (K : Body n) (v : Dir n) (x y : Space n) (hn : v.val + x ≠ 0) :
    inner ℝ y (chartDirection v x).val = supportFn K (chartDirection v x) ↔
      inner ℝ y (v.val+x) = homogeneousSupport K (v.val+x) := by
  change _ = homogeneousSupport K (chartDirection v x).val ↔ _
  simp only [chartDirection,dif_neg hn,real_inner_smul_right,
    homogeneousSupport_smul _ _ (inv_nonneg.mpr (norm_nonneg _)),mul_right_inj' (inv_ne_zero (norm_ne_zero_iff.mpr hn))]

namespace StraightPiece

def sampleTime (p : StraightPiece n) : ℝ := if p.bounded then p.length/2 else 1

theorem sample_interior (p : StraightPiece n) (strict : p.bounded = true → 0 < p.length) :
    p.sampleTime ∈ interior p.domain := by
  cases p with
  | segment x d l hl =>
    simp [bounded,length] at strict
    simp [sampleTime,bounded,length,domain,interior_Icc,strict]
  | ray x d => simp [sampleTime,bounded,domain]

def weightAt (p : StraightPiece n) (W : Submodule ℝ (Space n)) (C : Fin m → Body n)
    (v : Dir n) (t : ℝ) : ℝ := fiberEdgeWeight W p.axis (fun i => exposedBody (C i) (chartDirection v (p.point t)))

def actualWeight (p : StraightPiece n) (W : Submodule ℝ (Space n)) (C : Fin m → Body n)
    (v : Dir n) := p.weightAt W C v p.sampleTime

end StraightPiece

theorem affine_zero_extend {D : Set ℝ} {a b s : ℝ} (hs : s ∈ interior D)
    (nonneg : ∀ t ∈ D, 0 ≤ a + t*b) (zero : a+s*b = 0) : ∀ t, a+t*b = 0 := by
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  have plus : s+ε/2 ∈ D := ball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos pos] using (half_lt_self pos))
  have minus : s-ε/2 ∈ D := ball (by
    simp only [Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos (half_pos pos)]
    exact half_lt_self pos)
  have z : (ε/2)*b = 0 := by linarith [nonneg _ plus,nonneg _ minus]
  have z' := (mul_eq_zero.mp z).resolve_left (half_pos pos).ne'
  simp_all

namespace PolytopeVertices
variable {C : Fin m → Body n} (P : PolytopeVertices C)

theorem exposed_constant_in_piece {E : Submodule ℝ (Space n)} {v : Dir n} (hv : v.val ∈ E)
    {A : ∀ j, Finset (↥(P.nodes j))} (nonempty : ∀ j, (A j).Nonempty)
    {p : StraightPiece n} (inside : p.carrier ⊆ P.chartFace Eᗮ v.val A)
    {s t : ℝ} (hs : s ∈ interior p.domain) (ht : t ∈ interior p.domain) (j : Fin m) :
    exposedBody (C j) (chartDirection v (p.point s)) = exposedBody (C j) (chartDirection v (p.point t)) := by
  classical
  have cell (r : ℝ) (hr : r ∈ p.domain) : p.point r ∈ P.chartFace Eᗮ v.val A :=
    inside (p.carrier_as_image ▸ ⟨r,hr,rfl⟩)
  obtain ⟨z,hz⟩ := nonempty j
  have maxz (r : ℝ) (hr : r ∈ p.domain) := (cell _ hr).2 j z hz
  have transfer {s t : ℝ} (hs : s ∈ interior p.domain) (ht : t ∈ interior p.domain) (y : Space n)
      (node : y ∈ P.nodes j) (hy : inner ℝ y (v.val+p.point s) = homogeneousSupport (C j) (v.val+p.point s)) :
      inner ℝ y (v.val+p.point t) = homogeneousSupport (C j) (v.val+p.point t) := by
    let a := inner ℝ (z.val-y) (v.val+p.start)
    let b := inner ℝ (z.val-y) p.axis
    have row (r : ℝ) : a+r*b = inner ℝ z.val (v.val+p.point r) - inner ℝ y (v.val+p.point r) := by
      simp only [a,b,StraightPiece.point,inner_sub_left,inner_add_right,real_inner_smul_right]; ring
    have nn (r : ℝ) (hr : r ∈ p.domain) : 0 ≤ a+r*b := by
      rw [row,maxz r hr]
      obtain ⟨w,_,he,hm⟩ := P.maxEq j (v.val+p.point r)
      exact sub_nonneg.mpr ((hm y node).trans_eq he)
    have hh := affine_zero_extend hs nn (by rw [row,hy,maxz _ (interior_subset hs),sub_self]) t
    rw [row,maxz _ (interior_subset ht)] at hh
    exact (sub_eq_zero.mp hh).symm
  apply P.exposed_eq_of_same_pattern
  ext y
  simp only [activeNodes,Finset.mem_filter]
  apply and_congr_right
  intro node
  rw [chartDirection_maximizes _ _ _ _ (chartDirection_ne hv (cell _ (interior_subset hs)).1),
    chartDirection_maximizes _ _ _ _ (chartDirection_ne hv (cell _ (interior_subset ht)).1)]
  exact ⟨transfer hs ht y node,transfer ht hs y node⟩

theorem piece_weight_constant {E : Submodule ℝ (Space n)} {v : Dir n} (hv : v.val ∈ E)
    {A : ∀ j, Finset (↥(P.nodes j))} (nonempty : ∀ j, (A j).Nonempty) {p : StraightPiece n}
    (inside : p.carrier ⊆ P.chartFace Eᗮ v.val A) (strict : p.bounded = true → 0 < p.length)
    {t : ℝ} (ht : t ∈ interior p.domain) : p.weightAt Eᗮ C v t = p.actualWeight Eᗮ C v := by
  apply congrArg (fiberEdgeWeight Eᗮ p.axis)
  funext j
  exact P.exposed_constant_in_piece hv nonempty inside ht (p.sample_interior strict) j

end PolytopeVertices

def positivePieces (Q : Finset (StraightPiece n)) (W : Submodule ℝ (Space n))
    (C : Fin m → Body n) (v : Dir n) := Q.filter (fun p => 0 < p.actualWeight W C v)

theorem uniform_positive_piece_weight {C : Fin m → Body n} (P : PolytopeVertices C) (W : Submodule ℝ (Space n)) :
    ∃ δ > 0, ∀ (v : Dir n) (Q : Finset (StraightPiece n)), (∀ p ∈ Q, p.axis ∈ P.lineAxes W) →
      ∀ p ∈ positivePieces Q W C v, δ ≤ p.actualWeight W C v := by
  obtain ⟨_,δ,hδ,weight⟩ := finite_fiber_weights P W
  refine ⟨δ,hδ,fun v Q ax p hp => ?_⟩
  obtain ⟨hp0,positive⟩ := Finset.mem_filter.mp hp
  exact (weight _ (ax _ hp0) _).2 positive

end AFStability.Graph
