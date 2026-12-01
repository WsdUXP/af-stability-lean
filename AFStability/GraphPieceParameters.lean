import AFStability.GraphNetworkOfPieces
import AFStability.GraphNetworkFootprints
import AFStability.GraphFiberPartition

noncomputable section
namespace AFStability.Graph
open AFPart2.Geometry Set
variable {n : ℕ}

namespace ChartNetwork
variable (Q : Finset (StraightPiece n))

theorem piece_injective : Function.Injective (piece Q) := by
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · change i.val = j.val at eq
    have left := (Finset.mem_filter.mp (show i.val ∈ boundedPieces Q from i.property)).2
    have right := (Finset.mem_filter.mp (show j.val ∈ rayPieces Q from j.property)).2
    simp [eq,right] at left
  · change i.val = j.val at eq
    have left := (Finset.mem_filter.mp (show i.val ∈ rayPieces Q from i.property)).2
    have right := (Finset.mem_filter.mp (show j.val ∈ boundedPieces Q from j.property)).2
    simp [eq,right] at left
  · exact congrArg Sum.inr (Subtype.ext eq)

theorem piece_interior_param (unit : ∀ p ∈ Q, ‖p.axis‖ = 1) (m : StraightPiece n → ℝ)
    (pos : ∀ p ∈ Q, 0 < m p) (e : PieceIndex Q) (t : ℝ)
    (lo : (fromPieces Q unit m pos).lo e < t)
    (hi : ∀ s, e = .inl s → t < (fromPieces Q unit m pos).hi s) :
    ∃ r ∈ interior (piece Q e).domain, ((fromPieces Q unit m pos).line e).point t = (piece Q e).point r := by
  let p := piece Q e
  refine ⟨t-p.offset,?_,?_⟩
  · cases e with
    | inl s =>
      have lb : s.val.offset < t := lo
      have ub : t < s.val.offset + s.val.length := hi s rfl
      have b : s.val.bounded = true := (Finset.mem_filter.mp s.property).2
      change t-s.val.offset ∈ interior s.val.domain
      generalize hy : s.val = y at b lb ub ⊢
      cases y with
      | segment x d l hl =>
        change t-_ ∈ interior (Icc 0 l)
        rw [interior_Icc]
        exact ⟨sub_pos.mpr lb,by change t < _ + l at ub; linarith⟩
      | ray x d => contradiction
    | inr s =>
      have lb : s.val.offset < t := lo
      have b : s.val.bounded = false := (Finset.mem_filter.mp s.property).2
      change t-s.val.offset ∈ interior s.val.domain
      generalize hy : s.val = y at b lb ⊢
      cases y with
      | segment x d l hl => contradiction
      | ray x d => exact interior_Ici (a := (0:ℝ)) ▸ sub_pos.mpr lb
  · change (p.line _).point t = _
    have h := p.line_point (unit p (piece_mem Q e)) (t-p.offset)
    rwa [show p.offset+(t-p.offset) = t by ring] at h

end ChartNetwork

theorem affine_chart_injective {E : Submodule ℝ (Space n)} {v : Dir n} (hv : v.val ∈ E)
    {x y : Space n} (hx : x ∈ Eᗮ) (hy : y ∈ Eᗮ) {c d : ℝ} (hc : 0 < c)
    (eq : c • (v.val+x) = d • (v.val+y)) : x = y := by
  have hh := congrArg (fun z : Space n => inner ℝ v.val z) eq
  have cd : c = d := by
    simpa [inner_add_right,real_inner_smul_right,(Submodule.mem_orthogonal E x).mp hx v.val hv,
      (Submodule.mem_orthogonal E y).mp hy v.val hv] using hh
  rw [←cd] at eq
  have e := congrArg (fun z : Space n => c⁻¹ • z) eq
  exact add_left_cancel (by simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] using e : v.val+x = v.val+y)

end AFStability.Graph
