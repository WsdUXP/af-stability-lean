import AFStability.GraphArcSubcone

/-! The shorter great-circle arc has a canonical arclength and outgoing
tangents. This identifies the arc chosen on a refined facet pair with
the parameterized subarc of the original edge. -/
noncomputable section
namespace AFStability.Graph.MinorArc
open AFPart2.Geometry
variable {n : ℕ} {u v : Dir n}

theorem cos_length (q : MinorArc u v) : Real.cos q.length = inner ℝ u.val v.val := by
  rw [q.endpoint]
  simp [circle,inner_add_right,real_inner_smul_right,q.tangent_ortho]

theorem length_unique (q r : MinorArc u v) : q.length = r.length := by
  rw [←Real.arccos_cos q.positive.le q.short.le,←Real.arccos_cos r.positive.le r.short.le,q.cos_length,r.cos_length]

theorem tangent_unique (q r : MinorArc u v) : q.tangent = r.tangent := by
  have pos := Real.sin_pos_of_pos_of_lt_pi r.positive r.short
  have h := q.endpoint.symm.trans r.endpoint
  rw [q.length_unique r] at h
  have sc := add_left_cancel h
  have eh := congrArg (fun z : Space n => (Real.sin r.length)⁻¹ • z) sc
  exact Subtype.ext (Subtype.ext (by simpa only [smul_smul,inv_mul_cancel₀ pos.ne',one_smul] using eh))

theorem incoming_unique (q r : MinorArc u v) : q.incoming = r.incoming := by
  apply Subtype.ext; apply Subtype.ext
  rw [q.backward,r.backward,q.length_unique r,q.tangent_unique r]

instance : Subsingleton (MinorArc u v) where
  allEq q r := by
    have hl := q.length_unique r
    have ht := q.tangent_unique r
    have hi := q.incoming_unique r
    cases q; cases r
    simp only at hl ht hi
    cases hl; cases ht; cases hi
    rfl

end AFStability.Graph.MinorArc
